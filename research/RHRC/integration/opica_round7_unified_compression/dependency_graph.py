"""Disk-backed, epoch-specific graph; all three dependency channels are retained."""
from __future__ import annotations
from collections import Counter
from pathlib import Path
import sqlite3
from .common import canonical, loads, rows, require, validate_edges, EDGES, local, AXIOMS

class Graph:
    def __init__(self,path,*,existing=False):
        self.db=sqlite3.connect(path)
        self._bad_nodes=None
        self._present=None
        if existing:
            # Temporary indices used in graph queries require writes; open the
            # verified copy, never the archived original.
            self.db.execute("PRAGMA foreign_keys=ON")
            return
        self.db.executescript("""
        PRAGMA foreign_keys=ON;
        CREATE TABLE node(name TEXT PRIMARY KEY,module TEXT NOT NULL,kind TEXT NOT NULL,
            visible INTEGER NOT NULL,complete INTEGER NOT NULL,raw BLOB NOT NULL);
        CREATE TABLE edge(src TEXT NOT NULL,dst TEXT NOT NULL,channel TEXT NOT NULL,multiplicity INTEGER NOT NULL,
            PRIMARY KEY(src,dst,channel),FOREIGN KEY(src) REFERENCES node(name));
        CREATE INDEX edge_dst ON edge(dst);
        CREATE TABLE atlas(name TEXT PRIMARY KEY,module TEXT NOT NULL,type_hash TEXT NOT NULL,raw BLOB NOT NULL);
        CREATE TABLE type_failure(name TEXT PRIMARY KEY,module TEXT NOT NULL,reason TEXT NOT NULL);
        CREATE TABLE proposition(name TEXT PRIMARY KEY,module TEXT NOT NULL,type_hash TEXT NOT NULL,raw BLOB NOT NULL);
        """)
    def add_edges(self,path):
        self._bad_nodes=None;self._present=None
        with self.db:
            for row in rows(path):
                validate_edges(row)
                raw=canonical(row);name=row["name"]
                found=self.db.execute("SELECT raw FROM node WHERE name=?",(name,)).fetchone()
                if found:
                    require(found[0]==raw,"conflicting same-epoch compiler identity: "+name)
                    continue
                self.db.execute("INSERT INTO node VALUES(?,?,?,?,?,?)",
                    (name,row["module"],row["kind"],int(row["public"]),int(row["value_complete"]),raw))
                for channel in EDGES:
                    self.db.executemany("INSERT INTO edge VALUES(?,?,?,?)",
                        ((name,dep,channel,n) for dep,n in Counter(row[channel]).items()))
    def add_types(self,path):
        from ..opica_composition.inventory import expression_hash,validate_telescope
        with self.db:
            for row in rows(path):
                require(expression_hash(row["type_expression"])==row["type_sha256"],"atlas type hash differs")
                validate_telescope(row["type_expression"],row["outer_telescope"])
                name=row["name"];found=self.db.execute("SELECT raw FROM atlas WHERE name=?",(name,)).fetchone()
                if found:
                    # Pretty printing can depend on imported notation. Exact
                    # compiler DAG, universe, binder and axiom identity cannot.
                    prior=loads(found[0])
                    def semantic(r):
                        return {**{k:v for k,v in r.items() if k not in {"conclusion_text","outer_telescope"}},
                                "outer_telescope":[{k:v for k,v in x.items() if k!="domain_text"}
                                                   for x in r["outer_telescope"]]}
                    require(semantic(prior)==semantic(row),"same-epoch exact type conflict: "+name)
                    if canonical(row)<found[0]:
                        self.db.execute("UPDATE atlas SET raw=? WHERE name=?",(canonical(row),name))
                if not found:
                    self.db.execute("INSERT INTO atlas VALUES(?,?,?,?)",
                                    (name,row["module"],row["type_sha256"],canonical(row)))
    def add_failures(self,path):
        with self.db:
            for row in rows(path):
                old=self.db.execute("SELECT module,reason FROM type_failure WHERE name=?",(row["name"],)).fetchone()
                require(old is None or old==(row["module"],row["reason"]),"conflicting failed type row")
                if old is None:
                    self.db.execute("INSERT INTO type_failure VALUES(?,?,?)",(row["name"],row["module"],row["reason"]))
    def add_propositions(self,path,*,module_policy=None):
        from ..opica_composition.inventory import expression_hash
        with self.db:
            for row in rows(path):
                require(set(row)=={"name","module","type_expression","type_constants","axioms","type_sha256"}
                        and row["module"].startswith("R7Prop_"),"invalid independent proposition row")
                from .provider_registry import proposition_modules
                m=(proposition_modules() if module_policy is None else module_policy).get(row["module"])
                require(m is not None and m["root"]==row["name"],"unreviewed proposition origin")
                require(expression_hash(row["type_expression"])==row["type_sha256"],"proposition expression hash differs")
                require(row["type_constants"]==sorted(set(row["type_constants"])) and
                        set(row["axioms"])<=AXIOMS,"invalid proposition dependency/axiom inventory")
                require(not self.db.execute("SELECT 1 FROM proposition WHERE name=?",(row["name"],)).fetchone(),
                        "duplicate independent proposition")
                self.db.execute("INSERT INTO proposition VALUES(?,?,?,?)",
                                (row["name"],row["module"],row["type_sha256"],canonical(row)))

    def target_statement(self,name,kind="type"):
        require(kind in {"type","value"},"unknown target kind")
        if kind=="type":return self.statement(name)
        row=self.db.execute("SELECT raw FROM proposition WHERE name=?",(name,)).fetchone()
        return loads(row[0]) if row else None

    def statement(self,name):
        row=self.db.execute("SELECT raw FROM atlas WHERE name=?",(name,)).fetchone()
        return loads(row[0]) if row else None
    def closure(self,root,channels=EDGES):
        return self.closure_many({root},channels)
    def closure_many(self,roots,channels=EDGES):
        require(bool(channels) and set(channels)<=set(EDGES),"unknown edge channel")
        roots=set(roots)
        if not roots:return set()
        if self._present is None:self._present={n for n, in self.db.execute("SELECT name FROM node")}
        require(roots<=self._present,"missing proof roots "+repr(sorted(roots-self._present)[:4]))
        with self.db:
            self.db.execute("DROP TABLE IF EXISTS forward_seed")
            self.db.execute("CREATE TEMP TABLE forward_seed(name TEXT PRIMARY KEY)")
            self.db.executemany("INSERT INTO forward_seed VALUES(?)",((n,) for n in roots))
            marks=",".join("?" for _ in channels)
            sql="WITH RECURSIVE reached(name) AS (SELECT name FROM forward_seed UNION SELECT edge.dst FROM edge JOIN reached ON edge.src=reached.name WHERE edge.channel IN ("+marks+")) SELECT name FROM reached"
            return {x[0] for x in self.db.execute(sql,tuple(channels))}
    def missing(self):
        if self._bad_nodes is None:
            self._bad_nodes=({x[0] for x in self.db.execute("SELECT DISTINCT edge.dst FROM edge LEFT JOIN node ON node.name=edge.dst WHERE node.name IS NULL")},
                {n for n, in self.db.execute("SELECT name FROM node WHERE complete=0")})
        return set(self._bad_nodes[0])
    def reverse(self,roots):
        with self.db:
            self.db.execute("DROP TABLE IF EXISTS seed")
            self.db.execute("CREATE TEMP TABLE seed(name TEXT PRIMARY KEY)")
            self.db.executemany("INSERT OR IGNORE INTO seed VALUES(?)",((r,) for r in roots))
            return {x[0] for x in self.db.execute("WITH RECURSIVE reached(name) AS (SELECT name FROM seed UNION SELECT edge.src FROM edge JOIN reached ON edge.dst=reached.name) SELECT name FROM reached")}
    def excluded(self):
        bad={n for n,k,c in self.db.execute("SELECT name,kind,complete FROM node") if not c or (k=="AXIOM" and n not in AXIOMS)}
        return self.reverse(bad | self.missing())
    def value_contacts(self,name):
        return {r[0] for r in self.db.execute("SELECT dst FROM edge WHERE src=? AND channel='value_refs'",(name,))}
    def type_constants(self,name):
        return {r[0] for r in self.db.execute("SELECT dst FROM edge WHERE src=? AND channel='type_refs'",(name,))}
    def ranked_contacts(self,root,limit,*,family=None,constants=None):
        """Use indexed type-constant incidence, not quadratic all-pairs comparison."""
        constants=self.type_constants(root) if constants is None else set(constants)
        if not constants:return []
        with self.db:
            self.db.execute("DROP TABLE IF EXISTS contact_seed")
            self.db.execute("CREATE TEMP TABLE contact_seed(name TEXT PRIMARY KEY)")
            self.db.executemany("INSERT INTO contact_seed VALUES(?)",((x,) for x in sorted(constants)))
            clauses={"native":"(n.module='Zeta23' OR n.module LIKE 'Zeta23.%')",
                     "arithmetic":"(n.module='Zeta23Arithmetic' OR n.module LIKE 'Zeta23Arithmetic.%')",
                     "direct":"(n.module='Zeta23WindowArithmetic' OR n.module LIKE 'Zeta23WindowArithmetic.%')"}
            require(family is None or family in clauses,"unknown contact family")
            where=" AND "+clauses[family] if family else ""
            return list(self.db.execute("""
            SELECT n.name,n.module,COUNT(*) AS overlap
            FROM contact_seed s JOIN edge e ON s.name=e.dst AND e.channel='type_refs'
            JOIN node n ON e.src=n.name JOIN atlas a ON n.name=a.name
            WHERE n.kind='THEOREM' AND n.visible=1 AND n.name<>?"""+where+"""
            GROUP BY n.name,n.module ORDER BY overlap DESC,n.name LIMIT ?
            """,(root,limit)))
    def origin(self,name):
        row=self.db.execute("SELECT module,kind,complete FROM node WHERE name=?",(name,)).fetchone()
        return row

    def check_closed(self, members):
        if self._present is None:self._present={n for n, in self.db.execute("SELECT name FROM node")}
        if self._bad_nodes is None:self.missing()
        return set(members)<=self._present and not (members & self._bad_nodes[1])

    def coverage(self):
        q=lambda s:self.db.execute(s).fetchone()[0]
        return {"declarations":q("SELECT COUNT(*) FROM node"),"edges_by_channel":dict(self.db.execute("SELECT channel,SUM(multiplicity) FROM edge GROUP BY channel")),
                "atlas":q("SELECT COUNT(*) FROM atlas"),"independent_propositions":q("SELECT COUNT(*) FROM proposition"),"failed_type_exports":q("SELECT COUNT(*) FROM type_failure"),
                "missing_dependency_nodes":len(self.missing()),
                "uninspectable_values":q("SELECT COUNT(*) FROM node WHERE complete=0")}
