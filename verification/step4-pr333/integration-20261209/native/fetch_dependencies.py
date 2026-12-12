#!/usr/bin/env python3
"""Fetch only the host stage's exact locked dependency sources; never lake update.

Each package gets its own fresh Git checkout. This performs no cache download
or build. A subsequent stock --rebuild-dependencies therefore has a genuinely
empty dependency-object starting point.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from qualify import exact_epoch, revision, git, require, write


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stage',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    stage=a.stage.resolve()
    packages=exact_epoch(stage)
    dest=stage/'.lake/packages'
    require(not dest.exists(), 'dependency destination must be absent; do not reset a shared cache')
    require(not a.out.exists(), 'dependency source receipt already exists')
    dest.mkdir(parents=True)
    records=[]
    for spec in packages:
        require(spec.get('type')=='git', 'non-Git package in host manifest')
        name,ref,url=spec['name'],spec['rev'],spec['url']
        require(name and '/' not in name and name not in {'.','..'},'invalid package name')
        require(url.startswith('https://github.com/'),'package source is not an explicit GitHub URL')
        path=dest/name
        require(not path.exists(),'duplicate package')
        subprocess.run(['git','init','-q',str(path)],check=True)
        subprocess.run(['git','-C',str(path),'remote','add','origin',url],check=True)
        subprocess.run(['git','-C',str(path),'fetch','--depth=1','origin',ref],check=True)
        subprocess.run(['git','-C',str(path),'checkout','--detach','FETCH_HEAD'],check=True)
        require(revision(path,'HEAD')==ref,'fetched package differs from manifest')
        require(not list(path.rglob('*.olean')),'dependency source includes inherited proof objects')
        records.append({'name':name,'revision':ref,'url':url,'tree':revision(path,'HEAD^{tree}')})
    write(a.out,{'schema':'PR333_NATIVE_DEPENDENCY_SOURCES_V1','packages':records,
                 'status':'PINNED_SOURCES_ONLY_NO_OBJECTS','proof_acceptance':False})


if __name__=='__main__':
    main()
