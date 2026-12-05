# Reproducing the publication layout

Extract the [editable source ZIP](Canonical_Weil_Editable_Source.zip) into a new directory. Run the helper at the root of that extraction, alongside `build_publication.py` and `source/`.

```sh
python3 reproduce_publication.py .
```

If the helper is kept elsewhere, pass its path to Python and pass the publication directory as the argument. The four PDFs are written to `build_publication/`. The existing build script regenerates the shared proof locators and proposition index in the working copy.

The reference system used pdfTeX 1.40.26 (TeX Live 2025/dev/Debian), LaTeX2e 2024-11-01 patch level 2, the 2025-01-18 L3 layer, Babel 25.4 and BibTeX. See the source package README for required manuscript packages. A matching installation includes Latin Modern Type 1 fonts, AMS fonts and Ralph Smith's Formal Script. The helper discovers the main distribution with `kpsewhich` and includes the Debian auxiliary package tree when present. An installation that stores fonts or packages elsewhere can supply additional package trees with repeated `--tex-tree /path/to/texmf` arguments.

The helper builds a private pdfLaTeX format from the installed sources, selects Babel's English fallback (`hyphen.tex`), assembles the font map from eight installed map files and fixes the PDF timestamp at 12:00 UTC on 4 December 2026. It discards this temporary installation at exit. Source files, working-directory paths and package versions can affect PDF identifiers or page layout. The reported comparison uses a fresh extraction of the reference submission and the package versions above. The [public release manifest](MANIFEST.json) identifies all four published PDFs, totaling 712 pages. For an exact copy of the published companion PDF, the [companion download and local assembly instructions](companion-download/README.md) give its digest.
