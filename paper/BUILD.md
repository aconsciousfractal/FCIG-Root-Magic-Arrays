# Deterministic paper build

From `paper/`, run:

```text
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
bibtex Root_Magic_Arrays
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
```

The expected artifact is `Root_Magic_Arrays.pdf`. Volatile PDF dates and
trailer identifiers are disabled in `main.tex`; two consecutive final builds
must therefore be byte-identical in the same TeX environment.

The candidate PDF was frozen with MiKTeX 25.12, MiKTeX-pdfTeX 4.23
(PDF producer `pdfTeX-1.40.28`) and MiKTeX-BibTeX 4.2.  Other conforming TeX
distributions should reproduce the content, but byte identity is asserted only
for this declared toolchain.  The structured build/visual receipt is
`../results/pdf_build_qa.json`.
