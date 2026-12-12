# Blue Blueprint for the December revision

The [interactive reader](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/) follows the 33 named results of the December paper. The [print edition](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/rectangle-clt-blueprint-v2.pdf) gives the theorem index, the statements, the proof outlines and the verification record. The interactive reader adds navigable diagrams and an index of Appendix H passages.

## Reproduce the reader

Use a full clone of the repository. Install Python 3.10 or later, Pandoc 3, Graphviz, the Python Playwright package and Chromium. Set `CHROMIUM_PATH` if needed. From the repository root run

```sh
python3 -B blueprint-v2/reader.py
python3 -B blueprint-v2/check.py
python3 -B blueprint-v2/print.py
```

The build reuses the November reader’s MathML adapter, graph renderer, styles and navigation. The December sources and generated output are separate. The TeX and PDF hashes in `references.json` identify the reference numbers and printed pages. To reconstruct this file, add `--refresh` to the first command with pdfLaTeX installed. Run three passes and retain the release pagination when comparing builds.

## Read the evidence

The [release branch](https://github.com/VC2015/rectangle-clt-singular/tree/release/arxiv-v2) points to `9f41a96c1ec3720e2c9aa3b561b1a1ac98a300f5`. The manuscript, formal statements, scope notes and references are checked against that revision. The prior Lean project is pinned at `d54a236fd0d1579dd3770a46e05e1a120d1e26c8`. The imported chaining results come from the commit in the [Lake manifest](../lean-rectangle-clt-arxiv-v1/lake-manifest.json).

The [statement table](../lean-rectangle-clt-arxiv-v2/Statement-map.csv) supplies the correspondence for each result. The proof index follows all 26 explicit proof environments and also includes proofs in prose and the shared lower-bound arguments. The [Appendix H table](../lean-rectangle-clt-arxiv-v2/H-map.csv) supplies 33 entries. The reader checks the declaration locations for the 163 distinct theorems named there. The [audit](../lean-rectangle-clt-arxiv-v2/route-audit.txt) records the transitive formal dependencies. The diagrams in the reader suggest a reading order. The proof outlines in `commentary.json` adapt the November explanations where the same arguments apply. The reader checks the saved evidence. To rerun Lean, follow the [verification guide](../lean-rectangle-clt-arxiv-v2/README.md).
