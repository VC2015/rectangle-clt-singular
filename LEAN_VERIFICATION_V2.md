# Verification of the 12 December 2026 revision

The [paper](docs/Rectangle_CLT_arxiv-v2.pdf) and [formalization](lean-rectangle-clt-arxiv-v2/) are identified by `arxiv-v2`. Theorem 1 proves the earlier Conjecture 1. Proposition H.1 bounds increments on two parts of the interpolation path. Lemma G.2 controls the remaining interval when those parts do not overlap.

* The [33 named results](lean-rectangle-clt-arxiv-v2/Statement-map.csv) include 22 statement bodies identical to v1 up to whitespace, ten revised statements and one new proposition. Lemma E.1 now states the nonnegativity condition explicitly. The earlier supplement uses the same label H.1 for a different result.
* The [Appendix H correspondence](lean-rectangle-clt-arxiv-v2/H-map.csv) covers 33 passages. The [proof dependency audit](lean-rectangle-clt-arxiv-v2/route-audit.txt) records the use of all 163 designated declarations in each of ten proofs. This check establishes transitive use. The interpretation of each passage is a separate mathematical comparison.
* The [build record](lean-rectangle-clt-arxiv-v2/build-report.txt) identifies the Lean 4.19.0 run and all 178 module hashes. It uses the public libraries at [d54a236](https://github.com/VC2015/rectangle-clt-singular/tree/d54a236fd0d1579dd3770a46e05e1a120d1e26c8) and the [locked dependencies](lean-rectangle-clt-arxiv-v1/lake-manifest.json). The Lean code and audit logs match the V11 verification archive. The release preparation repeated the source and correspondence checks using that evidence.
* [Reproduction instructions](lean-rectangle-clt-arxiv-v2/README.md#reproduction) distinguish a new Lean run from the checks of saved evidence. The [correspondence report](lean-rectangle-clt-arxiv-v2/correspondence.txt) records the comparison against both v1 documents.

## Submission files

The [archive](lean-rectangle-clt-arxiv-v2/paper/Rectangle_CLT_arxiv-v2.zip) contains only [main.tex](lean-rectangle-clt-arxiv-v2/paper/main.tex). Its bibliography and figures are inline. Three pdfLaTeX passes with shell escape disabled in an empty folder produced 127 pages without unresolved citations, references or overfull boxes. The same build with a fixed timestamp reproduced the [PDF](lean-rectangle-clt-arxiv-v2/paper/main.pdf) byte for byte. The [checksums](lean-rectangle-clt-arxiv-v2/SHA256SUMS) include all three files.
