# Sharp High-Dimensional Gaussian Approximations over Rectangles without Covariance Restrictions

Victor Chernozhukov, Denis Chetverikov, Kengo Kato, and Yuta Koike.

The [12 December 2026 revision](docs/Rectangle_CLT_arxiv-v2.pdf) proves Conjecture 1 of the [first version](https://arxiv.org/abs/2611.21474v1). Theorem 1 gives the sharp Gaussian width bound without restrictions on the covariance matrix. Appendices A–H are part of the paper.

[Paper homepage](https://vc2015.github.io/rectangle-clt-singular/) · [LaTeX](lean-rectangle-clt-arxiv-v2/paper/main.tex) · [arXiv source ZIP](lean-rectangle-clt-arxiv-v2/paper/Rectangle_CLT_arxiv-v2.zip) · [arXiv record](https://arxiv.org/abs/2611.21474)

**[Read the December Blue Blueprint](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/)** · [Print edition](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/rectangle-clt-blueprint-v2.pdf) · [Theorem 1](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/#theorem-1) · [Proof of Proposition H.1](https://vc2015.github.io/rectangle-clt-singular/blueprint-v2/#proof-passages)

## Abstract

We study Gaussian approximation over rectangles for normalized sums $W_n = n^{-1/2}\sum_{i=1}^n X_i$ of $n$ independent centered random vectors in $\mathbb{R}^p$, with applications to maxima and simultaneous confidence regions. The coordinates may be arbitrarily dependent, even linearly dependent, and all bounds remain uniform as the covariance matrix becomes singular. Standardizing the coordinates of $W_n$ to have unit variance, suppose each observation has coordinates bounded in magnitude by $B$, and let $Z$ be a centered Gaussian vector with the same covariance as $W_n$. We prove that the Kolmogorov distance between $W_n$ and $Z$ over rectangles is at most $C B n^{-1/2}\log(ep)\,\mathbb{E}\|Z\|_\infty$, with no restriction on the covariance matrix. Matching lower bounds for centrally symmetric observations show that this rate is sharp up to absolute constants across Gaussian widths $\mathbb{E}\|Z\|_\infty$ ranging from constant order to $\sqrt{\log(ep)}$. Under a $q$th moment bound $B^q$ ($q>2$) on the maximum norm of the observations, we obtain the matching rate $C_q B n^{-1/2+1/q}\{\log(ep)\}^{1-1/q}\mathbb{E}\|Z\|_\infty$. We also establish bounds for sub-exponential coordinates, allow $B$ to grow with $n$, and derive fourth-moment refinements when large observations contribute little to individual coordinate variances, including the unavoidable $n^{-1/4}$ rate at $q=4$.

## Lean verification

The [verification guide](lean-rectangle-clt-arxiv-v2/README.md) explains how to reproduce the checks. The [statement table](lean-rectangle-clt-arxiv-v2/Statement-map.csv) pairs all 33 named results with Lean declarations. The [Appendix H table](lean-rectangle-clt-arxiv-v2/H-map.csv) traces 12 numbered displays and 21 further steps in the proof of Proposition H.1. The [release record](LEAN_VERIFICATION_V2.md) distinguishes these comparisons from Lean’s checks of the proofs.

## First version and supplement, 16 November 2026

The [v1 verification guide](LEAN_VERIFICATION_V1.md) covers the original paper and its separate supplement. [Blue Blueprint for v1](https://vc2015.github.io/rectangle-clt-singular/blueprint/) · [v1 Blueprint PDF](https://vc2015.github.io/rectangle-clt-singular/blueprint/rectangle-clt-blueprint.pdf)

| Material | PDF | Sources |
| --- | --- | --- |
| Main paper, 107 pages | [Read the paper](research-rectangle-clt-singular/Rectangle_CLT_arXiv_2026-11-16.pdf) | [LaTeX](research-rectangle-clt-singular/Rectangle_CLT_arXiv_2026-11-16.tex) · [arXiv source ZIP](research-rectangle-clt-singular/Rectangle_CLT_arXiv_2026-11-16_source.zip) |
| Supplemental Material, 28 pages | [Read Appendices G–I](research-rectangle-clt-singular/Rectangle_CLT_Supplement_2026-11-16.pdf) | [LaTeX](research-rectangle-clt-singular/Rectangle_CLT_Supplement_2026-11-16.tex) · [Source ZIP](research-rectangle-clt-singular/Rectangle_CLT_Supplement_2026-11-16_source.zip) · [Build guide](research-rectangle-clt-singular/Rectangle_CLT_Supplement_README.md) |

The supplement contains the dimension-logarithm cap, the correlation-gap proof, and the exceptional-correlation-budget proof. It preserves Appendix labels G, H, and I. Corollaries 4 and 5 remain stated in the main paper. Save the two PDFs in the same folder to follow cross-document links in readers that support them.

For v1, Lean checks 39 of the 40 named results as stated. For Lemma E.1 it makes the envelope condition $A\ge 0$ explicit, as used in the proof. The correspondence records cover all 34 explicit proof environments, including those in the supplement. Theorem 1 of the December revision proves the conjecture stated in v1. [Theorem-to-Lean index](lean-rectangle-clt-arxiv-v1/STATUS.md) · [Proof correspondence](lean-rectangle-clt-arxiv-v1/correspondence/final-coverage.json) · [Reproducing the checks](lean-rectangle-clt-arxiv-v1/REPRODUCIBILITY.md)

The [7 November V4 certificate](LEAN_VERIFICATION.md) covers the 31 proved statements of that earlier manuscript.

The [provenance guide](PROVENANCE.md) records the selected history, original dates, commit mapping, and checksums. Historical manuscripts and original verification records are retained without editing their contents. The wider HDCLTs research repository remains private. The first public release of this selected archive is 16 November 2026; retained earlier commit dates describe development history, not earlier public availability.

The [v1 submission checks](research-rectangle-clt-singular/Rectangle_CLT_arXiv_2026-11-16_checks.md) describe the PDF/source validation.
