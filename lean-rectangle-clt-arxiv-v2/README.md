# Lean verification of the second version

Lean proves the two rectangle bounds in Theorem 1 with one absolute constant fixed before the dimensions, independent array and probability law. The proof permits singular covariance and imposes no correlation gap. The bound that resolves the earlier Conjecture 1 is
$$
 \rho(W,Z)\le C\min\{1,\delta\,\mathbb E\|Z\|_\infty\log(ep)\}.
$$
Theorem `SharpV9.theorem_one` has type `SharpV9.UnrestrictedCLT`. The definition quantifies over every real matrix $A$ with $AA^\top=\operatorname{Cov}(W)$ and uses $AG$ for the Gaussian comparison vector. `theorem_one_factor_exists` also constructs such a factor for every admissible array. Both results include the dimension bound with $\delta\log^{3/2}(ep)$. Neither theorem takes H.1, a density assertion or a new comparison as an assumption.

The [12 December 2026 manuscript](paper/main.pdf) contains all eight appendices. The [LaTeX source](paper/main.tex) is self-contained. The [source archive](paper/Rectangle_CLT_arxiv-v2.zip) contains only this file. The public tag is `arxiv-v2`. V11 identifies the corresponding verification run. The Lean namespace `SharpV9` preserves earlier declaration names.

The [statement table](Statement-map.csv) pairs each result with Lean. To follow Proposition H.1 in detail, open the [Appendix H guide](Appendix-H.html) locally. Search for H.4, for instance, to see how a bound for two distinct directions gives the third derivative estimate. The [passage table](H-map.csv) records each location.

The recorded Lean 4.19.0 run covers the 178 proof modules in this directory. We checked their hashes and compared the three audit sources and four audit logs byte for byte with the verification archive. The subsequent editorial revision of Appendix H preserved the 33 named statements and the twelve numbered displays there. The tagged source reproduces the authors’ submission file byte for byte. Its 33 named statements and 26 explicit proof environments match the preceding draft. The two tables give line and page numbers for the submitted text. We repeated the manuscript correspondence checks for this edition. The Lean results below come from the recorded run.

## Reading the certificate

The recorded checks cover all 33 named results of the V11 manuscript in `paper/`. The statement map gives the printed page, line, label, principal Lean statements and the reason for each correspondence. Start with its **Audited endpoints** column. Earlier conditional implications remain in the proof source to show what each step uses. Their hypotheses are discharged by the final theorems below. The columns naming v1 predecessors also include the earlier weaker rates for comparison.

| Manuscript | Unconditional Lean result in SharpV9 | Scope |
|---|---|---|
| Proposition H.1 | `appendix_H1`, `outer_supremum` | All signed thresholds, both outer intervals, and positive constants uniform in the array |
| Theorem 1 | `theorem_one`, `theorem_one_factor_exists` | Width and dimension rates including the cap at one |
| Corollaries 1 and 2 | `corollary_one`, `corollary_two` | Normalized bounded observations and the Orlicz transfer |
| Theorem 2 | `theorem_two` | Envelope rate, fourth-moment rate and their minimum for fixed $q>2$ |
| Corollary 3 | `corollary_three_bounded`, `corollary_three_orlicz`, `corollary_three_polynomial` | Projection bounds including deletion of zero-variance faces |
| Proposition 1 | `proposition_one` | Both derivative identities and their bounds |
| Lemma G.2 | `cap_pair_minimum` with v1 single, parallel and rank bounds | The two angle regimes before the geometric mean |

All 33 named statement bodies match V10 after removal of whitespace. The comparison column in `Statement-map.csv` uses the original public v1 as its baseline. `V10-statement-digests.csv` records the immediate predecessor.

The normalized statement digests agree with the pinned v1 main text and supplement for 22 results. Ten statements changed and Proposition H.1 is new. The letters H.1 in the older supplement identify a different result. V11 uses the earlier coarea and tube estimates in Step 7. The unchanged statements retain their v1 proofs, including the lower bounds. In particular, Theorem 8 refers to Theorem 2(ii), whose rate has not changed. The rate in Theorem 2(i) has lost the v1 factor $\log(en)^{1/2-1/q}$. See `SharpV9.Poly.widthRate`. The comparison of labels, definitions, hypotheses and conclusions is a mathematical correspondence review. Lean checks the formal statements and proofs. The TeX and its prose are not inputs to the Lean kernel.

For the Gaussian law and the notation of the original paper, see the [pinned public source](https://github.com/VC2015/rectangle-clt-singular/tree/d54a236fd0d1579dd3770a46e05e1a120d1e26c8/lean-rectangle-clt-arxiv-v1). This run reused the built public libraries and replayed the added modules in dependency order. The public audit contains 182 registered declarations. The overlay audit traverses the transitive dependencies of 825 public theorems in 178 files. A separate audit checks 12 supporting public results for the projection and cap estimates. The lists overlap. The private helper `weighted_threshold_sum_le` enters the transitive audit through `SharpV9.Poly.threshold_bound`. All three audits allow only `propext`, `Classical.choice` and `Quot.sound`. The types and axiom outputs are in `current-audit.txt`, `previous-audit.txt` and `support-audit.txt`.

## Checking the proof against Appendix H

The 33 rows of `H-map.csv` cover the twelve numbered displays and 21 other passages. They are separate from the 33 named results in `Statement-map.csv`. Each row identifies a TeX anchor, page, the mathematical step, the Lean declarations, and where the formal representation differs. Pages refer to the enclosed PDF. `correspondence.py` checks the anchors, their hashes, declaration locations, recorded types and audit coverage.

Lean checks substantially more than the presence of these names. For each of ten results, `CheckRoute.lean` traverses the proof and its dependencies and requires all 163 distinct declarations in the Appendix H map. It rejects the two older integrated arguments, the earlier tilted fourth-moment and square-root bounds, their former combination, and the diagonal-only route to the third derivative. The exact seven excluded names and ten targets are printed in `route-audit.txt`. Those older lemmas remain valid separately. The check establishes use somewhere in the transitive proof, without determining which TeX sentence a lemma expresses.

## How H.1 enters Theorem 1

For the normalized seeded expectation $P$, let $w=(2p)^3$. The premise `EntropyIncrement B c D` in `SharpV9/Main.lean` asks for a uniform bound

$$
 |P(v)-P(u)|\le D h\kappa L
 \quad\text{if}\quad
 0\le u\le v\le\tfrac12,\qquad
 v\le (hw)^2\ \text{or}\ u\ge w^{-2}.
$$

Here $B\delta\le h$ and $hL\le c$. The definition `H1Target` in `Uniform.lean` asks for fixed $B\ge8$, $c>0$ and $D\ge0$ satisfying this condition. The theorem `unrestricted_of_H1` gives both rates with one constant fixed before the dimensions and the probability law. The theorem covers arbitrary thresholds of the full face smoother. The two intervals may overlap. The old Appendix G bounds suffice on the intervening interval, and the ordinary derivative bound suffices on $[1/2,1]$. These integrations and the final smoothing and Gaussian width comparison are checked.

In `Unconditional.lean`, `appendix_H1` applies `revision_H1` to the proved `tilt_identity`. The latter derives from the closure of the range of the diffusion generator. The actual path estimates in `coupled_bounds` and the two integrated errors in `revision_estimates` discharge the analytic hypotheses of the signed flow argument. Theorem `outer_supremum` then writes the pointwise assertion as the printed supremum. See [the proof notes](PROOF_NOTES.md) for the analytic details and the normalization of the finite measure.

## Reproduction

Use Bash, Git, Python 3 and elan with Lean 4.19.0. From the unpacked directory run the following command with network access on the first run.

```bash
bash verify.sh
```

The script fetches the four required directories at the pinned commit and uses the public Lake manifest. To reuse a clean checkout, pass its root as the first argument to `verify.sh`. Lake prepares the public dependencies. The script checks Lean 4.19.0, runs the public audit and compiles the 178 local modules in the order in `modules.txt` into a fresh directory under `.build/`. The public support audit, aggregate audit, dependency checks and correspondence checks follow. The logs from each replay go under `.build/`.

For the recorded run we reused the pinned public build and rechecked its audits. We compiled all 178 local modules from source into a separate build directory, scheduling independent modules in parallel. The full aggregate and dependency outputs agreed with the incremental run. The file `build-report.txt` lists each input hash. The archive includes the sources, manuscript, tests, recorded outputs and checksums. It excludes compiled libraries.

To compile the self-contained manuscript, run `pdflatex main.tex` three times from the `paper` directory with a standard TeX Live installation. The statement map uses the pagination of the supplied PDF.

To check the saved files without running Lean, use

```bash
sha256sum -c SHA256SUMS
python3 correspondence.py
```

The second command checks the contents against the recorded audit. A fresh proof replay requires `verify.sh`.

To check the comparison with the first version from this directory in a full clone, run

```sh
python3 correspondence.py --public-tex \
  ../research-rectangle-clt-singular/Rectangle_CLT_arXiv_2026-11-16.tex \
  ../research-rectangle-clt-singular/Rectangle_CLT_Supplement_2026-11-16.tex
```

The script checks both source hashes. The output with these options is saved in `correspondence.txt`.

After proof edits, `python3 generate_audit.py` regenerates `modules.txt` and `AuditV11.lean`. It reads the public theorem declarations, the statement map and the Appendix H map. Review both maps and `CheckRoute.lean` before updating a certificate. To regenerate the offline guide from the enclosed logs, run `python3 make_guide.py`.
