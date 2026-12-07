# Exact Four-Candidate and Fixed-Electorate Distortion in Online Voting

Yuanhongde Wang · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · cs.GT · 7 December 2026

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24927843.svg)](https://doi.org/10.5281/zenodo.24927843)

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification transcript](scripts/results.txt) · [Build status](BUILD_STATUS.txt)

In each round the rule sees every voter's ranking of all candidates that have arrived. It can keep the incumbent or select the new arrival. Both results concern the cost of the terminal winner relative to the cheapest of all candidates.

| Fixed parameter | Sharp guarantee | Finite witness |
| --- | --- | --- |
| Four candidates, deterministic rule, supremum over finite electorates | The unique positive root of $x^4+2x^3-8x^2-26x-97$, approximately **3.767894700275** | A 42-voter decision tree forces at least $109/29>\sqrt{13}$. Five rationally approximated voter masses approach the sharp value. |
| $n$ voters, randomized rule against oblivious inputs, supremum over finite horizons | **$3-2/n$**, attained as a uniform guarantee by persistent Random Dictatorship | A binary-tree construction forces at least $683/312$ for three voters and $203/80>5/2$ for five. |

Ghasemi, Seddighin and Seddighin introduced the model and proved the three-candidate deterministic value and the Random Dictatorship upper bound. Fujii, Oh and Sakaue established the unrestricted full-ranking values $2+\sqrt5$ and $3$. The fixed-electorate lower bound here adapts their pointer tree by assigning blocks of levels to individual voters. [Distortion in Online Voting, v1](https://arxiv.org/abs/2611.25709v1) · [Stay or Switch?, v1](https://arxiv.org/abs/2611.30683v1)

## Replay the certificates

From the repository root, run the following in Bash with Python 3.9 or later.

```bash
set -o pipefail
export OPENBLAS_NUM_THREADS=1
scripts/verify.sh | diff -u scripts/results.txt -
```

A successful replay produces an empty diff. The suite uses the Python standard library and requires assertions to be enabled.

- [Deterministic certificates](scripts/metric_probe.py) reconstruct all ten heights per winner, check the 44 rational duals on 9,999 tuples, verify the 96 exceptional columns, and check the finite leaf metrics and their four distance-LP duals. The integer and sparse rational multipliers are in [dual_weights.txt](scripts/dual_weights.txt) and [leaf_metric_duals.txt](scripts/leaf_metric_duals.txt).
- [Executable rule](scripts/four_candidate_rule.py) chooses an incumbent from the current ballot counts. Its exhaustive replay covers 13,351 canonical profiles with up to four voters.
- [Fixed-electorate verifier](scripts/randomized_probe.py) enumerates the 128 pointer assignments on the eight-leaf tree and solves the resulting decision problem by backward induction. It checks the finite larger-horizon bounds arithmetically. Section 5 of the paper proves the block recurrence for arbitrary depths.

The optional LP discovery program can be run with `OPENBLAS_NUM_THREADS=1 python3 scripts/search_certificates.py` in an environment containing NumPy and SciPy. The tested versions were 2.5.5 and 1.18.1. Its floating-point search proposes certificates for exact verification.

## Check the Lean proofs

The standalone Lake project pins Lean 4.33.1 and a mathlib revision. With Elan installed, use these commands from the repository root.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
lake env lean lean/OnlineVotingDistortion.lean
```

The equivalent command used with the preinstalled mathlib environment was

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/OnlineVotingDistortion.lean
```

The proof file checks the positive quartic root and its enclosure, all 96 exceptional columns, the limiting masses' four equalities, the finite comparisons, the survival recurrence and the fixed-electorate ratio identities. The probability argument and the passage from finite elections to the suprema are in the manuscript. The verification log lists the axiom dependencies of all 13 exported theorems. [Lean source](lean/OnlineVotingDistortion.lean) · [Lean log](lean/verification.log)

## Build the paper

```bash
cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

The repository includes the generated bibliography and LaTeX auxiliary file so the first pass from a checkout already has resolved citations and cross-references. BibTeX rebuilds the bibliography from [references.bib](paper/references.bib).

## Citation and licenses

The manuscript and its sources in `paper/` are © 2026 Yuanhongde Wang, licensed under [CC BY 4.0](paper/LICENSE). The code, proof files, certificate data and accompanying software documentation use the [MIT License](LICENSE). The archive is deposited at [https://doi.org/10.5281/zenodo.24927843](https://doi.org/10.5281/zenodo.24927843). [Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json)
