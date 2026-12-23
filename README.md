# Knotted cones

[![CI](https://github.com/drew2apps/knotted-cones/actions/workflows/ci.yml/badge.svg)](https://github.com/drew2apps/knotted-cones/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25583270.svg)](https://doi.org/10.5281/zenodo.25583270)

Certificates, programs and Lean proofs for the paper

> Drew Carlson, **How steep can a knotted cone be?**, 2026. [PDF](paper/knotted-cones.pdf)

A tapered tube, such as a horn or a soft robot arm, can be tied in a knot with both ends sticking out only if it does not
widen too fast. The paper bounds the opening angle of the cone from both sides:

| tube tied in a trefoil, ends exposed | possible at | impossible from |
|---|---|---|
| swept out by balls | 9.20° | 10.28° |
| solid cone with flat round cross-sections and rounded ends | 9.17° | 11.36° |

The upper bounds hold for every knot whose second Conway coefficient is not zero. The same argument shows that a rope tied
in such a knot with exposed ends is at least 3π + 1 times as long as it is wide.

![The certified knotted cone, and its centreline with the two rays that close the knot](paper/figures/certified_cone.png)

## What supports what

| statement in the paper | support | where |
|---|---|---|
| Bounds for an arc that meets a line in four points in the order 3, 1, 4, 2 | proof in the paper, checked in Lean | `lean/KnottedCones/Geometry.lean` |
| From flat discs to balls: a solid cone of taper k is a ball tube of taper k(1 − k/2) | proof in the paper, checked in Lean | `lean/KnottedCones/Discs.lean` |
| Theorem C: all bounds for arcs deformable to a standard trefoil or figure-eight arc | proof in the paper, checked in Lean | `lean/KnottedCones/` |
| Theorems A, A′ and B: all knots with c₂ ≠ 0 | proof in the paper, from a theorem of Budney, Conant, Scannell and Sinha; not in Lean | `paper/` |
| Theorem D: a knotted cone at 9.2° | computation in exact arithmetic and a lemma in the paper | `certificate/` |
| Table 2 and the conjecture in Section 7 | numerical evidence only | `search/` |

Table 1 of the paper gives the full list.

## Contents

```
paper/         source and PDF of the paper; figures/make_figures.py draws the figures
certificate/   the two knotted cones as integer data, the exact checker and its tests
lean/          the Lean 4 proofs (a Lake project)
search/        numerical searches and their results; not used in any proof
```

## Checking the results

**Theorem D** (Python 3.9 or later, standard library only; a few seconds for each curve)

```sh
python3 certificate/certify.py certificate/cone_48.json
python3 certificate/certify.py certificate/cone_61.json
python3 certificate/test_certify.py
```

The first two commands print the measured quantities and end with `CERTIFIED: True`; the recorded outputs are
`certificate/expected_48.txt` and `expected_61.txt`. The third runs the tests, which include altered curves that must be
refused. All decisions use integers and fractions. The checker is about 300 lines, and its header lists what it proves.

**Lean proofs** (needs [elan](https://github.com/leanprover/elan); the versions of Lean and Mathlib are pinned)

```sh
cd lean
lake exe cache get      # compiled Mathlib
lake build              # builds everything; fails if a theorem uses a non-standard axiom
sh check_rejected.sh    # false and unproved variants of the theorems must be rejected
```

The main theorems are `trefoil_cone_k_lt`, `trefoil_solid_cone_k_lt`, `trefoil_rope_length` and the same three for
`figureEight`, in the namespace `KnottedCone`. See [`lean/README.md`](lean/README.md).

**Searches and figures** (a C compiler, and the Python packages in `requirements.txt`)

```sh
pip install -r requirements.txt
make -C search
python3 search/run_search.py --quick        # seconds; without --quick, about a quarter of an hour on two cores
python3 search/certified_lines.py           # the 3142 lines of the two certified cones, about a minute
search/reduce_lines 8_2 400000 1            # tries to remove all 3142 lines, about a minute
python3 paper/figures/make_figures.py
```

See [`search/README.md`](search/README.md). The paper itself compiles with `pdflatex knotted-cones.tex`, run twice in `paper/`.

The first two parts, and a short trial of the third, run on every push (`.github/workflows/ci.yml`).

## Citation

Please cite the paper and the archived version of this repository; see [`CITATION.cff`](CITATION.cff).

## Licence

Code, Lean files and data: Apache License 2.0 (`LICENSE`). The paper and its figures: CC BY 4.0 (`paper/LICENSE`).
`lean/KnottedCones/Brouwer.lean` is by [harfe](https://github.com/harfe/fixed-point-theorems-lean4) under the MIT licence
(`lean/third_party/`).

AI tools were used in preparing the paper and this repository, as described in the appendix of the paper. Questions and
corrections are welcome as [issues](https://github.com/drew2apps/knotted-cones/issues).
