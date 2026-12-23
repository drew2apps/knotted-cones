# Lean proofs

Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Build with `lake exe cache get`, then `lake build`.

| file in `KnottedCones/` | content |
|---|---|
| `Geometry.lean` | A cone tube of taper `k` that meets a line in four points in the order 3, 1, 4, 2 satisfies the inequality of Theorem A, so `k < 0.17903`. A rope with such a line has length at least `3π + 1`. |
| `Discs.lean` | A solid cone of taper `k ≤ 1/2`, made of disjoint flat discs with rounded ends, is a cone tube of taper `k (1 - k/2)`. So such a cone with a line as above has `k < 0.19879`. |
| `Brouwer.lean` | The Brouwer fixed-point theorem, by harfe (MIT licence, see `third_party/`). |
| `Persistence.lean` | If a model arc has exactly one such line, and that line is nondegenerate, then every arc deformable from the model with its ends in view has one too. |
| `Trefoil.lean`, `FigureEight.lean` | The standard trefoil and figure-eight arcs are such models. This gives the bounds for both knots and their mirror images. |
| `Controls.lean` | The hypotheses are neither empty nor too weak: the model arcs satisfy them, and a straight arc does not. |
| `Audit.lean` | The build fails if a main theorem uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. |

## From the paper to Lean

| paper | Lean (namespace `KnottedCone`) |
|---|---|
| Definitions of cone tube, rope, solid cone tube, admissible deformation | `ConeTube`, `Rope`, `SolidConeTube`, `Deformation` |
| Theorem A for an arc with a 3142 line | `ConeTube.four_point_ineq`, `ConeTube.k_lt` |
| Theorem B for an arc with a 3142 line | `Rope.length_ge` |
| Discs and balls; Theorem A′ for an arc with a 3142 line | `SolidConeTube.coneTube`, `SolidConeTube.k_lt` |
| Persistence of the line | `Deformation.line_persists`, `DeformsFrom.fourPointLine` |
| The model arcs have exactly one line | `trefoil_uniqueLine`, `fig8_uniqueLine` |
| Theorem C | `trefoil_cone_k_lt`, `trefoil_solid_cone_k_lt`, `trefoil_rope_length`, `figureEight_cone_k_lt`, `figureEight_solid_cone_k_lt`, `figureEight_rope_length` |

## Not formalised

- The theorem of Budney, Conant, Scannell and Sinha, and so Theorems A, A′ and B for knots other than the trefoil and the figure-eight.
- That an arc with exposed ends tied in a trefoil or a figure-eight satisfies the hypothesis of Theorem C.
- The refinement for short tubes, the version for other width profiles, and the example of Theorem D.

## Statements that must fail

The files in `rejected/` state variants that are false or not proved, with proofs that imitate the real ones: a smaller constant, a longer
rope, two points exchanged, a straight arc as a trefoil, and discs exchanged for balls without the loss. `sh check_rejected.sh` confirms that Lean rejects each of them.
