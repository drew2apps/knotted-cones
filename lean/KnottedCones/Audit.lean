/- The build fails here if one of the theorems below depends on an axiom other than the three standard ones of Lean. -/
import KnottedCones.Controls

open Lean Elab Command

/-- Fails unless each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " names:ident+ : command => do
  for id in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverload id
    let used ← liftCoreM <| collectAxioms name
    let other := used.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless other.isEmpty do throwErrorAt id "{name} depends on {other}"
    logInfoAt id m!"{name}: standard axioms only"

#assert_standard_axioms
  brouwer_fixed_point
  KnottedCone.ConeTube.four_point_ineq
  KnottedCone.ConeTube.k_lt
  KnottedCone.Rope.length_ge
  KnottedCone.SolidConeTube.coneTube
  KnottedCone.SolidConeTube.k_lt
  KnottedCone.straight_solidConeTube
  KnottedCone.Deformation.line_persists
  KnottedCone.DeformsFrom.fourPointLine
  KnottedCone.TrefoilArc.fourPointLine
  KnottedCone.trefoil_uniqueLine
  KnottedCone.trefoil_cone_k_lt
  KnottedCone.trefoil_solid_cone_k_lt
  KnottedCone.trefoil_ten_degree_arm
  KnottedCone.trefoil_rope_length
  KnottedCone.trefoil_is_trefoilArc
  KnottedCone.FigureEightArc.fourPointLine
  KnottedCone.fig8_uniqueLine
  KnottedCone.figureEight_cone_k_lt
  KnottedCone.figureEight_solid_cone_k_lt
  KnottedCone.figureEight_ten_degree_arm
  KnottedCone.figureEight_rope_length
  KnottedCone.figureEight_is_figureEightArc
  KnottedCone.straight_not_trefoil
  KnottedCone.straight_not_figureEight
  KnottedCone.model_line_order
