/- Controls: the definitions are not vacuous and not too generous. -/
import Mathlib
import KnottedCones.Brouwer
import KnottedCones.Geometry
import KnottedCones.Persistence
import KnottedCones.Trefoil
import KnottedCones.FigureEight

open Set Real
namespace KnottedCone

/-- The only line of the standard trefoil, written out: its points are met in the order 3, 1, 4, 2. (`rejected/WrongOrder.lean` is the same proof
with points 1 and 3 exchanged, and must fail.) -/
theorem model_line_order : Sbtw ℝ (trefoil w) (trefoil (-((1 + √2) * w))) (trefoil ((1 + √2) * w)) := by
  have h := sub_eq_zero.1 (congrArg Prod.fst lineMap_lineParam)
  have h' : trefoil (-((1 + √2) * w)) = (1 - (√2 - 1)) • trefoil w + (√2 - 1) • trefoil ((1 + √2) * w) := h
  refine sbtw_of_eq (by linarith [s_gt]) (by linarith [s_lt]) h' fun e => ?_
  have := trefoil_injective e
  nlinarith [w_pos, s_gt]

/-- An arc whose first coordinate increases has no four-point line of the forbidden kind ... -/
lemma no_line_of_strictMono {a b : ℝ} {g : ℝ → E3} (h : StrictMonoOn (fun t => g t 0) (Icc a b)) : ¬ FourPointLine a b g := by
  rintro ⟨t₁, t₂, t₃, t₄, h1, h2, h3, h4, h5, S1, -⟩
  obtain ⟨c, c0, c1, hc⟩ := exists_weight_of_sbtw S1
  have e : g t₁ 0 = (1 - c) * g t₃ 0 + c * g t₄ 0 := by simpa using congrArg (fun p : E3 => p 0) hc
  have a1 : g t₁ 0 < g t₃ 0 := h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (h2.trans h3)
  have a2 : g t₁ 0 < g t₄ 0 := h ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ((h2.trans h3).trans h4)
  nlinarith

/-- ... so **the trefoil is knotted**: a straight segment, or any arc advancing in a fixed direction, is not a trefoil arc. -/
theorem straight_not_trefoil {a b : ℝ} {g : ℝ → E3} (h : StrictMonoOn (fun t => g t 0) (Icc a b)) : ¬ TrefoilArc a b g :=
  fun hg => no_line_of_strictMono h hg.fourPointLine

/-- **The figure-eight is knotted** in the same sense. -/
theorem straight_not_figureEight {a b : ℝ} {g : ℝ → E3} (h : StrictMonoOn (fun t => g t 0) (Icc a b)) : ¬ FigureEightArc a b g :=
  fun hg => no_line_of_strictMono h hg.fourPointLine

end KnottedCone
