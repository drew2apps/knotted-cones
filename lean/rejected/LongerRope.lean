import KnottedCones

open Set Real
namespace KnottedCone

/- Unproved statement: the rope bound raised by 0.1. -/
theorem should_fail {a b : ℝ} {g T : ℝ → E3} (h : Rope a b g T) (hg : TrefoilArc a b g) : 3 * π + 1.1 ≤ b - a := by
  have := h.length_ge hg.fourPointLine
  first | exact this | linarith | nlinarith [pi_gt_three]

end KnottedCone
