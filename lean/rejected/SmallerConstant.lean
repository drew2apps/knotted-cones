import KnottedCones

open Set Real
namespace KnottedCone

/- False statement: the constant lowered to 0.178. -/
theorem should_fail {k a b : ℝ} {g T : ℝ → E3} (h : ConeTube k a b g T) (hg : TrefoilArc a b g) : k < 0.178 := by
  have := h.k_lt hg.fourPointLine
  have := h.lt_plastic hg.fourPointLine
  first | exact this | linarith | nlinarith

end KnottedCone
