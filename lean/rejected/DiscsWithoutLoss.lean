import KnottedCones

open Set Real
namespace KnottedCone

/- Unproved statement: disjoint discs give disjoint balls of the full diameter. -/
theorem should_fail {k a b : ℝ} {g T : ℝ → E3} (h : SolidConeTube k a b g T) (hk : k ≤ 1 / 2) : ConeTube k a b g T := by
  have h1 := h.coneTube hk
  refine ⟨h.k_pos, h.a_pos, h.deriv, h.unit, h.curv, fun s hs t ht hst => ?_⟩
  have h2 := h1.apart s hs t ht
  first | exact h2 hst | linarith [h2 (by nlinarith)] | nlinarith [h2 (by nlinarith)]

end KnottedCone
