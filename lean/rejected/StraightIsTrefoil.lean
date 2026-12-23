import KnottedCones

open Set Real
namespace KnottedCone

/- False statement: a constant deformation makes a straight arc a trefoil arc. -/
theorem should_fail : TrefoilArc (-3) 3 (fun t => (!₂[t, 0, 0] : E3)) := by
  refine ⟨by norm_num, LinearIsometryEquiv.refl ℝ E3, fun _ => trefoil, fun _ => trefoil', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (continuous_trefoil.comp continuous_snd).continuousOn
  · exact fun s _ t _ => (hasDerivAt_trefoil t).hasDerivWithinAt
  · exact (continuous_trefoil'.comp continuous_snd).continuousOn
  · exact fun s _ t _ => trefoil'_ne_zero t
  · exact fun s _ => trefoil_exposed
  · intro t _
    have e : t = -3 + 6 * (t - -3) / (3 - -3) := by rw [show (3 : ℝ) - -3 = 6 by norm_num]; ring
    exact congrArg trefoil e
  · intro t _; first | rfl | (simp [trefoil])

end KnottedCone
