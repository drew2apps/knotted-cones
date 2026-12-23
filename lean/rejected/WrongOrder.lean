import KnottedCones

open Set Real
namespace KnottedCone

/- False statement: `model_line_order` with points 1 and 3 exchanged, same proof. -/
theorem should_fail : Sbtw ℝ (trefoil (-((1 + √2) * w))) (trefoil w) (trefoil ((1 + √2) * w)) := by
  have h := sub_eq_zero.1 (congrArg Prod.fst lineMap_lineParam)
  have h' : trefoil w = (1 - (√2 - 1)) • trefoil (-((1 + √2) * w)) + (√2 - 1) • trefoil ((1 + √2) * w) := h
  refine sbtw_of_eq (by linarith [s_gt]) (by linarith [s_lt]) h' fun e => ?_
  have := trefoil_injective e
  nlinarith [w_pos, s_gt]

end KnottedCone
