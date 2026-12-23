/-
Solid cones made of flat discs.

A *solid cone tube* of taper `k` is a curve that obeys the bend rule and whose flat normal discs of diameter `k * s`, together with a half-ball that
rounds each end, are pairwise disjoint. The theorem of this file: for `k ≤ 1/2` it is a cone tube (in the sense of balls, `Geometry.lean`) of taper
`k * (1 - k / 2)`. So the bounds for trefoil and figure-eight tubes hold for solid cones with this change.

The key is a statement about the distance `ρ` from a fixed point `x` to the curve. Write `K = k / 2` and let `q` be the derivative of `ρ ^ 2 / 2`. If
the curve moves away from `x` up to the time `t` but stays inside the discs, then `ρ cos y + q sin y`, where `y` is the angle through which the curve
can still turn before `t`, grows at least at the rate `sin y`. So the curve cannot stay much closer to `x` than half its width.
-/
import Mathlib
import KnottedCones.Geometry

open InnerProductGeometry Real Set Filter Topology
open scoped RealInnerProductSpace

namespace KnottedCone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Solid cone tubes -/

/-- The flat disc of diameter `k * s` normal to the curve at `s`. -/
def disc (k : ℝ) (g T : ℝ → V) (s : ℝ) : Set V := {x | ‖x - g s‖ ≤ k * s / 2 ∧ ⟪x - g s, T s⟫ = 0}

/-- The open half-ball that rounds the thin end. -/
def thinCap (k a : ℝ) (g T : ℝ → V) : Set V := {x | ‖x - g a‖ ≤ k * a / 2 ∧ ⟪x - g a, T a⟫ < 0}

/-- The open half-ball that rounds the thick end. -/
def thickCap (k b : ℝ) (g T : ℝ → V) : Set V := {x | ‖x - g b‖ ≤ k * b / 2 ∧ 0 < ⟪x - g b, T b⟫}

/-- `g` is the centreline, parametrised by arc length on `[a, b]`, of a solid cone: its radius of curvature is at least half the width `k * s`, and
its normal discs and the two rounded ends are pairwise disjoint. -/
structure SolidConeTube (k a b : ℝ) (g T : ℝ → V) : Prop where
  k_pos : 0 < k
  a_pos : 0 < a
  deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g (T s) (Icc a b) s
  unit : ∀ s ∈ Icc a b, ‖T s‖ = 1
  curv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖T s - T t‖ ≤ 2 / (k * s) * (t - s)
  discs : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≠ t → Disjoint (disc k g T s) (disc k g T t)
  thin : ∀ s ∈ Icc a b, Disjoint (thinCap k a g T) (disc k g T s)
  thick : ∀ s ∈ Icc a b, Disjoint (thickCap k b g T) (disc k g T s)
  caps : Disjoint (thinCap k a g T) (thickCap k b g T)

/-! ### Zeros of a continuous function -/

/-- A continuous function that is positive at `d` has a last zero before `d`, or is positive throughout. -/
lemma last_zero {q : ℝ → ℝ} {c d : ℝ} (hq : ContinuousOn q (Icc c d)) (hd : 0 < q d) :
    (∃ w ∈ Icc c d, q w = 0 ∧ ∀ v ∈ Icc w d, 0 ≤ q v) ∨ ∀ v ∈ Icc c d, 0 < q v := by
  by_cases hne : (Icc c d ∩ q ⁻¹' {0}).Nonempty
  · left
    have hcl : IsCompact (Icc c d ∩ q ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset (hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨w, ⟨hw, hw0⟩, hmax⟩ := hcl.exists_isGreatest hne
    refine ⟨w, hw, hw0, fun v hv => ?_⟩
    by_contra hneg
    have hneg := lt_of_not_ge hneg
    have hvI : Icc v d ⊆ Icc c d := Icc_subset_Icc (hw.1.trans hv.1) le_rfl
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hv.2 (hq.mono hvI) ⟨hneg.le, hd.le⟩
    have h1 : z ≤ w := hmax ⟨hvI hz, hz0⟩
    have h2 : z = v := le_antisymm (h1.trans hv.1) hz.1
    rw [h2] at hz0
    linarith
  · right
    intro v hv
    by_contra hneg
    have hneg := le_of_not_gt hneg
    have hvI : Icc v d ⊆ Icc c d := Icc_subset_Icc hv.1 le_rfl
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hv.2 (hq.mono hvI) ⟨hneg, hd.le⟩
    exact hne ⟨z, hvI hz, hz0⟩

/-- A continuous function that is negative at `c` has a first zero after `c`, or is negative throughout. -/
lemma first_zero {q : ℝ → ℝ} {c d : ℝ} (hq : ContinuousOn q (Icc c d)) (hc : q c < 0) :
    (∃ w ∈ Icc c d, q w = 0 ∧ ∀ v ∈ Icc c w, q v ≤ 0) ∨ ∀ v ∈ Icc c d, q v < 0 := by
  have hm : MapsTo (fun v : ℝ => -v) (Icc (-d) (-c)) (Icc c d) := fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hq' : ContinuousOn (fun v => -q (-v)) (Icc (-d) (-c)) := (hq.comp continuousOn_neg hm).neg
  rcases last_zero hq' (by simpa using hc) with ⟨w, hw, h0, h⟩ | h
  · refine Or.inl ⟨-w, hm hw, by simpa using h0, fun v hv => ?_⟩
    have := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [neg_neg] at this
    linarith
  · refine Or.inr fun v hv => ?_
    have := h (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [neg_neg] at this
    linarith

/-! ### The remaining angle and two integrals -/

/-- The angle through which a curve that bends as hard as it may turns between the arc lengths `w` and `m` (negative if `m < w`). -/
noncomputable def ang (K m w : ℝ) : ℝ := (log m - log w) / K

lemma ang_self (K m : ℝ) : ang K m m = 0 := by simp [ang]

lemma hasDerivAt_ang {K m w : ℝ} (hK : 0 < K) (hw : 0 < w) : HasDerivAt (ang K m) (-(1 / (K * w))) w := by
  have h := ((hasDerivAt_log hw.ne').const_sub (log m)).div_const K
  exact h.congr_deriv (by field_simp)

/-- An antiderivative of `sin (ang K m w)`. -/
noncomputable def sinInt (K m w : ℝ) : ℝ := K * w * (K * sin (ang K m w) + cos (ang K m w)) / (1 + K ^ 2)

/-- An antiderivative of `cos (ang K m w)`. -/
noncomputable def cosInt (K m w : ℝ) : ℝ := K * w * (K * cos (ang K m w) - sin (ang K m w)) / (1 + K ^ 2)

lemma hasDerivAt_sinInt {K m w : ℝ} (hK : 0 < K) (hw : 0 < w) : HasDerivAt (sinInt K m) (sin (ang K m w)) w := by
  have h := hasDerivAt_ang (m := m) hK hw
  have h1 := (((hasDerivAt_id' w).const_mul K).fun_mul ((h.sin.const_mul K).fun_add h.cos)).div_const (1 + K ^ 2)
  refine h1.congr_deriv ?_
  have : (1 + K ^ 2) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDerivAt_cosInt {K m w : ℝ} (hK : 0 < K) (hw : 0 < w) : HasDerivAt (cosInt K m) (cos (ang K m w)) w := by
  have h := hasDerivAt_ang (m := m) hK hw
  have h1 := (((hasDerivAt_id' w).const_mul K).fun_mul ((h.cos.const_mul K).fun_sub h.sin)).div_const (1 + K ^ 2)
  refine h1.congr_deriv ?_
  have : (1 + K ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-! ### The distance from a fixed point -/

/-- While the curve approaches `x`, the distance does not increase. -/
lemma norm_le_of_approach {g T : ℝ → V} {x : V} {c d : ℝ} (hcd : c ≤ d)
    (hder : ∀ w ∈ Icc c d, HasDerivWithinAt g (T w) (Icc c d) w) (hq : ∀ w ∈ Icc c d, ⟪g w - x, T w⟫ ≤ 0) :
    ‖g d - x‖ ≤ ‖g c - x‖ := by
  have hanti : AntitoneOn (fun w => ‖g w - x‖ ^ 2) (Icc c d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c d) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · exact ((hder w hw).sub_const x).norm_sq.continuousWithinAt
    · rw [interior_Icc] at hw
      have h1 := (hder w ⟨hw.1.le, hw.2.le⟩).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
      exact (h1.sub_const x).norm_sq.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hw
      have h1 := (hder w ⟨hw.1.le, hw.2.le⟩).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
      rw [(h1.sub_const x).norm_sq.deriv]
      linarith [hq w ⟨hw.1.le, hw.2.le⟩]
  have h := hanti (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The progress of the curve in the direction of one of its tangents. -/
lemma chord_ge {g T : ℝ → V} {K c d m : ℝ} (hK : 0 < K) (hc : 0 < c) (hm : m ∈ Icc c d)
    (hder : ∀ w ∈ Icc c d, HasDerivWithinAt g (T w) (Icc c d) w) (hunit : ∀ w ∈ Icc c d, ‖T w‖ = 1)
    (hcurv : ∀ s ∈ Icc c d, ∀ t ∈ Icc c d, s ≤ t → ‖T s - T t‖ ≤ 2 / (2 * K * s) * (t - s))
    (h1 : ang K m c ≤ π) (h2 : -π ≤ ang K m d) :
    cosInt K m d - cosInt K m c ≤ ⟪g d - g c, T m⟫ := by
  have hm0 : 0 < m := hc.trans_le hm.1
  have hcd : c ≤ d := hm.1.trans hm.2
  have key : ∀ w ∈ Icc c d, cos (ang K m w) ≤ ⟪T w, T m⟫ := by
    intro w hw
    have hw0 : 0 < w := hc.trans_le hw.1
    have e1 : ⟪T w, T m⟫ = cos (angle (T w) (T m)) := by
      have := cos_angle_mul_norm_mul_norm (T w) (T m)
      rw [hunit w hw, hunit m hm] at this
      linarith
    rw [e1]
    rcases le_total w m with hwm | hwm
    · have h3 := turning_of_curv (by positivity : 0 < 2 * K) hc hunit hcurv hw.1 hwm hm.2
      have e2 : 2 / (2 * K) * log (m / w) = ang K m w := by
        rw [log_div hm0.ne' hw0.ne', ang]; field_simp
      rw [e2] at h3
      refine cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (le_trans ?_ h1) h3
      exact div_le_div_of_nonneg_right (sub_le_sub_left (log_le_log hc hw.1) _) hK.le
    · have h3 := turning_of_curv (by positivity : 0 < 2 * K) hc hunit hcurv hm.1 hwm hw.2
      have e2 : 2 / (2 * K) * log (w / m) = -ang K m w := by
        rw [log_div hw0.ne' hm0.ne', ang]; field_simp; ring
      rw [e2, angle_comm] at h3
      rw [← cos_neg (ang K m w)]
      refine cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) ?_ h3
      have h4 : ang K m d ≤ ang K m w :=
        div_le_div_of_nonneg_right (sub_le_sub_left (log_le_log hw0 hw.2) _) hK.le
      linarith
  have hmono : MonotoneOn (fun w => ⟪g w, T m⟫ - cosInt K m w) (Icc c d) := by
    have hd : ∀ w ∈ Ioo c d, HasDerivAt (fun w => ⟪g w, T m⟫ - cosInt K m w) (⟪T w, T m⟫ - cos (ang K m w)) w := by
      intro w hw
      have h3 := (hder w ⟨hw.1.le, hw.2.le⟩).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
      have h4 := (h3.inner ℝ (hasDerivAt_const w (T m))).fun_sub (hasDerivAt_cosInt (m := m) hK (hc.trans hw.1))
      exact h4.congr_deriv (by simp)
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · exact ((hder w hw).continuousWithinAt.inner continuousWithinAt_const).sub
        (hasDerivAt_cosInt hK (hc.trans_le hw.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hw
      exact (hd w hw).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hw
      rw [(hd w hw).deriv]
      linarith [key w ⟨hw.1.le, hw.2.le⟩]
  have h := hmono (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  simp only at h
  rw [inner_sub_left]
  linarith

/-- **Key estimate.** If the curve moves away from `x` on `[c, t]` and stays within half its width of `x`, then `ρ cos y + q sin y` grows at least at the
rate `sin y`. Here `ρ` is the distance to `x`, `q = ⟪g - x, T⟫` and `y = ang K t` is the remaining angle, at most `π / 2`. -/
lemma escape {g T : ℝ → V} {x : V} {K c t : ℝ} (hK : 0 < K) (hc : 0 < c) (hct : c ≤ t)
    (hder : ∀ w ∈ Icc c t, HasDerivWithinAt g (T w) (Icc c t) w) (hunit : ∀ w ∈ Icc c t, ‖T w‖ = 1)
    (hcurv : ∀ w ∈ Icc c t, ∀ z ∈ Icc c t, w ≤ z → ‖T w - T z‖ ≤ 2 / (2 * K * w) * (z - w))
    (hout : ∀ w ∈ Icc c t, 0 ≤ ⟪g w - x, T w⟫) (hin : ∀ w ∈ Icc c t, ‖g w - x‖ ≤ K * w) (hang : ang K t c ≤ π / 2) :
    ‖g c - x‖ * cos (ang K t c) + ⟪g c - x, T c⟫ * sin (ang K t c) + (sinInt K t t - sinInt K t c) ≤ ‖g t - x‖ := by
  have hπ := pi_pos
  have hTc : ContinuousOn T (Icc c t) := continuousOn_of_curv (by positivity : 0 < 2 * K) hc hcurv
  have hgc : ContinuousOn g (Icc c t) := fun w hw => (hder w hw).continuousWithinAt
  have hlip := lipschitz_of_unit hder hunit
  have hy : ∀ w ∈ Icc c t, 0 ≤ ang K t w ∧ ang K t w ≤ π / 2 := by
    intro w hw
    have hw0 : 0 < w := hc.trans_le hw.1
    refine ⟨div_nonneg (sub_nonneg.2 (log_le_log hw0 hw.2)) hK.le, le_trans ?_ hang⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_left (log_le_log hc hw.1) _) hK.le
  have hyc : ContinuousOn (ang K t) (Icc c t) := fun w hw =>
    (hasDerivAt_ang hK (hc.trans_le hw.1)).continuousAt.continuousWithinAt
  set f : ℝ → ℝ := fun w => sinInt K t w - (‖g w - x‖ * cos (ang K t w) + ⟪g w - x, T w⟫ * sin (ang K t w)) with hf
  have hfc : ContinuousOn f (Icc c t) := by
    refine ContinuousOn.sub (fun w hw => (hasDerivAt_sinInt hK (hc.trans_le hw.1)).continuousAt.continuousWithinAt) ?_
    exact ((hgc.sub continuousOn_const).norm.mul (continuous_cos.comp_continuousOn hyc)).add
      (((hgc.sub continuousOn_const).inner hTc).mul (continuous_sin.comp_continuousOn hyc))
  have main : f t ≤ f c := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := f) (a := c) (b := t) (B := fun _ => f c) (B' := fun _ => 0)
      hfc le_rfl continuousOn_const (fun w _ => hasDerivWithinAt_const _ _ _) ?_ (right_mem_Icc.2 hct)
    intro w hw r hr
    have hwI : w ∈ Icc c t := ⟨hw.1, hw.2.le⟩
    have hw0 : 0 < w := hc.trans_le hw.1
    have hKw : 0 < K * w := by positivity
    set ρ := ‖g w - x‖ with hρ
    set q := ⟪g w - x, T w⟫ with hq
    set y := ang K t w with hyd
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hq0 : 0 ≤ q := hout w hwI
    have hcos : 0 ≤ cos y := cos_nonneg_of_mem_Icc ⟨by linarith [(hy w hwI).1], (hy w hwI).2⟩
    -- a direction in which the distance from `x` can be read off near `w`
    obtain ⟨e, he1, he2, he3⟩ : ∃ e : V, (∀ v : V, ⟪v, e⟫ ≤ ‖v‖) ∧ ⟪g w - x, e⟫ = ρ ∧ q / (K * w) ≤ ⟪T w, e⟫ := by
      have hle : ∀ e : V, ‖e‖ = 1 → ∀ v : V, ⟪v, e⟫ ≤ ‖v‖ := fun e he v => by
        have := real_inner_le_norm v e
        rwa [he, mul_one] at this
      rcases hρ0.eq_or_lt with h0 | hpos
      · have hx0 : g w - x = 0 := norm_eq_zero.1 h0.symm
        refine ⟨T w, hle _ (hunit w hwI), by rw [hx0, inner_zero_left]; exact h0, ?_⟩
        rw [hq, hx0, inner_zero_left, zero_div, real_inner_self_eq_norm_sq, hunit w hwI]
        norm_num
      · refine ⟨ρ⁻¹ • (g w - x), hle _ ?_, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, ← hρ, inv_mul_cancel₀ hpos.ne']
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, ← hρ]; field_simp
        · rw [inner_smul_right, real_inner_comm, ← hq, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left hq0 hpos (hin w hwI)
    -- a differentiable lower bound for `ρ cos y + q sin y`
    set m : ℝ → ℝ := fun z => ⟪g z - x, e⟫ * cos (ang K t z)
      + (q + ⟪g z - g w, T w⟫ - (z - w) ^ 2 / (K * w) - ρ * (z - w) / (K * w)) * sin (ang K t z) with hm
    have hmw : m w = ρ * cos y + q * sin y := by simp [hm, he2, hyd]
    have hsub : Ioo w t ⊆ Icc c t := fun z hz => ⟨hw.1.trans hz.1.le, hz.2.le⟩
    have hle : ∀ z ∈ Ioo w t, m z ≤ ‖g z - x‖ * cos (ang K t z) + ⟪g z - x, T z⟫ * sin (ang K t z) := by
      intro z hz
      have hzI := hsub hz
      have hz1 : 0 < z - w := sub_pos.2 hz.1
      have c1 : 0 ≤ cos (ang K t z) := cos_nonneg_of_mem_Icc ⟨by linarith [(hy z hzI).1], (hy z hzI).2⟩
      have s1 : 0 ≤ sin (ang K t z) := sin_nonneg_of_nonneg_of_le_pi (hy z hzI).1 (by linarith [(hy z hzI).2])
      refine add_le_add (mul_le_mul_of_nonneg_right (he1 _) c1) (mul_le_mul_of_nonneg_right ?_ s1)
      have hT : ‖T z - T w‖ ≤ (z - w) / (K * w) := by
        have := hcurv w hwI z hzI hz.1.le
        rw [norm_sub_rev] at this
        refine this.trans (le_of_eq ?_)
        field_simp
      have hg : ‖g z - g w‖ ≤ z - w := by
        have := hlip w hwI z hzI hz.1.le
        rwa [norm_sub_rev] at this
      have e1 : ⟪g z - x, T z⟫ = q + ⟪g z - g w, T w⟫ + ⟪g z - g w, T z - T w⟫ + ⟪g w - x, T z - T w⟫ := by
        rw [hq]
        simp only [inner_sub_left, inner_sub_right]
        ring
      have b1 : -((z - w) * ((z - w) / (K * w))) ≤ ⟪g z - g w, T z - T w⟫ := by
        have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (g z - g w) (T z - T w))
        have h4 := mul_le_mul hg hT (norm_nonneg _) hz1.le
        linarith
      have b2 : -(ρ * ((z - w) / (K * w))) ≤ ⟪g w - x, T z - T w⟫ := by
        have h3 := neg_le_of_abs_le (abs_real_inner_le_norm (g w - x) (T z - T w))
        have h4 := mul_le_mul_of_nonneg_left hT hρ0
        linarith
      rw [e1]
      have e2 : (z - w) ^ 2 / (K * w) = (z - w) * ((z - w) / (K * w)) := by ring
      have e3 : ρ * (z - w) / (K * w) = ρ * ((z - w) / (K * w)) := by ring
      rw [e2, e3]
      linarith
    have hmd : HasDerivWithinAt m (⟪T w, e⟫ * cos y + ρ * (-sin y * -(1 / (K * w)))
        + ((1 - ρ / (K * w)) * sin y + q * (cos y * -(1 / (K * w))))) (Ioo w t) w := by
      have hgd : HasDerivWithinAt g (T w) (Ioo w t) w := (hder w hwI).mono hsub
      have hyw := (hasDerivAt_ang (m := t) hK hw0).hasDerivWithinAt (s := Ioo w t)
      have d1 := (hgd.sub_const x).inner ℝ (hasDerivWithinAt_const w (Ioo w t) e)
      have d2 := (hgd.sub_const (g w)).inner ℝ (hasDerivWithinAt_const w (Ioo w t) (T w))
      have d3 := (((hasDerivWithinAt_id w (Ioo w t)).sub_const w).fun_pow 2).div_const (K * w)
      have d4 := (((hasDerivWithinAt_id w (Ioo w t)).sub_const w).const_mul ρ).div_const (K * w)
      have d5 := (((d2.const_add q).fun_sub d3).fun_sub d4).fun_mul hyw.sin
      refine ((d1.fun_mul hyw.cos).fun_add d5).congr_deriv ?_
      simp only [inner_zero_right, zero_add, sub_self, inner_zero_left, id, he2, real_inner_self_eq_norm_sq, hunit w hwI]
      ring
    have hpd := ((hasDerivAt_sinInt (m := t) hK hw0).hasDerivWithinAt (s := Ioo w t)).fun_sub hmd
    have hneg : sin y - (⟪T w, e⟫ * cos y + ρ * (-sin y * -(1 / (K * w)))
        + ((1 - ρ / (K * w)) * sin y + q * (cos y * -(1 / (K * w))))) ≤ 0 := by
      have h3 := mul_le_mul_of_nonneg_right he3 hcos
      have e1 : sin y - (⟪T w, e⟫ * cos y + ρ * (-sin y * -(1 / (K * w)))
        + ((1 - ρ / (K * w)) * sin y + q * (cos y * -(1 / (K * w))))) = q / (K * w) * cos y - ⟪T w, e⟫ * cos y := by ring
      rw [e1]
      linarith
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp : w ∉ Ioo w t)).1 hpd
    rw [nhdsWithin_Ioo_eq_nhdsGT hw.2] at hslope
    have hev := hslope.eventually (gt_mem_nhds (lt_of_le_of_lt hneg hr))
    refine Eventually.frequently ?_
    filter_upwards [hev, Ioo_mem_nhdsGT hw.2] with z hz1 hz2
    refine lt_of_le_of_lt ?_ hz1
    rw [slope_def_field, slope_def_field]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hz2.1).le
    have h3 := hle z hz2
    simp only [hf, hmw]
    linarith
  simp only [hf, ang_self, cos_zero, sin_zero, mul_one, mul_zero, add_zero] at main
  linarith

/-- A bound used to compare the ends of the escape. -/
lemma exp_mul_le {K y : ℝ} (hK : 0 < K) (h0 : 0 ≤ y) (h1 : y ≤ π / 2) :
    exp (-(K * y)) * (sin y - K * cos y) ≤ 1 - K + K ^ 2 := by
  have hmono : MonotoneOn (fun y => exp (-(K * y)) * (sin y - K * cos y)) (Icc 0 (π / 2)) := by
    have hd : ∀ y, HasDerivAt (fun y => exp (-(K * y)) * (sin y - K * cos y)) (exp (-(K * y)) * ((1 + K ^ 2) * cos y)) y := by
      intro y
      have h2 := (((hasDerivAt_id' y).const_mul K).fun_neg.exp).fun_mul ((hasDerivAt_sin y).fun_sub ((hasDerivAt_cos y).const_mul K))
      exact h2.congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have := cos_nonneg_of_mem_Icc (x := y) ⟨by linarith [hy.1, pi_pos], hy.2.le⟩
    positivity
  have h2 := hmono ⟨h0, h1⟩ (right_mem_Icc.2 (h0.trans h1)) h1
  simp only [sin_pi_div_two, cos_pi_div_two, mul_zero, sub_zero, mul_one] at h2
  refine h2.trans ?_
  have hc : 1.5 * K ≤ K * (π / 2) := by nlinarith [pi_gt_three]
  have h3 : 1 + 1.5 * K + (1.5 * K) ^ 2 / 2 ≤ exp (K * (π / 2)) :=
    (quadratic_le_exp_of_nonneg (by positivity)).trans (exp_le_exp.2 hc)
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith [sq_nonneg (K - 1)])]
  refine le_trans ?_ h3
  have hp : 0 < 1 - K + K ^ 2 := by nlinarith [sq_nonneg (K - 1)]
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_pos hK hK, mul_pos (mul_pos hK hK) hK, mul_pos (mul_pos hK hK) (mul_pos hK hK)]

/-- **Moving away.** If the curve moves away from `x` on `[u, t]`, and it starts outside the disc or the interval has room for a quarter-turn, then at the
end it is at distance at least `K (1 - K) t`. -/
lemma dist_ge_of_leaving {g T : ℝ → V} {x : V} {K u t : ℝ} (hK : 0 < K) (hu : 0 < u) (hut : u ≤ t)
    (hder : ∀ w ∈ Icc u t, HasDerivWithinAt g (T w) (Icc u t) w) (hunit : ∀ w ∈ Icc u t, ‖T w‖ = 1)
    (hcurv : ∀ w ∈ Icc u t, ∀ z ∈ Icc u t, w ≤ z → ‖T w - T z‖ ≤ 2 / (2 * K * w) * (z - w))
    (hout : ∀ w ∈ Icc u t, 0 ≤ ⟪g w - x, T w⟫) (h : K * u ≤ ‖g u - x‖ ∨ exp (π * K / 2) * u ≤ t) :
    K * (1 - K) * t ≤ ‖g t - x‖ := by
  have hπ := pi_pos
  have ht : 0 < t := hu.trans_le hut
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hcon' : ‖g t - x‖ < K * t := by nlinarith [mul_pos (mul_pos hK hK) ht]
  set v := t * exp (-(π * K / 2)) with hv
  have hv0 : 0 < v := by positivity
  have hvt : v ≤ t := by
    have : exp (-(π * K / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith [mul_pos hπ hK])
    nlinarith
  have hangv : ang K t v = π / 2 := by
    rw [ang, hv, log_mul ht.ne' (exp_pos _).ne', log_exp]; field_simp; ring
  have hgc : ContinuousOn g (Icc u t) := fun w hw => (hder w hw).continuousWithinAt
  obtain ⟨c, hc1, hc2, hin, hF, hang⟩ : ∃ c, u ≤ c ∧ c ≤ t ∧ (∀ w ∈ Icc c t, ‖g w - x‖ ≤ K * w) ∧
      K * c * cos (ang K t c) ≤ ‖g c - x‖ * cos (ang K t c) ∧ ang K t c ≤ π / 2 := by
    have hmax : max u v ≤ t := max_le hut hvt
    have hI : Icc (max u v) t ⊆ Icc u t := Icc_subset_Icc (le_max_left _ _) le_rfl
    have hfc : ContinuousOn (fun w => K * w - ‖g w - x‖) (Icc (max u v) t) :=
      (continuousOn_const.mul continuousOn_id).sub (((hgc.mono hI).sub continuousOn_const).norm)
    have hangle : ∀ w, v ≤ w → ang K t w ≤ π / 2 := fun w hw => by
      rw [← hangv]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (log_le_log hv0 hw) _) hK.le
    rcases last_zero hfc (by simpa using hcon') with ⟨c, hc, h0, hpos⟩ | hpos
    · refine ⟨c, (le_max_left _ _).trans hc.1, hc.2, fun w hw => by linarith [hpos w hw], ?_, hangle c ((le_max_right _ _).trans hc.1)⟩
      have : K * c = ‖g c - x‖ := by linarith
      rw [this]
    · have huv : u ≤ v := by
        by_contra hlt
        have hlt := lt_of_not_ge hlt
        have h1 : 0 < K * u - ‖g u - x‖ := hpos u ⟨by rw [max_eq_left hlt.le], hut⟩
        rcases h with h | h
        · linarith
        · have h2 : exp (π * K / 2) * v = t := by
            rw [hv, mul_comm, mul_assoc, ← exp_add]; simp
          have h3 := mul_lt_mul_of_pos_left hlt (exp_pos (π * K / 2))
          linarith
      rw [max_eq_right huv] at hpos
      refine ⟨v, huv, hvt, fun w hw => by linarith [hpos w hw], ?_, hangv.le⟩
      rw [hangv, cos_pi_div_two, mul_zero, mul_zero]
  have hc0 : 0 < c := hu.trans_le hc1
  have hI : Icc c t ⊆ Icc u t := Icc_subset_Icc hc1 le_rfl
  have hesc := escape hK hc0 hc2 (fun w hw => (hder w (hI hw)).mono hI) (fun w hw => hunit w (hI hw))
    (fun w hw z hz => hcurv w (hI hw) z (hI hz)) (fun w hw => hout w (hI hw)) hin hang
  set y := ang K t c with hy
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.2 (log_le_log hc0 hc2)) hK.le
  have hs : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
  have hq := mul_nonneg (hout c (hI (left_mem_Icc.2 hc2))) hs
  have hct : c = t * exp (-(K * y)) := by
    have e1 : K * y = log t - log c := by rw [hy, ang]; field_simp
    rw [e1, neg_sub, exp_sub, exp_log hc0, exp_log ht]; field_simp
  have hE := mul_le_mul_of_nonneg_left (exp_mul_le hK hy0 hang) ht.le
  have hE' : c * (sin y - K * cos y) ≤ t * (1 - K + K ^ 2) := by
    calc c * (sin y - K * cos y) = t * (exp (-(K * y)) * (sin y - K * cos y)) := by
          conv_lhs => rw [hct]
          ring
      _ ≤ _ := hE
  have hpos : 0 < 1 + K ^ 2 := by positivity
  have e1 : sinInt K t t - sinInt K t c = (K * t - K * c * (K * sin y + cos y)) / (1 + K ^ 2) := by
    rw [sinInt, sinInt, ang_self, ← hy]; simp; ring
  have h5 : K * c * cos y + (K * t - K * c * (K * sin y + cos y)) / (1 + K ^ 2) ≤ ‖g t - x‖ := by
    rw [e1] at hesc; linarith
  have h6 : K * (1 - K) * t ≤ K * c * cos y + (K * t - K * c * (K * sin y + cos y)) / (1 + K ^ 2) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hE' (mul_pos hK hK).le
    nlinarith
  linarith

/-- **Approaching.** If the curve approaches `x` on an interval `[s, u]` with room for a quarter-turn, then it starts outside the disc. -/
lemma dist_ge_of_approaching {g T : ℝ → V} {x : V} {K s u : ℝ} (hK : 0 < K) (hK1 : K ≤ 1) (hs : 0 < s)
    (hsu : exp (π * K / 2) * s ≤ u)
    (hder : ∀ w ∈ Icc s u, HasDerivWithinAt g (T w) (Icc s u) w) (hunit : ∀ w ∈ Icc s u, ‖T w‖ = 1)
    (hcurv : ∀ w ∈ Icc s u, ∀ z ∈ Icc s u, w ≤ z → ‖T w - T z‖ ≤ 2 / (2 * K * w) * (z - w))
    (hq : ∀ w ∈ Icc s u, ⟪g w - x, T w⟫ ≤ 0) : K * s ≤ ‖g s - x‖ := by
  have hπ := pi_pos
  have hE1 : 1 ≤ exp (π * K / 2) := one_le_exp (by positivity)
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hsu
  set v := u * exp (-(π * K / 2)) with hv
  have hv0 : 0 < v := by positivity
  have hEv : exp (π * K / 2) * v = u := by rw [hv, mul_comm, mul_assoc, ← exp_add]; simp
  have hsv : s ≤ v := by
    rw [← hEv] at hsu
    exact le_of_mul_le_mul_left hsu (exp_pos _)
  have hvu : v ≤ u := by nlinarith
  have hangv : ang K u v = π / 2 := by
    rw [ang, hv, log_mul hu.ne' (exp_pos _).ne', log_exp]; field_simp; ring
  have hI : Icc v u ⊆ Icc s u := Icc_subset_Icc hsv le_rfl
  have hI' : Icc s v ⊆ Icc s u := Icc_subset_Icc le_rfl hvu
  have h1 := norm_le_of_approach hsv (fun w hw => (hder w (hI' hw)).mono hI') (fun w hw => hq w (hI' hw))
  have huI : u ∈ Icc v u := right_mem_Icc.2 hvu
  have h2 := chord_ge hK hv0 huI (fun w hw => (hder w (hI hw)).mono hI) (fun w hw => hunit w (hI hw))
    (fun w hw z hz => hcurv w (hI hw) z (hI hz)) (by rw [hangv]; linarith) (by rw [ang_self]; linarith)
  have h3 : ⟪g u - g v, T u⟫ ≤ ‖g v - x‖ := by
    have e1 : ⟪g u - g v, T u⟫ = ⟪g u - x, T u⟫ + ⟪x - g v, T u⟫ := by rw [← inner_add_left]; congr 1; abel
    have h4 := real_inner_le_norm (x - g v) (T u)
    rw [hunit u (hI huI), mul_one, norm_sub_rev] at h4
    linarith [hq u (hI huI)]
  have e2 : cosInt K u u - cosInt K u v = K * (K * u + v) / (1 + K ^ 2) := by
    rw [cosInt, cosInt, ang_self, hangv]; simp; ring
  have h5 : K * v ≤ K * (K * u + v) / (1 + K ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : K * v ≤ u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hK hK).le]
  have h6 : K * s ≤ K * v := mul_le_mul_of_nonneg_left hsv hK.le
  linarith

/-! ### From discs to balls -/

namespace SolidConeTube

variable {k a b : ℝ} {g T : ℝ → V}

/-- A solid cone tube is also one of every smaller taper. -/
lemma mono (h : SolidConeTube k a b g T) {k' : ℝ} (hk' : 0 < k') (hle : k' ≤ k) : SolidConeTube k' a b g T := by
  have ha := h.a_pos
  have hr : ∀ s, 0 ≤ s → k' * s / 2 ≤ k * s / 2 := fun s hs => by nlinarith
  have hd : ∀ s ∈ Icc a b, disc k' g T s ⊆ disc k g T s := fun s hs x hx =>
    ⟨hx.1.trans (hr s (ha.le.trans hs.1)), hx.2⟩
  have h1 : thinCap k' a g T ⊆ thinCap k a g T := fun x hx => ⟨hx.1.trans (hr a ha.le), hx.2⟩
  have h2 : thickCap k' b g T ⊆ thickCap k b g T := by
    intro x hx
    rcases le_total 0 b with hb | hb
    · exact ⟨hx.1.trans (hr b hb), hx.2⟩
    · have h3 := norm_le_zero_iff.1 (hx.1.trans (by nlinarith))
      have h4 := hx.2
      rw [h3, inner_zero_left] at h4
      exact absurd h4 (lt_irrefl _)
  refine ⟨hk', ha, h.deriv, h.unit, fun s hs t ht hst => (h.curv s hs t ht hst).trans ?_, ?_, ?_, ?_, ?_⟩
  · have hs0 : 0 < s := ha.trans_le hs.1
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hst)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hle hs0.le)
  · exact fun s hs t ht hst => (h.discs s hs t ht hst).mono (hd s hs) (hd t ht)
  · exact fun s hs => (h.thin s hs).mono h1 (hd s hs)
  · exact fun s hs => (h.thick s hs).mono h2 (hd s hs)
  · exact h.caps.mono h1 h2

/-- A point close to `g r` lies in a disc or in a rounded end, and between `r` and that place the curve moves only away from it or only towards it. -/
lemma home {K : ℝ} (h : SolidConeTube (2 * K) a b g T) {x : V} {r : ℝ} (hr : r ∈ Icc a b)
    (hx : ‖g r - x‖ < K * (1 - K) * r) :
    (∃ w ∈ Icc a b, x ∈ disc (2 * K) g T w ∧
      ((w ≤ r ∧ ∀ v ∈ Icc w r, 0 ≤ ⟪g v - x, T v⟫) ∨ (r ≤ w ∧ ∀ v ∈ Icc r w, ⟪g v - x, T v⟫ ≤ 0))) ∨
    (x ∈ thinCap (2 * K) a g T ∧ ∀ v ∈ Icc a r, 0 ≤ ⟪g v - x, T v⟫) ∨
    (x ∈ thickCap (2 * K) b g T ∧ ∀ v ∈ Icc r b, ⟪g v - x, T v⟫ ≤ 0) := by
  have hK : 0 < K := by linarith [h.k_pos]
  have ha := h.a_pos
  have hr0 : 0 < r := ha.trans_le hr.1
  have hx' : ‖g r - x‖ < K * r := by nlinarith [mul_pos (mul_pos hK hK) hr0]
  have hqc : ContinuousOn (fun v => ⟪g v - x, T v⟫) (Icc a b) :=
    ((show ContinuousOn g (Icc a b) from fun w hw => (h.deriv w hw).continuousWithinAt).sub continuousOn_const).inner
      (continuousOn_of_curv h.k_pos ha h.curv)
  have hflip : ∀ v, ⟪x - g v, T v⟫ = -⟪g v - x, T v⟫ := fun v => by rw [← inner_neg_left, neg_sub]
  have hrad : ∀ v, ‖g v - x‖ ≤ K * v → ‖x - g v‖ ≤ 2 * K * v / 2 := fun v hv => by rw [norm_sub_rev]; linarith
  have hleave : ∀ u ∈ Icc a r, (∀ v ∈ Icc u r, 0 ≤ ⟪g v - x, T v⟫) → ‖g u - x‖ ≤ K * u := by
    intro u hu hpos
    by_contra hcon
    have hcon := lt_of_not_ge hcon
    have hI : Icc u r ⊆ Icc a b := Icc_subset_Icc hu.1 hr.2
    have := dist_ge_of_leaving hK (ha.trans_le hu.1) hu.2 (fun w hw => (h.deriv w (hI hw)).mono hI)
      (fun w hw => h.unit w (hI hw)) (fun w hw z hz => h.curv w (hI hw) z (hI hz)) hpos (Or.inl hcon.le)
    linarith
  rcases lt_trichotomy (⟪g r - x, T r⟫) 0 with h0 | h0 | h0
  · have hI : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1 le_rfl
    have hnear : ∀ w ∈ Icc r b, (∀ v ∈ Icc r w, ⟪g v - x, T v⟫ ≤ 0) → ‖g w - x‖ ≤ K * w := by
      intro w hw hneg
      have hI' : Icc r w ⊆ Icc a b := Icc_subset_Icc hr.1 hw.2
      have h1 := norm_le_of_approach hw.1 (fun v hv => (h.deriv v (hI' hv)).mono hI') hneg
      have h2 : K * r ≤ K * w := mul_le_mul_of_nonneg_left hw.1 hK.le
      linarith
    rcases first_zero (hqc.mono hI) h0 with ⟨w, hw, hw0, hneg⟩ | hneg
    · exact Or.inl ⟨w, hI hw, ⟨hrad w (hnear w hw hneg), by rw [hflip, hw0, neg_zero]⟩, Or.inr ⟨hw.1, hneg⟩⟩
    · have hb : b ∈ Icc r b := right_mem_Icc.2 hr.2
      refine Or.inr (Or.inr ⟨⟨hrad b (hnear b hb fun v hv => (hneg v hv).le), ?_⟩, fun v hv => (hneg v hv).le⟩)
      rw [hflip]; linarith [hneg b hb]
  · refine Or.inl ⟨r, hr, ⟨hrad r hx'.le, by rw [hflip, h0, neg_zero]⟩, Or.inl ⟨le_rfl, fun v hv => ?_⟩⟩
    have : v = r := le_antisymm hv.2 hv.1
    rw [this, h0]
  · have hI : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
    rcases last_zero (hqc.mono hI) h0 with ⟨w, hw, hw0, hpos⟩ | hpos
    · exact Or.inl ⟨w, hI hw, ⟨hrad w (hleave w hw hpos), by rw [hflip, hw0, neg_zero]⟩, Or.inl ⟨hw.2, hpos⟩⟩
    · have haI : a ∈ Icc a r := left_mem_Icc.2 hr.1
      refine Or.inr (Or.inl ⟨⟨hrad a (hleave a haI fun v hv => (hpos v hv).le), ?_⟩, fun v hv => (hpos v hv).le⟩)
      rw [hflip]; linarith [hpos a haI]

/-- Balls of diameter `2 K (1 - K) s` that are far apart along the tube do not overlap. -/
lemma far_apart {K : ℝ} (h : SolidConeTube (2 * K) a b g T) (hK1 : K < 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : exp (π * K) * s ≤ t) : K * (1 - K) * (s + t) ≤ ‖g s - g t‖ := by
  have hK : 0 < K := by linarith [h.k_pos]
  have hπ := pi_pos
  have ha := h.a_pos
  have hs0 : 0 < s := ha.trans_le hs.1
  have hE : 1 < exp (π * K / 2) := one_lt_exp_iff.2 (by positivity)
  have hEE : exp (π * K) = exp (π * K / 2) * exp (π * K / 2) := by rw [← exp_add]; congr 1; ring
  have hst' : exp (π * K / 2) * (exp (π * K / 2) * s) ≤ t := by rw [← mul_assoc, ← hEE]; exact hst
  have hst1 : exp (π * K / 2) * s ≤ t := by nlinarith [mul_pos (exp_pos (π * K / 2)) hs0]
  have hlt : s < t := by nlinarith
  have ht0 : 0 < t := hs0.trans hlt
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hKK : 0 < K * (1 - K) := mul_pos hK (by linarith)
  -- the point that divides the chord in the ratio of the widths
  set x := g s + (s / (s + t)) • (g t - g s) with hx
  have hsum : 0 < s + t := by linarith
  have hxs : ‖g s - x‖ < K * (1 - K) * s := by
    have e1 : g s - x = -((s / (s + t)) • (g t - g s)) := by rw [hx]; abel
    rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev, div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith
  have hxt : ‖g t - x‖ < K * (1 - K) * t := by
    have e1 : g t - x = (t / (s + t)) • (g t - g s) := by
      have e2 : t / (s + t) = 1 - s / (s + t) := by field_simp; ring
      rw [hx, e2, sub_smul, one_smul]; abel
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev, div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith
  have leave : ∀ u ∈ Icc s t, exp (π * K / 2) * u ≤ t → (∀ v ∈ Icc u t, 0 ≤ ⟪g v - x, T v⟫) → False := by
    intro u hu hut hpos
    have hI : Icc u t ⊆ Icc a b := Icc_subset_Icc (hs.1.trans hu.1) ht.2
    have := dist_ge_of_leaving hK (hs0.trans_le hu.1) hu.2 (fun w hw => (h.deriv w (hI hw)).mono hI)
      (fun w hw => h.unit w (hI hw)) (fun w hw z hz => h.curv w (hI hw) z (hI hz)) hpos (Or.inr hut)
    linarith
  have approach : ∀ u ∈ Icc s t, exp (π * K / 2) * s ≤ u → (∀ v ∈ Icc s u, ⟪g v - x, T v⟫ ≤ 0) → False := by
    intro u hu hsu hneg
    have hI : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 (hu.2.trans ht.2)
    have := dist_ge_of_approaching hK hK1.le hs0 hsu (fun w hw => (h.deriv w (hI hw)).mono hI)
      (fun w hw => h.unit w (hI hw)) (fun w hw z hz => h.curv w (hI hw) z (hI hz)) hneg
    nlinarith [mul_pos (mul_pos hK hK) hs0]
  have hsI : s ∈ Icc s t := left_mem_Icc.2 hlt.le
  have htI : t ∈ Icc s t := right_mem_Icc.2 hlt.le
  rcases h.home hs hxs with ⟨w, hw, hxw, hcase⟩ | ⟨hc, hpos⟩ | ⟨hc, hneg⟩ <;>
    rcases h.home ht hxt with ⟨w', hw', hxw', hcase'⟩ | ⟨hc', hpos'⟩ | ⟨hc', hneg'⟩
  · have hww : w = w' := by
      by_contra hne
      exact Set.disjoint_left.1 (h.discs w hw w' hw' hne) hxw hxw'
    subst hww
    rcases hcase with ⟨h1, hpos⟩ | ⟨h1, hneg⟩ <;> rcases hcase' with ⟨h2, hpos'⟩ | ⟨h2, hneg'⟩
    · exact leave s hsI hst1 fun v hv => hpos' v ⟨h1.trans hv.1, hv.2⟩
    · linarith
    · rcases le_total (exp (π * K / 2) * s) w with h3 | h3
      · exact approach w ⟨h1, h2⟩ h3 hneg
      · exact leave w ⟨h1, h2⟩ ((mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans hst') hpos'
    · exact approach t htI hst1 fun v hv => hneg v ⟨hv.1, hv.2.trans h2⟩
  · exact Set.disjoint_left.1 (h.thin w hw) hc' hxw
  · exact Set.disjoint_left.1 (h.thick w hw) hc' hxw
  · exact Set.disjoint_left.1 (h.thin w' hw') hc hxw'
  · exact leave s hsI hst1 fun v hv => hpos' v ⟨hs.1.trans hv.1, hv.2⟩
  · exact Set.disjoint_left.1 h.caps hc hc'
  · exact Set.disjoint_left.1 (h.thick w' hw') hc hxw'
  · exact Set.disjoint_left.1 h.caps hc' hc
  · exact approach t htI hst1 fun v hv => hneg v ⟨hv.1, hv.2.trans ht.2⟩

/-- Pairs between which the tube can turn by almost `π`, but not by more. -/
lemma nearly_apart {K : ℝ} (h : SolidConeTube (2 * K) a b g T) (hK4 : K ≤ 1 / 4) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (h1 : exp (π * (K * (1 - K))) * s ≤ t) (h2 : t < exp (π * K) * s) : K * (1 - K) * (s + t) ≤ ‖g s - g t‖ := by
  have hK : 0 < K := by linarith [h.k_pos]
  have hπ := pi_pos
  have ha := h.a_pos
  have hs0 : 0 < s := ha.trans_le hs.1
  have hst : s ≤ t := by
    have : 1 ≤ exp (π * (K * (1 - K))) := one_le_exp (mul_nonneg hπ.le (mul_nonneg hK.le (by linarith)))
    nlinarith
  have ht0 : 0 < t := hs0.trans_le hst
  -- half of the angle through which the tube can turn between `s` and `t`
  set y := (log t - log s) / (2 * K) with hy
  have hy1 : π * (1 - K) / 2 ≤ y := by
    have h3 : π * (K * (1 - K)) + log s ≤ log t := by
      rw [← log_exp (π * (K * (1 - K))), ← log_mul (exp_pos _).ne' hs0.ne']
      exact log_le_log (by positivity) h1
    rw [hy, le_div_iff₀ (by positivity)]
    nlinarith
  have hy2 : y ≤ π / 2 := by
    have h3 : log t ≤ π * K + log s := by
      rw [← log_exp (π * K), ← log_mul (exp_pos _).ne' hs0.ne']
      exact log_le_log ht0 h2.le
    rw [hy, div_le_iff₀ (by positivity)]
    nlinarith
  set m := √(s * t) with hm
  have hm0 : 0 < m := sqrt_pos.2 (by positivity)
  have hmm : m * m = s * t := mul_self_sqrt (by positivity)
  have hlogm : log m = (log s + log t) / 2 := by
    have := congrArg log hmm
    rw [log_mul hm0.ne' hm0.ne', log_mul hs0.ne' ht0.ne'] at this
    linarith
  have hmI : m ∈ Icc s t := ⟨by nlinarith, by nlinarith⟩
  have es : ang K m s = y := by rw [ang, hlogm, hy]; field_simp; ring
  have et : ang K m t = -y := by rw [ang, hlogm, hy]; field_simp; ring
  have hI : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have h3 := chord_ge hK hs0 hmI (fun w hw => (h.deriv w (hI hw)).mono hI) (fun w hw => h.unit w (hI hw))
    (fun w hw z hz => h.curv w (hI hw) z (hI hz)) (by rw [es]; linarith) (by rw [et]; linarith)
  have h4 : ⟪g t - g s, T m⟫ ≤ ‖g s - g t‖ := by
    have := real_inner_le_norm (g t - g s) (T m)
    rwa [h.unit m (hI hmI), mul_one, norm_sub_rev] at this
  have e1 : cosInt K m t - cosInt K m s = K * (sin y * (s + t) + K * cos y * (t - s)) / (1 + K ^ 2) := by
    rw [cosInt, cosInt, es, et, cos_neg, sin_neg]; ring
  have hsin : 1 - (π * K / 2) ^ 2 / 2 ≤ sin y := by
    have h5 : sin (π * (1 - K) / 2) ≤ sin y := by
      refine sin_le_sin_of_le_of_le_pi_div_two ?_ hy2 hy1
      have : 0 ≤ π * (1 - K) := mul_nonneg hπ.le (by linarith)
      linarith
    have e2 : sin (π * (1 - K) / 2) = cos (π * K / 2) := by
      rw [← sin_pi_div_two_sub]; congr 1; ring
    rw [e2] at h5
    exact (one_sub_sq_div_two_le_cos).trans h5
  have hcos : 0 ≤ cos y := by
    refine cos_nonneg_of_mem_Icc ⟨?_, hy2⟩
    have : 0 ≤ π * (1 - K) := mul_nonneg hπ.le (by linarith)
    linarith
  have h6 : (1 - K) * (1 + K ^ 2) ≤ sin y := by
    refine le_trans ?_ hsin
    have h7 : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_gt_three]
    have h8 : (π * K / 2) ^ 2 / 2 ≤ 1.25 * K ^ 2 := by nlinarith [mul_pos hK hK]
    nlinarith [mul_pos hK hK, mul_pos (mul_pos hK hK) hK]
  have h9 : K * (1 - K) * (s + t) ≤ K * (sin y * (s + t) + K * cos y * (t - s)) / (1 + K ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h10 := mul_le_mul_of_nonneg_right h6 (by linarith : (0 : ℝ) ≤ s + t)
    have h11 : 0 ≤ K * cos y * (t - s) := mul_nonneg (mul_nonneg hK.le hcos) (by linarith)
    have h12 := mul_le_mul_of_nonneg_left (add_le_add h10 h11) hK.le
    nlinarith
  linarith

/-- **From discs to balls.** A solid cone tube of taper `k ≤ 1/2` is a cone tube of taper `k (1 - k / 2)`. -/
theorem coneTube (h : SolidConeTube k a b g T) (hk : k ≤ 1 / 2) : ConeTube (k * (1 - k / 2)) a b g T := by
  obtain ⟨K, rfl⟩ : ∃ K, k = 2 * K := ⟨k / 2, by ring⟩
  have hK : 0 < K := by linarith [h.k_pos]
  have e0 : 2 * K * (1 - 2 * K / 2) = 2 * (K * (1 - K)) := by ring
  have hKK : 0 < K * (1 - K) := mul_pos hK (by linarith)
  rw [e0]
  refine ⟨by positivity, h.a_pos, h.deriv, h.unit, fun s hs t ht hst => (h.curv s hs t ht hst).trans ?_, fun s hs t ht hst => ?_⟩
  · have hs0 : 0 < s := h.a_pos.trans_le hs.1
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hst)
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right ?_ hs0.le)
    nlinarith
  · have e1 : π * (2 * (K * (1 - K))) / 2 = π * (K * (1 - K)) := by ring
    rw [e1] at hst
    have e2 : 2 * (K * (1 - K)) * (s + t) / 2 = K * (1 - K) * (s + t) := by ring
    rw [e2]
    rcases le_or_gt (exp (π * K) * s) t with h1 | h1
    · exact h.far_apart (by linarith) hs ht h1
    · exact h.nearly_apart (by linarith) hs ht hst h1

/-- **Main theorem for solid cones.** A solid cone tube with a four-point line has `k < 0.19879`, that is, opening angle `2 * arctan (k / 2)` below
11.36°. -/
theorem k_lt (h : SolidConeTube k a b g T) (hline : FourPointLine a b g) : k < 0.19879 := by
  by_contra hcon
  have hcon := le_of_not_gt hcon
  have h1 := ((h.mono (by norm_num) hcon).coneTube (by norm_num)).k_lt hline
  norm_num at h1

end SolidConeTube

/-- The definition is not empty: a straight solid cone of any taper is a solid cone tube. -/
theorem straight_solidConeTube {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) {e : V} (he : ‖e‖ = 1) :
    SolidConeTube k a b (fun s => s • e) (fun _ => e) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hin : ∀ (x : V) (s : ℝ), ⟪x - s • e, e⟫ = ⟪x, e⟫ - s := fun x s => by
    rw [inner_sub_left, inner_smul_left, hee]; simp
  refine ⟨hk, ha, fun s _ => ?_, fun _ _ => he, fun s hs t _ hst => ?_, fun s _ t _ hst => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · simpa using ((hasDerivAt_id s).smul_const e).hasDerivWithinAt
  · have : 0 < s := ha.trans_le hs.1
    rw [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 hst)
  · refine Set.disjoint_left.2 fun x h1 h2 => hst ?_
    have h3 := h1.2; have h4 := h2.2
    rw [hin] at h3 h4
    linarith
  · refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h3 := h1.2; have h4 := h2.2
    rw [hin] at h3 h4
    linarith [hs.1]
  · refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h3 := h1.2; have h4 := h2.2
    rw [hin] at h3 h4
    linarith [hs.2]
  · refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h3 := h1.2; have h4 := h2.2
    rw [hin] at h3 h4
    linarith

end KnottedCone
