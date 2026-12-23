/-
Knotted cones: the geometric half of the four-point bound.

A tube of width `k * s` at arc length `s` ("cone tube") that neither bends more tightly than half its own width nor
overlaps itself cannot meet a straight line in four points in the order 3, 1, 4, 2 (numbered along the tube) unless
`k < 0.17903`. The same argument for a rope of constant width 1 gives length at least `3 * π + 1`.

This file does not say that a knotted tube has such a line. `Persistence.lean`, `Trefoil.lean` and `FigureEight.lean` prove that for the
trefoil and the figure-eight. For every knot whose second Conway coefficient is not zero it follows from a theorem of Budney,
Conant, Scannell and Sinha (Adv. Math. 191 (2005)), which is not formalised here.
-/
import Mathlib

open InnerProductGeometry Real Set Filter Topology
open scoped RealInnerProductSpace

namespace KnottedCone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Directions cannot turn faster than speed over distance -/

/-- Moving from `x` to `y` turns the direction by an angle whose sine is at most `‖x - y‖ / ‖x‖`. -/
lemma sin_angle_mul_norm_le (x y : V) : sin (angle x y) * ‖x‖ ≤ ‖x - y‖ := by
  have h1 := cos_angle_mul_norm_mul_norm x y
  have h2 := norm_sub_sq_real x y
  have h3 := sin_sq_add_cos_sq (angle x y)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg (cos (angle x y) * ‖x‖ - ‖y‖), sq_nonneg ‖x‖]

/-- If the direction of `p` moves at speed at most `B'`, the total change of direction is at most `B`. -/
lemma angle_le_of_speed {p : ℝ → V} {a b : ℝ} (hab : a ≤ b) (hp0 : ∀ w ∈ Icc a b, p w ≠ 0)
    (hcont : ContinuousOn p (Icc a b)) {B B' : ℝ → ℝ} (hB0 : 0 ≤ B a) (hB : ContinuousOn B (Icc a b))
    (hB' : ∀ x ∈ Ico a b, HasDerivWithinAt B (B' x) (Ici x) x) (hnn : ∀ x ∈ Ico a b, 0 ≤ B' x)
    (hspeed : ∀ x ∈ Ico a b, ∀ r, B' x < r → ∀ z ∈ Ioo x b, ‖p x - p z‖ ≤ r * ‖p x‖ * (z - x)) :
    angle (p a) (p b) ≤ B b := by
  have hpa : p a ≠ 0 := hp0 a (left_mem_Icc.2 hab)
  have key := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun w => angle (p a) (p w)) (a := a) (b := b) (B := B) (B' := B') ?_ ?_ hB hB' ?_
  · exact key (right_mem_Icc.2 hab)
  · intro w hw
    have h1 : ContinuousAt (fun y : V × V => angle y.1 y.2) (p a, p w) := continuousAt_angle hpa (hp0 w hw)
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => (p a, p w)) h1
      (continuousWithinAt_const.prodMk (hcont w hw))
  · simpa [angle_self hpa] using hB0
  · intro x hx r hr
    have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
    have hpx := hp0 x hxI
    obtain ⟨r', hr'1, hr'2⟩ := exists_between hr
    have hr'0 : 0 < r' := lt_of_le_of_lt (hnn x hx) hr'1
    have hr0 : 0 < r := hr'0.trans hr'2
    have hmem : Ioo x b ∈ 𝓝[>] x := Ioo_mem_nhdsGT hx.2
    have hle : 𝓝[>] x ≤ 𝓝[Icc a b] x :=
      nhdsWithin_le_iff.2 (mem_of_superset hmem fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le⟩)
    have hθ : Tendsto (fun z => angle (p x) (p z)) (𝓝[>] x) (𝓝 0) := by
      have h1 : ContinuousAt (fun y : V × V => angle y.1 y.2) (p x, p x) := continuousAt_angle hpx hpx
      have h2 : ContinuousWithinAt (fun z => angle (p x) (p z)) (Icc a b) x :=
        ContinuousAt.comp_continuousWithinAt (f := fun w => (p x, p w)) h1
          (continuousWithinAt_const.prodMk (hcont x hxI))
      have h3 := h2.tendsto
      simp only [angle_self hpx] at h3
      exact h3.mono_left hle
    have hfac : Tendsto (fun z => 1 - (angle (p x) (p z)) ^ 2 / 6) (𝓝[>] x) (𝓝 1) := by
      have := (hθ.pow 2).div_const 6 |>.const_sub 1
      simpa using this
    have hlt : r' / r < 1 := (div_lt_one hr0).2 hr'2
    refine Eventually.frequently ?_
    filter_upwards [hfac.eventually (lt_mem_nhds hlt), hmem] with z hz1 hz2
    have hzx : 0 < z - x := sub_pos.2 hz2.1
    set θ := angle (p x) (p z) with hθdef
    have hθ0 : 0 ≤ θ := angle_nonneg _ _
    have hsin : sin θ ≤ r' * (z - x) := by
      have h1 := sin_angle_mul_norm_le (p x) (p z)
      have h2 := hspeed x hx r' hr'1 z hz2
      have h3 : 0 < ‖p x‖ := norm_pos_iff.2 hpx
      have h4 : sin θ * ‖p x‖ ≤ (r' * (z - x)) * ‖p x‖ := by nlinarith
      exact le_of_mul_le_mul_right h4 h3
    have hθlt : θ < r * (z - x) := by
      rcases hθ0.eq_or_lt with h0 | hpos
      · rw [← h0]; positivity
      · have h1 := sin_gt_sub_cube hpos
        have h2 : θ * (r' / r) < r' * (z - x) := by
          have : θ * (r' / r) < θ * (1 - θ ^ 2 / 6) := mul_lt_mul_of_pos_left hz1 hpos
          nlinarith
        have h3 : θ * r' < r' * (z - x) * r := by
          have := mul_lt_mul_of_pos_right h2 hr0
          have e : θ * (r' / r) * r = θ * r' := by field_simp
          rwa [e] at this
        nlinarith
    have htri : angle (p a) (p z) ≤ angle (p a) (p x) + θ := angle_le_angle_add_angle _ _ _
    rw [slope_def_field, div_lt_iff₀ hzx]
    linarith

/-! ### Sweeps -/

/-- Seen from `c`, a unit-speed curve that keeps distance `κ (w + e) / 2` sweeps at most `(2/κ) log((b+e)/(a+e))`. -/
lemma sweep_le {g : ℝ → V} {a b e κ : ℝ} {c : V} (hab : a ≤ b) (hκ : 0 < κ) (hae : 0 < a + e)
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖g s - g t‖ ≤ t - s)
    (hcont : ContinuousOn g (Icc a b)) (hfar : ∀ w ∈ Icc a b, κ * (w + e) / 2 ≤ ‖g w - c‖) :
    angle (g a - c) (g b - c) ≤ 2 / κ * log ((b + e) / (a + e)) := by
  have hpos : ∀ w, a ≤ w → 0 < w + e := fun w hw => by linarith
  refine angle_le_of_speed (p := fun w => g w - c) (B := fun w => 2 / κ * log ((w + e) / (a + e)))
    (B' := fun w => 2 / κ * (1 / (w + e))) hab ?_ (hcont.sub continuousOn_const) ?_ ?_ ?_ ?_ ?_
  · intro w hw h0
    have h1 := hfar w hw
    have h2 := mul_pos hκ (hpos w hw.1)
    rw [h0, norm_zero] at h1
    linarith
  · simp [div_self hae.ne']
  · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
    · exact (continuousOn_id.add continuousOn_const).div_const _
    · intro w hw
      exact (div_pos (hpos w hw.1) hae).ne'
  · intro x hx
    have hx0 := hpos x hx.1
    have h1 : HasDerivAt (fun w => (w + e) / (a + e)) (1 / (a + e)) x :=
      ((hasDerivAt_id x).add_const e).div_const _
    have h2 := (h1.log (div_pos hx0 hae).ne').const_mul (2 / κ)
    have e1 : 1 / (a + e) / ((x + e) / (a + e)) = 1 / (x + e) := by
      field_simp
    rw [e1] at h2
    exact h2.hasDerivWithinAt
  · intro x hx
    have := hpos x hx.1
    positivity
  · intro x hx r hr z hz
    have hx0 := hpos x hx.1
    have h1 := hfar x ⟨hx.1, hx.2.le⟩
    have h2 := hlip x ⟨hx.1, hx.2.le⟩ z ⟨hx.1.trans hz.1.le, hz.2.le⟩ hz.1.le
    have hκx : 0 < κ * (x + e) := mul_pos hκ hx0
    have h3 : 1 ≤ r * ‖g x - c‖ := by
      have hr1 : 2 / (κ * (x + e)) < r := by
        have : 2 / κ * (1 / (x + e)) = 2 / (κ * (x + e)) := by field_simp
        linarith
      have h4 : 2 < r * (κ * (x + e)) := (div_lt_iff₀ hκx).1 hr1
      have hr0 : 0 < r := lt_trans (by positivity) hr1
      nlinarith
    have h5 : 0 < z - x := sub_pos.2 hz.1
    have h6 : (g x - c) - (g z - c) = g x - g z := by abel
    simp only [h6]
    nlinarith

/-- A half-turn costs a factor `exp (π κ / 2)`. -/
lemma half_turn {g : ℝ → V} {a b e κ : ℝ} {c : V} (hab : a ≤ b) (hκ : 0 < κ) (hae : 0 < a + e)
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖g s - g t‖ ≤ t - s)
    (hcont : ContinuousOn g (Icc a b)) (hfar : ∀ w ∈ Icc a b, κ * (w + e) / 2 ≤ ‖g w - c‖)
    (hπ : angle (g a - c) (g b - c) = π) : exp (π * κ / 2) * (a + e) ≤ b + e := by
  have h1 := sweep_le hab hκ hae hlip hcont hfar
  rw [hπ] at h1
  have hbe : 0 < b + e := by linarith
  have h2 : π * κ / 2 ≤ log ((b + e) / (a + e)) := by
    have : π * κ ≤ 2 / κ * log ((b + e) / (a + e)) * κ := mul_le_mul_of_nonneg_right h1 hκ.le
    have e1 : 2 / κ * log ((b + e) / (a + e)) * κ = 2 * log ((b + e) / (a + e)) := by field_simp
    linarith
  have h3 := (le_log_iff_exp_le (div_pos hbe hae)).1 h2
  exact (le_div_iff₀ hae).1 h3

/-! ### A curve that turns by less than `π` never comes back -/

/-- If all tangents on `[a, b]` lie within a right angle of one of them, no two later points are seen from `g a`
in opposite directions. -/
lemma no_return {g T : ℝ → V} {a b : ℝ} {m : V}
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt g (T s) (Icc a b) s)
    (hacute : ∀ s ∈ Icc a b, 0 < ⟪T s, m⟫) {u v : ℝ} (hu : u ∈ Ioc a b) (hv : v ∈ Ioc a b) :
    angle (g u - g a) (g v - g a) ≠ π := by
  have hmono : StrictMonoOn (fun s => ⟪g s, m⟫) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
    · exact ContinuousOn.inner (fun s hs => (hderiv s hs).continuousWithinAt) continuousOn_const
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : HasDerivAt g (T s) s := (hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have h2 := h1.inner ℝ (hasDerivAt_const s m)
      rw [h2.deriv]
      simpa using hacute s ⟨hs.1.le, hs.2.le⟩
  have hab : a ≤ b := hu.1.le.trans hu.2
  have h1 : 0 < ⟪g u - g a, m⟫ := by
    rw [inner_sub_left]; exact sub_pos.2 (hmono (left_mem_Icc.2 hab) ⟨hu.1.le, hu.2⟩ hu.1)
  have h2 : 0 < ⟪g v - g a, m⟫ := by
    rw [inner_sub_left]; exact sub_pos.2 (hmono (left_mem_Icc.2 hab) ⟨hv.1.le, hv.2⟩ hv.1)
  intro h
  obtain ⟨-, r, hr, he⟩ := angle_eq_pi_iff.1 h
  rw [he, inner_smul_left] at h2
  simp only [conj_trivial] at h2
  nlinarith

lemma inner_pos_of_angle_lt {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : angle x y < π / 2) : 0 < ⟪x, y⟫ := by
  have h1 := cos_angle_mul_norm_mul_norm x y
  rw [hx, hy] at h1
  have h2 : 0 < cos (angle x y) := cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg x y, pi_pos], h⟩
  linarith

/-- Four points on a line in the order `x₃, x₁, x₄, x₂`: the two remaining pairs of opposite directions. -/
lemma opposite_of_chain {x₁ x₂ x₃ x₄ : V} (hA : Sbtw ℝ x₃ x₁ x₄) (hB : Sbtw ℝ x₁ x₄ x₂) :
    angle (x₂ - x₄) (x₃ - x₄) = π ∧ angle (x₂ - x₁) (x₃ - x₁) = π := by
  have h1 : angle (x₃ - x₁) (x₄ - x₁) = π := hA.angle₁₂₃_eq_pi
  have h2 : angle (x₁ - x₄) (x₂ - x₄) = π := hB.angle₁₂₃_eq_pi
  obtain ⟨hd, r, hr, e3⟩ := angle_eq_pi_iff.1 ((angle_comm _ _).trans h1)
  obtain ⟨-, q, hq, e2⟩ := angle_eq_pi_iff.1 h2
  have e2' : x₂ - x₄ = (-q) • (x₄ - x₁) := by rw [e2, ← neg_sub x₄ x₁, smul_neg, neg_smul]
  have e2'' : x₂ - x₁ = (1 - q) • (x₄ - x₁) := by
    have : x₂ - x₁ = (x₂ - x₄) + (x₄ - x₁) := by abel
    rw [this, e2']; module
  have e3' : x₃ - x₄ = (r - 1) • (x₄ - x₁) := by
    have : x₃ - x₄ = (x₃ - x₁) - (x₄ - x₁) := by abel
    rw [this, e3]; module
  have hq' : 0 < -q := neg_pos.2 hq
  have hq'' : 0 < 1 - q := by linarith
  constructor
  · refine angle_eq_pi_iff.2 ⟨by rw [e2']; exact smul_ne_zero hq'.ne' hd, (r - 1) / (-q), ?_, ?_⟩
    · exact div_neg_of_neg_of_pos (by linarith) hq'
    · rw [e2', e3', smul_smul, div_mul_cancel₀ _ hq'.ne']
  · refine angle_eq_pi_iff.2 ⟨by rw [e2'']; exact smul_ne_zero hq''.ne' hd, r / (1 - q), ?_, ?_⟩
    · exact div_neg_of_neg_of_pos hr hq''
    · rw [e2'', e3, smul_smul, div_mul_cancel₀ _ hq''.ne']

/-! ### Cone tubes -/

/-- `g` is the centreline, parametrised by arc length on `[a, b]`, of a tube whose width at `s` is `k * s`; `T` is its
unit tangent. `curv`: the radius of curvature is at least half the width. `apart`: two places so far apart along the
tube that the allowed curvature could turn it by `π` in between keep their full distance, so the balls of
diameter `k * s` and `k * t` round them do not overlap. -/
structure ConeTube (k a b : ℝ) (g T : ℝ → V) : Prop where
  k_pos : 0 < k
  a_pos : 0 < a
  deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g (T s) (Icc a b) s
  unit : ∀ s ∈ Icc a b, ‖T s‖ = 1
  curv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖T s - T t‖ ≤ 2 / (k * s) * (t - s)
  apart : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, exp (π * k / 2) * s ≤ t → k * (s + t) / 2 ≤ ‖g s - g t‖

/-- The curve meets a line in four points whose order along the line is 3, 1, 4, 2. -/
def FourPointLine (a b : ℝ) (g : ℝ → V) : Prop :=
  ∃ t₁ t₂ t₃ t₄ : ℝ, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ ≤ b ∧
    Sbtw ℝ (g t₃) (g t₁) (g t₄) ∧ Sbtw ℝ (g t₁) (g t₄) (g t₂)

lemma lipschitz_of_unit {g T : ℝ → V} {a b : ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt g (T s) (Icc a b) s) (hu : ∀ s ∈ Icc a b, ‖T s‖ = 1) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖g s - g t‖ ≤ t - s := by
  intro s hs t ht hst
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) hd (fun x hx => (hu x hx).le) ht hs
  rwa [one_mul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub] at h

omit [InnerProductSpace ℝ V] in
/-- The bend rule makes the tangent continuous. -/
lemma continuousOn_of_curv {k a b : ℝ} {T : ℝ → V} (hk : 0 < k) (ha : 0 < a)
    (hcurv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖T s - T t‖ ≤ 2 / (k * s) * (t - s)) : ContinuousOn T (Icc a b) := by
  intro s hs
  have hab : a ≤ b := hs.1.trans hs.2
  have hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (T x) (T y) ≤ 2 / (k * a) * dist x y := by
    have aux : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (T x) (T y) ≤ 2 / (k * a) * dist x y := by
      intro x hx y hy hxy
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
      refine (hcurv x hx y hy hxy).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hx.1 hk.le)
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact aux x hx y hy hxy
    · rw [dist_comm, dist_comm x y]; exact aux y hy x hx hxy
  have : LipschitzOnWith (Real.toNNReal (2 / (k * a))) T (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hL x hx y hy
  exact this.continuousOn s hs

/-- Between `s` and `t` a curve that obeys the bend rule turns by at most `(2/k) log (t/s)`. -/
lemma turning_of_curv {k a b : ℝ} {T : ℝ → V} (hk : 0 < k) (ha : 0 < a)
    (hunit : ∀ s ∈ Icc a b, ‖T s‖ = 1)
    (hcurv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖T s - T t‖ ≤ 2 / (k * s) * (t - s)) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    angle (T s) (T t) ≤ 2 / k * log (t / s) := by
  have hs0 : 0 < s := ha.trans_le hs
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  refine angle_le_of_speed (p := T) (B := fun w => 2 / k * log (w / s)) (B' := fun w => 2 / k * (1 / w)) hst
    ?_ ((continuousOn_of_curv hk ha hcurv).mono hsub) ?_ ?_ ?_ ?_ ?_
  · intro w hw h0
    have := hunit w (hsub hw)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · simp [div_self hs0.ne']
  · refine continuousOn_const.mul (ContinuousOn.log (continuousOn_id.div_const _) ?_)
    intro w hw
    exact (div_pos (hs0.trans_le hw.1) hs0).ne'
  · intro x hx
    have hx0 : 0 < x := hs0.trans_le hx.1
    have h2 := (((hasDerivAt_id x).div_const s).log (div_pos hx0 hs0).ne').const_mul (2 / k)
    have e1 : 1 / s / (id x / s) = 1 / x := by simp only [id]; field_simp
    rw [e1] at h2
    exact h2.hasDerivWithinAt
  · intro x hx
    have := hs0.trans_le hx.1
    positivity
  · intro x hx r hr z hz
    have hx0 : 0 < x := hs0.trans_le hx.1
    have h1 := hcurv x (hsub ⟨hx.1, hx.2.le⟩) z (hsub ⟨hx.1.trans hz.1.le, hz.2.le⟩) hz.1.le
    have e1 : 2 / k * (1 / x) = 2 / (k * x) := by field_simp
    rw [e1] at hr
    rw [hunit x (hsub ⟨hx.1, hx.2.le⟩), mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right hr.le (by linarith [hz.1]))

namespace ConeTube

variable {k a b : ℝ} {g T : ℝ → V}

lemma contT (h : ConeTube k a b g T) : ContinuousOn T (Icc a b) := continuousOn_of_curv h.k_pos h.a_pos h.curv

/-- Between `s` and `t` the tube turns by at most `(2/k) log (t/s)`. -/
lemma turning (h : ConeTube k a b g T) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    angle (T s) (T t) ≤ 2 / k * log (t / s) := turning_of_curv h.k_pos h.a_pos h.unit h.curv hs hst ht

/-- If two later points are seen from `g s` in opposite directions, the tube has grown by the factor `exp (π k / 2)`. -/
lemma growth_of_opposite (h : ConeTube k a b g T) {s u v : ℝ} (hs : a ≤ s) (hsu : s < u) (huv : u ≤ v) (hv : v ≤ b)
    (hπ : angle (g u - g s) (g v - g s) = π) : exp (π * k / 2) * s ≤ v := by
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hk := h.k_pos
  have hs0 : 0 < s := h.a_pos.trans_le hs
  have hsv : s ≤ v := hsu.le.trans huv
  have hv0 : 0 < v := hs0.trans_le hsv
  have hsub : Icc s v ⊆ Icc a b := Icc_subset_Icc hs hv
  set m := √(s * v) with hm
  have hmm : m * m = s * v := mul_self_sqrt (by positivity)
  have hm0 : 0 < m := sqrt_pos.2 (by positivity)
  have hsm : s ≤ m := by nlinarith
  have hmv : m ≤ v := by nlinarith
  have hlogv : log (v / s) < π * k / 2 := by
    rw [log_lt_iff_lt_exp (div_pos hv0 hs0), div_lt_iff₀ hs0]; exact hcon
  have hhalf : log (m / s) < π * k / 4 := by
    have h1 : (m / s) * (m / s) = v / s := by
      field_simp; nlinarith
    have h2 : log (m / s) + log (m / s) = log (v / s) := by
      rw [← log_mul (by positivity) (by positivity), h1]
    linarith
  have hhalf' : log (v / m) < π * k / 4 := by
    have h1 : v / m = m / s := by
      rw [div_eq_div_iff hm0.ne' hs0.ne']; linarith
    rwa [h1]
  have hsmall : ∀ x : ℝ, x < π * k / 4 → 2 / k * x < π / 2 := by
    intro x hx
    have : 2 / k * x < 2 / k * (π * k / 4) := mul_lt_mul_of_pos_left hx (by positivity)
    have e1 : 2 / k * (π * k / 4) = π / 2 := by field_simp; ring
    linarith
  have hacute : ∀ w ∈ Icc s v, 0 < ⟪T w, T m⟫ := by
    intro w hw
    refine inner_pos_of_angle_lt (h.unit w (hsub hw)) (h.unit m (hsub ⟨hsm, hmv⟩)) ?_
    have hw0 : 0 < w := hs0.trans_le hw.1
    rcases le_total w m with hwm | hwm
    · refine (h.turning (hs.trans hw.1) hwm (hmv.trans hv)).trans_lt (hsmall _ (lt_of_le_of_lt ?_ hhalf))
      exact log_le_log (by positivity) (div_le_div_of_nonneg_left hm0.le hs0 hw.1)
    · rw [angle_comm]
      refine (h.turning (hs.trans hsm) hwm (hw.2.trans hv)).trans_lt (hsmall _ (lt_of_le_of_lt ?_ hhalf'))
      exact log_le_log (by positivity) (div_le_div_of_nonneg_right hw.2 hm0.le)
  exact no_return (fun x hx => (h.deriv x (hsub hx)).mono hsub) hacute ⟨hsu, huv⟩ ⟨hsu.trans_le huv, le_rfl⟩ hπ

/-- **The four-point bound**, for a tube of any length. With `E = exp (π k / 2)`. -/
theorem four_point_ineq (h : ConeTube k a b g T) (hline : FourPointLine a b g) :
    exp (π * k / 2) ^ 3 * (a + b) ≤ a + b + exp (π * k / 2) * (b - a) := by
  obtain ⟨t₁, t₂, t₃, t₄, h1, h12, h23, h34, h4, hA, hB⟩ := hline
  have hk := h.k_pos
  have ha := h.a_pos
  set E := exp (π * k / 2) with hE
  have hE1 : 1 < E := by rw [hE]; exact one_lt_exp_iff.2 (by positivity)
  have ht1 : 0 < t₁ := ha.trans_le h1
  have hlip := lipschitz_of_unit h.deriv h.unit
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (h.deriv s hs).continuousWithinAt
  -- directions seen from the points 1 and 4
  have h1_34 : angle (g t₃ - g t₁) (g t₄ - g t₁) = π := hA.angle₁₂₃_eq_pi
  have h4_12 : angle (g t₁ - g t₄) (g t₂ - g t₄) = π := hB.angle₁₂₃_eq_pi
  obtain ⟨h4_23, h1_23⟩ := opposite_of_chain hA hB
  -- point 3 is already far from point 1
  have hg : E * t₁ ≤ t₃ := h.growth_of_opposite h1 h12 h23.le (h34.le.trans h4) h1_23
  -- half-turn of [3,4] seen from 1
  have hs34 : Icc t₃ t₄ ⊆ Icc a b := Icc_subset_Icc (by linarith) h4
  have A : E * (t₃ + t₁) ≤ t₄ + t₁ := by
    refine half_turn (c := g t₁) h34.le hk (by linarith) (fun s hs t ht => hlip s (hs34 hs) t (hs34 ht))
      (hcont.mono hs34) ?_ h1_34
    intro w hw
    have := h.apart t₁ ⟨h1, by linarith⟩ w (hs34 hw) (hg.trans hw.1)
    rw [norm_sub_rev]; linarith
  have hfar4 : ∀ w ∈ Icc t₁ t₃, k * (w + t₄) / 2 ≤ ‖g w - g t₄‖ := by
    intro w hw
    refine h.apart w ⟨h1.trans hw.1, by linarith [hw.2]⟩ t₄ ⟨by linarith, h4⟩ ?_
    nlinarith [hw.2]
  have hs12 : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc h1 (by linarith)
  have hs23 : Icc t₂ t₃ ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have B1 : E * (t₁ + t₄) ≤ t₂ + t₄ :=
    half_turn (c := g t₄) h12.le hk (by linarith) (fun s hs t ht => hlip s (hs12 hs) t (hs12 ht))
      (hcont.mono hs12) (fun w hw => hfar4 w ⟨hw.1, hw.2.trans h23.le⟩) h4_12
  have B2 : E * (t₂ + t₄) ≤ t₃ + t₄ :=
    half_turn (c := g t₄) h23.le hk (by linarith) (fun s hs t ht => hlip s (hs23 hs) t (hs23 ht))
      (hcont.mono hs23) (fun w hw => hfar4 w ⟨h12.le.trans hw.1, hw.2⟩) h4_23
  have hE0 : 0 < E := by linarith
  have C : E ^ 3 * (t₁ + t₄) ≤ t₁ + t₄ + E * (t₄ - t₁) := by
    have c1 : E * (E * (t₁ + t₄)) ≤ E * (t₂ + t₄) := mul_le_mul_of_nonneg_left B1 hE0.le
    have c2 : E * (E * (E * (t₁ + t₄))) ≤ E * (t₃ + t₄) := mul_le_mul_of_nonneg_left (c1.trans B2) hE0.le
    nlinarith
  -- pass from the four points to the ends
  have hs : 0 < t₁ + t₄ := by linarith
  have D : (t₄ - t₁) * (a + b) ≤ (b - a) * (t₁ + t₄) := by nlinarith [mul_le_mul h1 h4 (by linarith) ht1.le]
  have F : (E ^ 3 - 1) * (t₁ + t₄) * (a + b) ≤ E * (b - a) * (t₁ + t₄) := by
    have hab : 0 < a + b := by linarith
    have f1 : (E ^ 3 - 1) * (t₁ + t₄) ≤ E * (t₄ - t₁) := by linarith
    have f2 := mul_le_mul_of_nonneg_right f1 hab.le
    have f3 := mul_le_mul_of_nonneg_left D hE0.le
    nlinarith
  have G : (E ^ 3 - 1) * (a + b) ≤ E * (b - a) := by
    refine le_of_mul_le_mul_right ?_ hs
    nlinarith
  linarith

/-- For every length: `E ^ 3 < E + 1`, so `E` is below the plastic number `1.3247…`. -/
theorem lt_plastic (h : ConeTube k a b g T) (hline : FourPointLine a b g) :
    exp (π * k / 2) ^ 3 < exp (π * k / 2) + 1 := by
  have h1 := h.four_point_ineq hline
  obtain ⟨t₁, t₂, t₃, t₄, h1', h12, h23, h34, h4, -, -⟩ := hline
  have ha := h.a_pos
  have hE0 := exp_pos (π * k / 2)
  have hab : 0 < a + b := by linarith
  by_contra hcon
  have hcon := le_of_not_gt hcon
  have := mul_le_mul_of_nonneg_right hcon hab.le
  nlinarith [mul_pos hE0 ha]

/-- **Main theorem.** A cone tube with a four-point line has `k < 0.17903`. Straightened, the balls of diameter `k * s` fill a cone of opening
angle `2 * arcsin (k / 2)`, which is then below 10.28°. -/
theorem k_lt (h : ConeTube k a b g T) (hline : FourPointLine a b g) : k < 0.17903 := by
  have h1 := h.lt_plastic hline
  by_contra hcon
  have hcon := le_of_not_gt hcon
  set E := exp (π * k / 2) with hE
  have hx : (0.2812196 : ℝ) ≤ π * k / 2 := by nlinarith [pi_gt_d6]
  have h2 : (1.324743 : ℝ) ≤ E := by
    have h3 := sum_le_exp_of_nonneg (x := (0.2812196 : ℝ)) (by norm_num) 7
    have h4 : exp (0.2812196 : ℝ) ≤ E := exp_le_exp.2 hx
    refine le_trans ?_ (h3.trans h4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : 0 ≤ (E - 1.324743) * (E ^ 2 + 1.324743 * E + 1.324743 ^ 2 - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- An arm whose opening angle is 10° (`k = 2 sin 5° ≥ 0.1743`) and whose thick end is at most 8.96 times as wide as its
thin end has no four-point line. -/
theorem ten_degree_arm (h : ConeTube k a b g T) (hk : 0.1743 ≤ k) (hab : b ≤ 8.96 * a) : ¬ FourPointLine a b g := by
  intro hline
  have h1 := h.four_point_ineq hline
  obtain ⟨t₁, t₂, t₃, t₄, h1', h12, h23, h34, h4, -, -⟩ := hline
  have ha := h.a_pos
  set E := exp (π * k / 2) with hE
  have hx : (0.2737 : ℝ) ≤ π * k / 2 := by nlinarith [pi_gt_d6]
  have h2 : (1.3 : ℝ) ≤ E := by
    have h3 := sum_le_exp_of_nonneg (x := (0.2737 : ℝ)) (by norm_num) 4
    refine le_trans ?_ (h3.trans (exp_le_exp.2 hx))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h5 : 0.8 * E + 1 < E ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)]
  have h6 : b - a ≤ 0.8 * (a + b) := by linarith
  have h7 : 0 < a + b := by linarith
  have h8 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ E)
  have h9 := mul_lt_mul_of_pos_right h5 h7
  nlinarith

end ConeTube

/-! ### Rope of constant width 1 -/

/-- Centreline of a rope of width `1`, parametrised by arc length. -/
structure Rope (a b : ℝ) (g T : ℝ → V) : Prop where
  deriv : ∀ s ∈ Icc a b, HasDerivWithinAt g (T s) (Icc a b) s
  unit : ∀ s ∈ Icc a b, ‖T s‖ = 1
  curv : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖T s - T t‖ ≤ 2 * (t - s)
  apart : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, π / 2 ≤ t - s → 1 ≤ ‖g s - g t‖

/-- Seen from a point at distance at least `1`, a unit-speed curve sweeps at most its length. -/
lemma sweep_rope {g : ℝ → V} {a b : ℝ} {c : V} (hab : a ≤ b)
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖g s - g t‖ ≤ t - s)
    (hcont : ContinuousOn g (Icc a b)) (hfar : ∀ w ∈ Icc a b, 1 ≤ ‖g w - c‖) :
    angle (g a - c) (g b - c) ≤ b - a := by
  refine angle_le_of_speed (p := fun w => g w - c) (B := fun w => w - a) (B' := fun _ => 1) hab ?_
    (hcont.sub continuousOn_const) (by simp) (continuousOn_id.sub continuousOn_const) ?_ (fun _ _ => zero_le_one) ?_
  · intro w hw h0
    have h1 := hfar w hw
    rw [h0, norm_zero] at h1
    linarith
  · intro x _
    exact ((hasDerivAt_id x).sub_const a).hasDerivWithinAt
  · intro x hx r hr z hz
    have h1 := hfar x ⟨hx.1, hx.2.le⟩
    have h2 := hlip x ⟨hx.1, hx.2.le⟩ z ⟨hx.1.trans hz.1.le, hz.2.le⟩ hz.1.le
    have h5 : 0 < z - x := sub_pos.2 hz.1
    have h6 : (g x - c) - (g z - c) = g x - g z := by abel
    simp only [h6]
    have h7 : 1 ≤ r * ‖g x - c‖ := by nlinarith
    nlinarith

namespace Rope

variable {a b : ℝ} {g T : ℝ → V}

lemma contT (h : Rope a b g T) : ContinuousOn T (Icc a b) := by
  have : LipschitzOnWith 2 T (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rcases le_total x y with hxy | hxy
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
      exact h.curv x hx y hy hxy
    · rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith)]
      exact h.curv y hy x hx hxy
  exact this.continuousOn

lemma turning (h : Rope a b g T) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    angle (T s) (T t) ≤ 2 * (t - s) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  refine angle_le_of_speed (p := T) (B := fun w => 2 * (w - s)) (B' := fun _ => 2) hst
    ?_ (h.contT.mono hsub) (by simp) (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_
    (fun _ _ => zero_le_two) ?_
  · intro w hw h0
    have := h.unit w (hsub hw)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro x _
    simpa using (((hasDerivAt_id x).sub_const s).const_mul 2).hasDerivWithinAt
  · intro x hx r hr z hz
    have h1 := h.curv x (hsub ⟨hx.1, hx.2.le⟩) z (hsub ⟨hx.1.trans hz.1.le, hz.2.le⟩) hz.1.le
    rw [h.unit x (hsub ⟨hx.1, hx.2.le⟩), mul_one]
    exact h1.trans (mul_le_mul_of_nonneg_right hr.le (by linarith [hz.1]))

lemma length_of_opposite (h : Rope a b g T) {s u v : ℝ} (hs : a ≤ s) (hsu : s < u) (huv : u ≤ v) (hv : v ≤ b)
    (hπ : angle (g u - g s) (g v - g s) = π) : π / 2 ≤ v - s := by
  by_contra hcon
  have hcon := lt_of_not_ge hcon
  have hsub : Icc s v ⊆ Icc a b := Icc_subset_Icc hs hv
  have hsv : s ≤ v := hsu.le.trans huv
  have hacute : ∀ w ∈ Icc s v, 0 < ⟪T w, T ((s + v) / 2)⟫ := by
    intro w hw
    have hmI : (s + v) / 2 ∈ Icc s v := ⟨by linarith, by linarith⟩
    refine inner_pos_of_angle_lt (h.unit w (hsub hw)) (h.unit _ (hsub hmI)) ?_
    rcases le_total w ((s + v) / 2) with hwm | hwm
    · have := h.turning (hs.trans hw.1) hwm (hmI.2.trans hv)
      linarith [hw.1]
    · rw [angle_comm]
      have := h.turning (hs.trans hmI.1) hwm (hw.2.trans hv)
      linarith [hw.2]
  exact no_return (fun x hx => (h.deriv x (hsub hx)).mono hsub) hacute ⟨hsu, huv⟩ ⟨hsu.trans_le huv, le_rfl⟩ hπ

/-- **Rope.** A rope of width `1` with a four-point line has length at least `3 π + 1 = 10.42…`. -/
theorem length_ge (h : Rope a b g T) (hline : FourPointLine a b g) : 3 * π + 1 ≤ b - a := by
  obtain ⟨t₁, t₂, t₃, t₄, h1, h12, h23, h34, h4, hA, hB⟩ := hline
  have hlip := lipschitz_of_unit h.deriv h.unit
  have hcont : ContinuousOn g (Icc a b) := fun s hs => (h.deriv s hs).continuousWithinAt
  have hπ := pi_pos
  have h1_34 : angle (g t₃ - g t₁) (g t₄ - g t₁) = π := hA.angle₁₂₃_eq_pi
  have h4_12 : angle (g t₁ - g t₄) (g t₂ - g t₄) = π := hB.angle₁₂₃_eq_pi
  obtain ⟨-, h1_23⟩ := opposite_of_chain hA hB
  have hg : π / 2 ≤ t₃ - t₁ := h.length_of_opposite h1 h12 h23.le (h34.le.trans h4) h1_23
  have hs34 : Icc t₃ t₄ ⊆ Icc a b := Icc_subset_Icc (by linarith) h4
  have hs12 : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc h1 (by linarith)
  have hs23 : Icc t₂ t₃ ⊆ Icc a b := Icc_subset_Icc (by linarith) (by linarith)
  have A : π ≤ t₄ - t₃ := by
    rw [← h1_34]
    refine sweep_rope h34.le (fun s hs t ht => hlip s (hs34 hs) t (hs34 ht)) (hcont.mono hs34) fun w hw => ?_
    rw [norm_sub_rev]
    exact h.apart t₁ ⟨h1, by linarith⟩ w (hs34 hw) (by linarith [hw.1])
  have hfar4 : ∀ w ∈ Icc t₁ t₃, 1 ≤ ‖g w - g t₄‖ := fun w hw =>
    h.apart w ⟨h1.trans hw.1, by linarith [hw.2]⟩ t₄ ⟨by linarith, h4⟩ (by linarith [hw.2])
  have B1 : π ≤ t₂ - t₁ := by
    rw [← h4_12]
    exact sweep_rope h12.le (fun s hs t ht => hlip s (hs12 hs) t (hs12 ht)) (hcont.mono hs12)
      fun w hw => hfar4 w ⟨hw.1, hw.2.trans h23.le⟩
  have hfar1 : ∀ w ∈ Icc t₂ t₃, 1 ≤ ‖g w - g t₁‖ := by
    intro w hw
    rw [norm_sub_rev]
    exact h.apart t₁ ⟨h1, by linarith⟩ w (hs23 hw) (by linarith [hw.1])
  -- the middle arc: quarter turn round 4, across the gap, quarter turn round 1
  set d := g t₄ - g t₁ with hd
  have hd1 : 1 ≤ ‖d‖ := by
    have := hfar4 t₁ ⟨le_rfl, by linarith⟩
    rwa [norm_sub_rev] at this
  have hd0 : 0 < ‖d‖ := by linarith
  have hdd : ⟪d, d⟫ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
  obtain ⟨-, r, hr, he3⟩ := angle_eq_pi_iff.1 ((angle_comm _ _).trans h1_34)
  -- he3 : g t₃ - g t₁ = r • (g t₄ - g t₁)
  obtain ⟨-, q, hq, he2⟩ := angle_eq_pi_iff.1 h4_12
  -- he2 : g t₂ - g t₄ = q • (g t₁ - g t₄)
  have he2' : g t₂ - g t₄ = (-q) • d := by rw [he2, hd, ← neg_sub (g t₄) (g t₁), smul_neg, neg_smul]
  have hφcont : ContinuousOn (fun s => ⟪g s - g t₁, d⟫) (Icc t₂ t₃) :=
    ((hcont.mono hs23).sub continuousOn_const).inner continuousOn_const
  have hφ3 : ⟪g t₃ - g t₁, d⟫ < 0 := by
    rw [he3, inner_smul_left, hdd]
    simp only [conj_trivial]
    exact mul_neg_of_neg_of_pos hr (by positivity)
  have hφ2 : ‖d‖ ^ 2 < ⟪g t₂ - g t₁, d⟫ := by
    have : g t₂ - g t₁ = (g t₂ - g t₄) + d := by rw [hd]; abel
    rw [this, he2', inner_add_left, inner_smul_left, hdd]
    simp only [conj_trivial]
    nlinarith [mul_pos (neg_pos.2 hq) (pow_pos hd0 2)]
  obtain ⟨p, hp, hφp⟩ : ∃ p ∈ Icc t₂ t₃, ⟪g p - g t₁, d⟫ = ‖d‖ ^ 2 := by
    have := intermediate_value_Icc' h23.le hφcont
    exact this ⟨by nlinarith [pow_pos hd0 2], hφ2.le⟩
  have hsub : Icc p t₃ ⊆ Icc t₂ t₃ := Icc_subset_Icc hp.1 le_rfl
  obtain ⟨z, hz, hφz⟩ : ∃ z ∈ Icc p t₃, ⟪g z - g t₁, d⟫ = 0 := by
    have := intermediate_value_Icc' hp.2 (hφcont.mono hsub)
    exact this ⟨hφ3.le, by simp only [hφp]; positivity⟩
  have M1 : π / 2 ≤ p - t₂ := by
    have hperp : ⟪g t₂ - g t₄, g p - g t₄⟫ = 0 := by
      have e1 : g p - g t₄ = (g p - g t₁) - d := by rw [hd]; abel
      rw [he2', inner_smul_left, e1, inner_sub_right, real_inner_comm, hφp, hdd]
      simp
    rw [← (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hperp]
    have hsub' : Icc t₂ p ⊆ Icc t₂ t₃ := Icc_subset_Icc le_rfl hp.2
    exact sweep_rope hp.1 (fun s hs t ht => hlip s (hs23 (hsub' hs)) t (hs23 (hsub' ht)))
      (hcont.mono (hsub'.trans hs23)) fun w hw => hfar4 w ⟨h12.le.trans hw.1, hw.2.trans hp.2⟩
  have M3 : π / 2 ≤ t₃ - z := by
    have hperp : ⟪g z - g t₁, g t₃ - g t₁⟫ = 0 := by
      rw [he3, inner_smul_right, hφz, mul_zero]
    rw [← (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hperp]
    have hsub' : Icc z t₃ ⊆ Icc t₂ t₃ := Icc_subset_Icc (hp.1.trans hz.1) le_rfl
    exact sweep_rope hz.2 (fun s hs t ht => hlip s (hs23 (hsub' hs)) t (hs23 (hsub' ht)))
      (hcont.mono (hsub'.trans hs23)) fun w hw => hfar1 w (hsub' hw)
  have M2 : 1 ≤ z - p := by
    have e1 : ⟪g p - g z, d⟫ = ‖d‖ ^ 2 := by
      have : g p - g z = (g p - g t₁) - (g z - g t₁) := by abel
      rw [this, inner_sub_left, hφp, hφz, sub_zero]
    have e2 := real_inner_le_norm (g p - g z) d
    have e3 := hlip p (hs23 hp) z (hs23 (hsub hz)) hz.1
    have e4 : ‖d‖ ≤ ‖g p - g z‖ := by
      rw [e1] at e2
      refine le_of_mul_le_mul_right ?_ hd0
      nlinarith
    linarith
  linarith

end Rope

end KnottedCone
