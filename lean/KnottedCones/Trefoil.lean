/-
The standard trefoil arc `t ↦ (t³ - 3t, t⁴ - 4t², t⁵ - 10t)`, `-3 ≤ t ≤ 3` (Shastri's polynomial trefoil), meets exactly one line in
four points in the order 3, 1, 4, 2, and does so nondegenerately. Hence every arc deformable to it (or to its mirror image), without
self-crossing and with exposed ends, has such a line, and every trefoil tube obeys the bounds of `Geometry.lean`.
-/
import Mathlib
import KnottedCones.Brouwer
import KnottedCones.Geometry
import KnottedCones.Persistence
import KnottedCones.Discs

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace KnottedCone

/-- The standard trefoil arc. -/
noncomputable def trefoil (t : ℝ) : E3 := !₂[t ^ 3 - 3 * t, t ^ 4 - 4 * t ^ 2, t ^ 5 - 10 * t]

/-- Its velocity. -/
noncomputable def trefoil' (t : ℝ) : E3 := !₂[3 * t ^ 2 - 3, 4 * t ^ 3 - 8 * t, 5 * t ^ 4 - 10]

@[simp] lemma trefoil_0 (t : ℝ) : trefoil t 0 = t ^ 3 - 3 * t := rfl
@[simp] lemma trefoil_1 (t : ℝ) : trefoil t 1 = t ^ 4 - 4 * t ^ 2 := rfl
@[simp] lemma trefoil_2 (t : ℝ) : trefoil t 2 = t ^ 5 - 10 * t := rfl
@[simp] lemma trefoil'_0 (t : ℝ) : trefoil' t 0 = 3 * t ^ 2 - 3 := rfl
@[simp] lemma trefoil'_1 (t : ℝ) : trefoil' t 1 = 4 * t ^ 3 - 8 * t := rfl
@[simp] lemma trefoil'_2 (t : ℝ) : trefoil' t 2 = 5 * t ^ 4 - 10 := rfl

lemma hasDerivAt_trefoil (t : ℝ) : HasDerivAt trefoil (trefoil' t) t := by
  have h0 : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t) (3 * t ^ 2 - 3) t := by
    exact ((hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_id' t).const_mul 3)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 4 - 4 * t ^ 2) (4 * t ^ 3 - 8 * t) t := by
    exact ((hasDerivAt_pow 4 t).fun_sub ((hasDerivAt_pow 2 t).const_mul 4)).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 5 - 10 * t) (5 * t ^ 4 - 10) t := by
    exact ((hasDerivAt_pow 5 t).fun_sub ((hasDerivAt_id' t).const_mul 10)).congr_deriv (by norm_num)
  have h : HasDerivAt (fun t : ℝ => (![t ^ 3 - 3 * t, t ^ 4 - 4 * t ^ 2, t ^ 5 - 10 * t] : Fin 3 → ℝ))
      ![3 * t ^ 2 - 3, 4 * t ^ 3 - 8 * t, 5 * t ^ 4 - 10] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h

lemma continuous_trefoil : Continuous trefoil :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_trefoil t).continuousAt

lemma continuous_trefoil' : Continuous trefoil' := by
  have h : Continuous (fun t : ℝ => (![3 * t ^ 2 - 3, 4 * t ^ 3 - 8 * t, 5 * t ^ 4 - 10] : Fin 3 → ℝ)) := by
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

lemma trefoil'_ne_zero (t : ℝ) : trefoil' t ≠ 0 := by
  intro h
  have h0 : 3 * t ^ 2 - 3 = 0 := by simpa using congrArg (fun p : E3 => p 0) h
  have h1 : 4 * t ^ 3 - 8 * t = 0 := by simpa using congrArg (fun p : E3 => p 1) h
  have h2 : t = 0 := by linear_combination (t / 3) * h0 - h1 / 4
  rw [h2] at h0; norm_num at h0

lemma trefoil_injective : Function.Injective trefoil := by
  intro t u h
  have h0 : t ^ 3 - 3 * t = u ^ 3 - 3 * u := congrArg (fun p : E3 => p 0) h
  have h1 : t ^ 4 - 4 * t ^ 2 = u ^ 4 - 4 * u ^ 2 := congrArg (fun p : E3 => p 1) h
  have h2 : t ^ 5 - 10 * t = u ^ 5 - 10 * u := congrArg (fun p : E3 => p 2) h
  by_contra hne
  have hd : t - u ≠ 0 := sub_ne_zero.2 hne
  have k0 : t ^ 2 + t * u + u ^ 2 - 3 = 0 := mul_left_cancel₀ hd (by linear_combination h0)
  have k1 : (t + u) * (t ^ 2 + u ^ 2 - 4) = 0 := mul_left_cancel₀ hd (by linear_combination h1)
  have k2 : t ^ 4 + t ^ 3 * u + t ^ 2 * u ^ 2 + t * u ^ 3 + u ^ 4 - 10 = 0 :=
    mul_left_cancel₀ hd (by linear_combination h2)
  rcases mul_eq_zero.1 k1 with h | h
  · have e : u = -t := by linarith
    subst e
    have e2 : t ^ 2 = 3 := by linarith
    have e4 : t ^ 4 = 9 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, e2]; norm_num
    nlinarith
  · have e1 : t ^ 2 + u ^ 2 = 4 := by linarith
    have e2 : t * u = -1 := by linarith
    have e3 : t ^ 4 + t ^ 3 * u + t ^ 2 * u ^ 2 + t * u ^ 3 + u ^ 4
        = (t ^ 2 + u ^ 2) ^ 2 - (t * u) ^ 2 + (t * u) * (t ^ 2 + u ^ 2) := by ring
    rw [e3, e1, e2] at k2
    norm_num at k2

lemma trefoil_exposed : ExposedArc (-3) 3 trefoil := by
  have hy : ∀ u ∈ Icc (-3 : ℝ) 3, u ^ 4 - 4 * u ^ 2 ≤ 45 := by
    intro u hu
    have : u ^ 2 ≤ 9 := by nlinarith [hu.1, hu.2]
    nlinarith [sq_nonneg u]
  have hy' : ∀ u ∈ Icc (-3 : ℝ) 3, u ^ 4 - 4 * u ^ 2 = 45 → u = -3 ∨ u = 3 := by
    intro u hu h
    have h1 : (u ^ 2 - 9) * (u ^ 2 + 5) = 0 := by linear_combination h
    have h2 : u ^ 2 + 5 ≠ 0 := by positivity
    have h3 := (mul_eq_zero.1 h1).resolve_right h2
    have h4 : (u + 3) * (u - 3) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h | h
    · left; linarith
    · right; linarith
  have key : ∀ e : ℝ, (e = -3 ∨ e = 3) → ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-3 : ℝ) 3,
      ¬ Sbtw ℝ (trefoil u) (trefoil e) (trefoil v) := by
    intro e he u hu v hv h
    obtain ⟨c, c0, c1, hc⟩ := exists_weight_of_sbtw h
    have hX : e ^ 3 - 3 * e = (1 - c) * (u ^ 3 - 3 * u) + c * (v ^ 3 - 3 * v) := by
      simpa using congrArg (fun p : E3 => p 0) hc
    have hY : e ^ 4 - 4 * e ^ 2 = (1 - c) * (u ^ 4 - 4 * u ^ 2) + c * (v ^ 4 - 4 * v ^ 2) := by
      simpa using congrArg (fun p : E3 => p 1) hc
    have hE : e ^ 4 - 4 * e ^ 2 = 45 := by rcases he with rfl | rfl <;> norm_num
    have yu : u ^ 4 - 4 * u ^ 2 = 45 := by
      apply le_antisymm (hy u hu); nlinarith [hy u hu, hy v hv]
    have yv : v ^ 4 - 4 * v ^ 2 = 45 := by
      apply le_antisymm (hy v hv); nlinarith [hy u hu, hy v hv]
    have nu : trefoil e ≠ trefoil u := h.2.1
    have nv : trefoil e ≠ trefoil v := h.2.2
    rcases he with rfl | rfl <;> rcases hy' u hu yu with rfl | rfl <;> rcases hy' v hv yv with rfl | rfl <;>
      first | exact nu rfl | exact nv rfl | (norm_num at hX; linarith)
  exact ⟨trefoil_injective.injOn, key (-3) (Or.inl rfl), key 3 (Or.inr rfl)⟩

/-! ### Only one line -/

/-- A cubic with four roots is zero. -/
lemma cubic_zero {p q r s c₃ c₂ c₁ c₀ : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hp : c₃ * p ^ 3 + c₂ * p ^ 2 + c₁ * p + c₀ = 0) (hq : c₃ * q ^ 3 + c₂ * q ^ 2 + c₁ * q + c₀ = 0)
    (hr : c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0) (hs : c₃ * s ^ 3 + c₂ * s ^ 2 + c₁ * s + c₀ = 0) :
    c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have d1 : c₃ * (p ^ 2 + p * q + q ^ 2) + c₂ * (p + q) + c₁ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hpq.ne) (by linear_combination hp - hq)
  have d2 : c₃ * (q ^ 2 + q * r + r ^ 2) + c₂ * (q + r) + c₁ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hqr.ne) (by linear_combination hq - hr)
  have d3 : c₃ * (r ^ 2 + r * s + s ^ 2) + c₂ * (r + s) + c₁ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hrs.ne) (by linear_combination hr - hs)
  have e1 : c₃ * (p + q + r) + c₂ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 (hpq.trans hqr).ne) (by linear_combination d1 - d2)
  have e2 : c₃ * (q + r + s) + c₂ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 (hqr.trans hrs).ne) (by linear_combination d2 - d3)
  have f : c₃ = 0 := by
    have hne : p - s ≠ 0 := sub_ne_zero.2 ((hpq.trans hqr).trans hrs).ne
    exact mul_left_cancel₀ hne (by linear_combination e1 - e2)
  subst f
  have g2 : c₂ = 0 := by linarith
  subst g2
  have g1 : c₁ = 0 := by linarith
  subst g1
  exact ⟨rfl, rfl, rfl, by linarith⟩

/-- Four collinear points of the standard trefoil have parameters with `t⁴ - 4t² + 2 = 0`. -/
lemma quartic_of_line {p q r s l u : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (l1 : l < 1) (u0 : 0 < u)
    (X1 : p ^ 3 - 3 * p = (1 - l) * (r ^ 3 - 3 * r) + l * (s ^ 3 - 3 * s))
    (Y1 : p ^ 4 - 4 * p ^ 2 = (1 - l) * (r ^ 4 - 4 * r ^ 2) + l * (s ^ 4 - 4 * s ^ 2))
    (Z1 : p ^ 5 - 10 * p = (1 - l) * (r ^ 5 - 10 * r) + l * (s ^ 5 - 10 * s))
    (X2 : s ^ 3 - 3 * s = (1 - u) * (p ^ 3 - 3 * p) + u * (q ^ 3 - 3 * q))
    (Y2 : s ^ 4 - 4 * s ^ 2 = (1 - u) * (p ^ 4 - 4 * p ^ 2) + u * (q ^ 4 - 4 * q ^ 2))
    (Z2 : s ^ 5 - 10 * s = (1 - u) * (p ^ 5 - 10 * p) + u * (q ^ 5 - 10 * q)) :
    ∀ t, t = p ∨ t = q ∨ t = r ∨ t = s → t ^ 4 - 4 * t ^ 2 + 2 = 0 := by
  have hl : 1 - l ≠ 0 := by linarith
  have hu : u ≠ 0 := u0.ne'
  have hX : p ^ 3 - 3 * p - (s ^ 3 - 3 * s) ≠ 0 := by
    intro h
    have hr : r ^ 3 - 3 * r - (p ^ 3 - 3 * p) = 0 := mul_left_cancel₀ hl (by linear_combination (-1 : ℝ) * X1 + l * h)
    have hq : q ^ 3 - 3 * q - (p ^ 3 - 3 * p) = 0 := mul_left_cancel₀ hu (by linear_combination (-1 : ℝ) * X2 - h)
    have := (cubic_zero (c₃ := 1) (c₂ := 0) (c₁ := -3) (c₀ := -(p ^ 3 - 3 * p)) hpq hqr hrs (by ring)
      (by linear_combination hq) (by linear_combination hr) (by linear_combination -h)).1
    exact one_ne_zero this
  obtain ⟨α, hα⟩ : ∃ α, p ^ 4 - 4 * p ^ 2 - (s ^ 4 - 4 * s ^ 2) + α * (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)) = 0 :=
    ⟨-(p ^ 4 - 4 * p ^ 2 - (s ^ 4 - 4 * s ^ 2)) / (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)), by rw [div_mul_cancel₀ _ hX]; ring⟩
  obtain ⟨β, hβ⟩ : ∃ β, p ^ 5 - 10 * p - (s ^ 5 - 10 * s) + β * (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)) = 0 :=
    ⟨-(p ^ 5 - 10 * p - (s ^ 5 - 10 * s)) / (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)), by rw [div_mul_cancel₀ _ hX]; ring⟩
  obtain ⟨δ, qp⟩ : ∃ δ, p ^ 4 - 4 * p ^ 2 + α * (p ^ 3 - 3 * p) + δ = 0 := ⟨-(p ^ 4 - 4 * p ^ 2 + α * (p ^ 3 - 3 * p)), by ring⟩
  obtain ⟨γ, rp⟩ : ∃ γ, p ^ 5 - 10 * p + β * (p ^ 3 - 3 * p) + γ = 0 := ⟨-(p ^ 5 - 10 * p + β * (p ^ 3 - 3 * p)), by ring⟩
  have qs : s ^ 4 - 4 * s ^ 2 + α * (s ^ 3 - 3 * s) + δ = 0 := by linear_combination qp - hα
  have rs : s ^ 5 - 10 * s + β * (s ^ 3 - 3 * s) + γ = 0 := by linear_combination rp - hβ
  have qr : r ^ 4 - 4 * r ^ 2 + α * (r ^ 3 - 3 * r) + δ = 0 :=
    mul_left_cancel₀ hl (by linear_combination qp - l * qs - Y1 - α * X1)
  have rr : r ^ 5 - 10 * r + β * (r ^ 3 - 3 * r) + γ = 0 :=
    mul_left_cancel₀ hl (by linear_combination rp - l * rs - Z1 - β * X1)
  have qq : q ^ 4 - 4 * q ^ 2 + α * (q ^ 3 - 3 * q) + δ = 0 :=
    mul_left_cancel₀ hu (by linear_combination qs - (1 - u) * qp - Y2 - α * X2)
  have rq : q ^ 5 - 10 * q + β * (q ^ 3 - 3 * q) + γ = 0 :=
    mul_left_cancel₀ hu (by linear_combination rs - (1 - u) * rp - Z2 - β * X2)
  obtain ⟨k3, k2, k1, k0⟩ := cubic_zero (c₃ := β + 4 + α ^ 2) (c₂ := -α) (c₁ := -10 - 3 * β - δ - 3 * α ^ 2) (c₀ := γ + α * δ)
    hpq hqr hrs (by linear_combination rp - (p - α) * qp) (by linear_combination rq - (q - α) * qq)
    (by linear_combination rr - (r - α) * qr) (by linear_combination rs - (s - α) * qs)
  have a0 : α = 0 := by linarith
  subst a0
  have d2 : δ = 2 := by linarith
  subst d2
  rintro t (rfl | rfl | rfl | rfl)
  · linear_combination qp
  · linear_combination qq
  · linear_combination qr
  · linear_combination qs

/-- `√(2 - √2)`; the four parameters of the line are `± w` and `± (1 + √2) w`. -/
noncomputable def w : ℝ := √(2 - √2)

lemma s_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s_gt : 1.4 < (√2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma s_lt : (√2 : ℝ) < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
lemma w_sq : w ^ 2 = 2 - √2 := Real.sq_sqrt (by linarith [s_lt])
lemma w_pos : 0 < w := Real.sqrt_pos.2 (by linarith [s_lt])

/-- The four times and two weights of the only line. -/
noncomputable def lineParam : Fin 6 → ℝ := ![-((1 + √2) * w), -w, w, (1 + √2) * w, √2 - 1, 2 - √2]

lemma roots {t : ℝ} (h : t ^ 4 - 4 * t ^ 2 + 2 = 0) :
    t = -((1 + √2) * w) ∨ t = -w ∨ t = w ∨ t = (1 + √2) * w := by
  have hs := s_sq
  have hw := w_sq
  have h1 : ((t + (1 + √2) * w) * (t - (1 + √2) * w)) * ((t + w) * (t - w)) = 0 := by
    have e : (t + (1 + √2) * w) * (t - (1 + √2) * w) = t ^ 2 - (2 + √2) := by
      linear_combination (-(1 + √2) ^ 2) * hw + √2 * hs
    have e' : (t + w) * (t - w) = t ^ 2 - (2 - √2) := by linear_combination -hw
    rw [e, e']; linear_combination h - hs
  rcases mul_eq_zero.1 h1 with h2 | h2 <;> rcases mul_eq_zero.1 h2 with h3 | h3
  · left; linarith
  · right; right; right; linarith
  · right; left; linarith
  · right; right; left; linarith

lemma X_big : ((1 + √2) * w) ^ 3 - 3 * ((1 + √2) * w) = w := by
  have hs := s_sq
  have hw := w_sq
  have e : ((1 + √2) * w) ^ 2 = 2 + √2 := by linear_combination ((1 + √2) ^ 2) * hw - √2 * hs
  linear_combination ((1 + √2) * w) * e + w * hs
lemma X_small : w ^ 3 - 3 * w = -((1 + √2) * w) := by linear_combination w * w_sq
lemma Y_big : ((1 + √2) * w) ^ 4 - 4 * ((1 + √2) * w) ^ 2 = -2 := by
  have hs := s_sq
  have e : ((1 + √2) * w) ^ 2 = 2 + √2 := by linear_combination ((1 + √2) ^ 2) * w_sq - √2 * hs
  linear_combination (((1 + √2) * w) ^ 2 + (2 + √2) - 4) * e + hs
lemma Y_small : w ^ 4 - 4 * w ^ 2 = -2 := by linear_combination (w ^ 2 + (2 - √2) - 4) * w_sq + s_sq
lemma Z_big : ((1 + √2) * w) ^ 5 - 10 * ((1 + √2) * w) = 4 * w := by
  linear_combination ((1 + √2) * w) * Y_big + 4 * X_big
lemma Z_small : w ^ 5 - 10 * w = -(4 * ((1 + √2) * w)) := by linear_combination w * Y_small + 4 * X_small

lemma lineParam_mem {ε : ℝ} (hε : ε ≤ 1) : lineParam ∈ OpenBox (-3) 3 ε := by
  have h1 := s_gt
  have h2 := s_lt
  have hw := w_pos
  have hw2 := w_sq
  have w1 : 0.7 < w := by nlinarith
  have w2 : w < 0.8 := by nlinarith
  have hb1 : (1 + √2) * w < 3 := by nlinarith
  have hb2 : w < (1 + √2) * w := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [lineParam] <;> linarith

lemma tr_W : trefoil ((1 + √2) * w) = !₂[w, -2, 4 * w] := E3_ext X_big Y_big Z_big
lemma tr_w : trefoil w = !₂[-((1 + √2) * w), -2, -(4 * ((1 + √2) * w))] := E3_ext X_small Y_small Z_small
lemma tr_nW : trefoil (-((1 + √2) * w)) = !₂[-w, -2, -(4 * w)] :=
  E3_ext (by simp; linear_combination -X_big) (by simp; linear_combination Y_big) (by simp; linear_combination -Z_big)
lemma tr_nw : trefoil (-w) = !₂[(1 + √2) * w, -2, 4 * ((1 + √2) * w)] :=
  E3_ext (by simp; linear_combination -X_small) (by simp; linear_combination Y_small) (by simp; linear_combination -Z_small)

lemma lp0 : lineParam 0 = -((1 + √2) * w) := rfl
lemma lp1 : lineParam 1 = -w := rfl
lemma lp2 : lineParam 2 = w := rfl
lemma lp3 : lineParam 3 = (1 + √2) * w := rfl
lemma lp4 : lineParam 4 = √2 - 1 := rfl
lemma lp5 : lineParam 5 = 2 - √2 := rfl

lemma lineMap_lineParam : lineMap trefoil lineParam = 0 := by
  have hs := s_sq
  unfold lineMap
  rw [lp0, lp1, lp2, lp3, lp4, lp5, tr_W, tr_w, tr_nW, tr_nw]
  refine Prod.ext (E3_ext ?_ ?_ ?_) (E3_ext ?_ ?_ ?_)
  · simp; linear_combination (-w) * hs
  · simp; ring
  · simp; linear_combination (-4 * w) * hs
  · simp; linear_combination w * hs
  · simp; ring
  · simp; linear_combination (4 * w) * hs

/-- The only zero. -/
lemma lineMap_unique {ε : ℝ} {x : Fin 6 → ℝ} (hx : x ∈ OpenBox (-3) 3 ε) (h0 : lineMap trefoil x = 0) : x = lineParam := by
  obtain ⟨-, h2, h3, h4, -, -, h7, h8, h9, h10⟩ := hx
  have E1 : trefoil (x 0) = (1 - x 4) • trefoil (x 2) + x 4 • trefoil (x 3) := sub_eq_zero.1 (congrArg Prod.fst h0)
  have E2 : trefoil (x 3) = (1 - x 5) • trefoil (x 0) + x 5 • trefoil (x 1) := sub_eq_zero.1 (congrArg Prod.snd h0)
  have X1 := congrArg (fun p : E3 => p 0) E1
  have Y1 := congrArg (fun p : E3 => p 1) E1
  have Z1 := congrArg (fun p : E3 => p 2) E1
  have X2 := congrArg (fun p : E3 => p 0) E2
  have Y2 := congrArg (fun p : E3 => p 1) E2
  have Z2 := congrArg (fun p : E3 => p 2) E2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, trefoil_0, trefoil_1, trefoil_2] at X1 Y1 Z1 X2 Y2 Z2
  have hq := quartic_of_line h2 h3 h4 h8 h9 X1 Y1 Z1 X2 Y2 Z2
  have r0 := roots (hq (x 0) (by tauto))
  have r1 := roots (hq (x 1) (by tauto))
  have r2 := roots (hq (x 2) (by tauto))
  have r3 := roots (hq (x 3) (by tauto))
  have hw := w_pos
  have hs1 := s_gt
  have hs := s_sq
  have hW : w < (1 + √2) * w := by nlinarith
  have key : x 0 = -((1 + √2) * w) ∧ x 1 = -w ∧ x 2 = w ∧ x 3 = (1 + √2) * w := by
    generalize (1 + √2) * w = W at *
    rcases r0 with r0 | r0 | r0 | r0 <;> rcases r1 with r1 | r1 | r1 | r1 <;> (try (exfalso; linarith)) <;>
      rcases r2 with r2 | r2 | r2 | r2 <;> (try (exfalso; linarith)) <;>
      rcases r3 with r3 | r3 | r3 | r3 <;> (try (exfalso; linarith)) 
    exact ⟨r0, r1, r2, r3⟩
  obtain ⟨k0, k1, k2, k3⟩ := key
  rw [k0, k2, k3] at X1
  rw [k0, k1, k3] at X2
  have hb := X_big
  have hc := X_small
  have hne : (2 + √2) * w ≠ 0 := by positivity
  have k4 : x 4 = √2 - 1 := by
    have : x 4 - (√2 - 1) = 0 := mul_left_cancel₀ hne (by
      linear_combination (-1 : ℝ) * X1 - (1 + x 4) * hb - (1 - x 4) * hc - w * hs)
    linarith
  have k5 : x 5 = 2 - √2 := by
    have : x 5 - (2 - √2) = 0 := mul_left_cancel₀ hne (by
      linear_combination (-1 : ℝ) * X2 + (2 - x 5) * hb + x 5 * hc + w * hs)
    linarith
  funext i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5

/-! ### The line is nondegenerate -/

lemma line_nondegenerate (h : Fin 6 → ℝ)
    (H1 : h 0 • trefoil' (lineParam 0) - ((1 - lineParam 4) • h 2 • trefoil' (lineParam 2) - h 4 • trefoil (lineParam 2)
      + (lineParam 4 • h 3 • trefoil' (lineParam 3) + h 4 • trefoil (lineParam 3))) = 0)
    (H2 : h 3 • trefoil' (lineParam 3) - ((1 - lineParam 5) • h 0 • trefoil' (lineParam 0) - h 5 • trefoil (lineParam 0)
      + (lineParam 5 • h 1 • trefoil' (lineParam 1) + h 5 • trefoil (lineParam 1))) = 0) : h = 0 := by
  have hs := s_sq
  have hw := w_sq
  have hwp := w_pos
  have hs1 := s_gt
  have eW : ((1 + √2) * w) ^ 2 = 2 + √2 := by linear_combination ((1 + √2) ^ 2) * hw - √2 * hs
  have v_W : trefoil' ((1 + √2) * w) = !₂[3 + 3 * √2, (8 + 4 * √2) * w, 20 + 20 * √2] := E3_ext
    (by simp; linear_combination 3 * eW)
    (by simp; linear_combination (4 * ((1 + √2) * w)) * eW + 4 * w * hs)
    (by simp; linear_combination (5 * (((1 + √2) * w) ^ 2 + 2 + √2)) * eW + 5 * hs)
  have v_w : trefoil' w = !₂[3 - 3 * √2, -(4 * √2 * w), 20 - 20 * √2] := E3_ext
    (by simp; linear_combination 3 * hw) (by simp; linear_combination (4 * w) * hw)
    (by simp; linear_combination (5 * (w ^ 2 + 2 - √2)) * hw + 5 * hs)
  have v_nW : trefoil' (-((1 + √2) * w)) = !₂[3 + 3 * √2, -((8 + 4 * √2) * w), 20 + 20 * √2] := E3_ext
    (by simp; linear_combination 3 * eW)
    (by simp; linear_combination (-(4 * ((1 + √2) * w))) * eW - 4 * w * hs)
    (by simp; linear_combination (5 * (((1 + √2) * w) ^ 2 + 2 + √2)) * eW + 5 * hs)
  have v_nw : trefoil' (-w) = !₂[3 - 3 * √2, 4 * √2 * w, 20 - 20 * √2] := E3_ext
    (by simp; linear_combination 3 * hw) (by simp; linear_combination (-(4 * w)) * hw)
    (by simp; linear_combination (5 * (w ^ 2 + 2 - √2)) * hw + 5 * hs)
  rw [lp0, lp2, lp3, lp4, tr_W, tr_w, v_W, v_w, v_nW] at H1
  rw [lp0, lp1, lp3, lp5, tr_nW, tr_nw, v_W, v_nW, v_nw] at H2
  have X1 := congrArg (fun p : E3 => p 0) H1
  have Y1 := congrArg (fun p : E3 => p 1) H1
  have Z1 := congrArg (fun p : E3 => p 2) H1
  have X2 := congrArg (fun p : E3 => p 0) H2
  have Y2 := congrArg (fun p : E3 => p 1) H2
  have Z2 := congrArg (fun p : E3 => p 2) H2
  simp at X1 Y1 Z1 X2 Y2 Z2
  have eY1 : -(√2 + 2) * h 0 + (2 * √2 - 2) * h 2 - √2 * h 3 = 0 :=
    mul_left_cancel₀ (show 4 * w ≠ 0 by positivity) (by linear_combination Y1 + 4 * w * (h 2 + h 3) * hs)
  have eW1 : (1 + √2) * h 0 - (4 - 3 * √2) * h 2 - h 3 = 0 :=
    mul_left_cancel₀ (show (8 : ℝ) ≠ 0 by norm_num) (by linear_combination Z1 - 4 * X1 + 8 * (h 2 + h 3) * hs)
  have eY2 : (√2 + 2) * h 3 + √2 * h 0 - (2 * √2 - 2) * h 1 = 0 :=
    mul_left_cancel₀ (show 4 * w ≠ 0 by positivity) (by linear_combination Y2 - 4 * w * (h 0 + h 1) * hs)
  have eW2 : (1 + √2) * h 3 - h 0 - (4 - 3 * √2) * h 1 = 0 :=
    mul_left_cancel₀ (show (8 : ℝ) ≠ 0 by norm_num) (by linear_combination Z2 - 4 * X2 + 8 * (h 0 + h 1) * hs)
  have k1 : (2 + √2) * h 0 - (2 - √2) * h 3 = 0 := by
    linear_combination eW1 + ((√2 - 2) / 2) * eY1 + (h 0 / 2 - h 2 + h 3 / 2) * hs
  have k2 : (2 + √2) * h 3 - (2 - √2) * h 0 = 0 := by
    linear_combination eW2 - ((√2 - 2) / 2) * eY2 + (h 3 / 2 + h 0 / 2 - h 1) * hs
  have k3 : h 0 + h 3 = 0 :=
    mul_left_cancel₀ (show 2 * √2 ≠ 0 by positivity) (by linear_combination k1 + k2)
  have k4 : h 0 - h 3 = 0 := by linear_combination (k1 - k2) / 4
  have z0 : h 0 = 0 := by linarith
  have z3 : h 3 = 0 := by linarith
  have hs2 : 2 * √2 - 2 ≠ 0 := by linarith
  have z2 : h 2 = 0 := mul_left_cancel₀ hs2 (by linear_combination eY1 + (√2 + 2) * z0 + √2 * z3)
  have z1 : h 1 = 0 := mul_left_cancel₀ hs2 (by linear_combination -eY2 + (√2 + 2) * z3 + √2 * z0)
  rw [z0, z2, z3] at X1
  rw [z0, z1, z3] at X2
  have hne : (2 + √2) * w ≠ 0 := by positivity
  have z4 : h 4 = 0 := mul_left_cancel₀ hne (by linear_combination -X1)
  have z5 : h 5 = 0 := mul_left_cancel₀ hne (by linear_combination -X2)
  funext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5

theorem trefoil_uniqueLine : UniqueLine trefoil trefoil' lineParam :=
  ⟨hasDerivAt_trefoil, lineParam_mem le_rfl, lineMap_lineParam, fun _ hx h0 => lineMap_unique hx h0, line_nondegenerate⟩

/-! ### Trefoil arcs -/

/-- `g` on `[a, b]` is a trefoil arc (left- or right-handed): it is deformable from the standard trefoil arc, without crossing itself and
with exposed ends throughout. -/
def TrefoilArc (a b : ℝ) (g : ℝ → E3) : Prop := DeformsFrom trefoil a b g

/-- The standard trefoil arc is one. -/
theorem trefoil_is_trefoilArc : TrefoilArc (-3) 3 trefoil :=
  deformsFrom_self hasDerivAt_trefoil continuous_trefoil' trefoil'_ne_zero trefoil_exposed

/-- **Every trefoil arc meets a line in four points in the order 3, 1, 4, 2.** -/
theorem TrefoilArc.fourPointLine {a b : ℝ} {g : ℝ → E3} (h : TrefoilArc a b g) : FourPointLine a b g :=
  DeformsFrom.fourPointLine trefoil_uniqueLine h

/-- **Trefoil cones.** A tube of width `k * s` that respects the bend and no-overlap rules and is tied in a trefoil has `k < 0.17903`,
that is, opening angle `2 * arcsin (k / 2)` below 10.28°, whatever its length. -/
theorem trefoil_cone_k_lt {k a b : ℝ} {g T : ℝ → E3} (h : ConeTube k a b g T) (hg : TrefoilArc a b g) : k < 0.17903 :=
  h.k_lt hg.fourPointLine

/-- **Solid trefoil cones.** A solid cone (disjoint flat discs of diameter `k * s`, rounded ends) tied in a trefoil has `k < 0.19879`, that is, opening
angle `2 * arctan (k / 2)` below 11.36°, whatever its length. -/
theorem trefoil_solid_cone_k_lt {k a b : ℝ} {g T : ℝ → E3} (h : SolidConeTube k a b g T) (hg : TrefoilArc a b g) : k < 0.19879 :=
  h.k_lt hg.fourPointLine

/-- The arm of the text (`k ≥ 0.1743`, thick end at most 8.96 times the thin one) cannot be tied in a trefoil. -/
theorem trefoil_ten_degree_arm {k a b : ℝ} {g T : ℝ → E3} (h : ConeTube k a b g T) (hk : 0.1743 ≤ k) (hab : b ≤ 8.96 * a) :
    ¬ TrefoilArc a b g := fun hg => h.ten_degree_arm hk hab hg.fourPointLine

/-- **Trefoil ropes.** A rope of width 1 tied in a trefoil with exposed ends has length at least `3π + 1`. -/
theorem trefoil_rope_length {a b : ℝ} {g T : ℝ → E3} (h : Rope a b g T) (hg : TrefoilArc a b g) : 3 * π + 1 ≤ b - a :=
  h.length_ge hg.fourPointLine

end KnottedCone
