/-
The figure-eight arc `t ↦ (t³ - 3t, t⁵ - 5t³ + 4t, t⁷ - 42t)`, `-3 ≤ t ≤ 3` (Shastri's polynomial figure-eight). Four collinear points on it always
have times among the five roots of `t (2t⁴ - 9t² + 5)`, and only one choice of four is met in the order 3, 1, 4, 2.
-/
import Mathlib
import KnottedCones.Brouwer
import KnottedCones.Geometry
import KnottedCones.Persistence
import KnottedCones.Trefoil

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace KnottedCone

/-- The standard figure-eight arc. -/
noncomputable def fig8 (t : ℝ) : E3 := !₂[t ^ 3 - 3 * t, t ^ 5 - 5 * t ^ 3 + 4 * t, t ^ 7 - 42 * t]

/-- Its velocity. -/
noncomputable def fig8' (t : ℝ) : E3 := !₂[3 * t ^ 2 - 3, 5 * t ^ 4 - 15 * t ^ 2 + 4, 7 * t ^ 6 - 42]

@[simp] lemma fig8_0 (t : ℝ) : fig8 t 0 = t ^ 3 - 3 * t := rfl
@[simp] lemma fig8_1 (t : ℝ) : fig8 t 1 = t ^ 5 - 5 * t ^ 3 + 4 * t := rfl
@[simp] lemma fig8_2 (t : ℝ) : fig8 t 2 = t ^ 7 - 42 * t := rfl
@[simp] lemma fig8'_0 (t : ℝ) : fig8' t 0 = 3 * t ^ 2 - 3 := rfl
@[simp] lemma fig8'_1 (t : ℝ) : fig8' t 1 = 5 * t ^ 4 - 15 * t ^ 2 + 4 := rfl
@[simp] lemma fig8'_2 (t : ℝ) : fig8' t 2 = 7 * t ^ 6 - 42 := rfl

lemma hasDerivAt_fig8 (t : ℝ) : HasDerivAt fig8 (fig8' t) t := by
  have h0 : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t) (3 * t ^ 2 - 3) t := by
    exact ((hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_id' t).const_mul 3)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => t ^ 5 - 5 * t ^ 3 + 4 * t) (5 * t ^ 4 - 15 * t ^ 2 + 4) t := by
    exact (((hasDerivAt_pow 5 t).fun_sub ((hasDerivAt_pow 3 t).const_mul 5)).fun_add
      ((hasDerivAt_id' t).const_mul 4)).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 7 - 42 * t) (7 * t ^ 6 - 42) t := by
    exact ((hasDerivAt_pow 7 t).fun_sub ((hasDerivAt_id' t).const_mul 42)).congr_deriv (by norm_num)
  have h : HasDerivAt (fun t : ℝ => (![t ^ 3 - 3 * t, t ^ 5 - 5 * t ^ 3 + 4 * t, t ^ 7 - 42 * t] : Fin 3 → ℝ))
      ![3 * t ^ 2 - 3, 5 * t ^ 4 - 15 * t ^ 2 + 4, 7 * t ^ 6 - 42] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h

lemma continuous_fig8' : Continuous fig8' := by
  have h : Continuous (fun t : ℝ => (![3 * t ^ 2 - 3, 5 * t ^ 4 - 15 * t ^ 2 + 4, 7 * t ^ 6 - 42] : Fin 3 → ℝ)) := by
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h

lemma fig8'_ne_zero (t : ℝ) : fig8' t ≠ 0 := by
  intro h
  have h0 : 3 * t ^ 2 - 3 = 0 := by simpa using congrArg (fun p : E3 => p 0) h
  have h1 : 5 * t ^ 4 - 15 * t ^ 2 + 4 = 0 := by simpa using congrArg (fun p : E3 => p 1) h
  have e : t ^ 2 = 1 := by linarith
  have e4 : t ^ 4 = 1 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, e]; norm_num
  rw [e, e4] at h1; norm_num at h1

lemma fig8_injective : Function.Injective fig8 := by
  intro t u h
  have h0 : t ^ 3 - 3 * t = u ^ 3 - 3 * u := congrArg (fun p : E3 => p 0) h
  have h1 : t ^ 5 - 5 * t ^ 3 + 4 * t = u ^ 5 - 5 * u ^ 3 + 4 * u := congrArg (fun p : E3 => p 1) h
  have h2 : t ^ 7 - 42 * t = u ^ 7 - 42 * u := congrArg (fun p : E3 => p 2) h
  by_contra hne
  have hd : t - u ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨m, hm⟩ : ∃ m, m = t * u := ⟨_, rfl⟩
  have k0 : t ^ 2 + u ^ 2 - (3 - m) = 0 := mul_left_cancel₀ hd (by rw [hm]; linear_combination h0)
  have k1 : (m + 1) * (m + 2) = 0 := by
    have k : t ^ 4 + t ^ 3 * u + t ^ 2 * u ^ 2 + t * u ^ 3 + u ^ 4 - 5 * (t ^ 2 + t * u + u ^ 2) + 4 = 0 :=
      mul_left_cancel₀ hd (by linear_combination h1)
    have e : t ^ 4 + t ^ 3 * u + t ^ 2 * u ^ 2 + t * u ^ 3 + u ^ 4 - 5 * (t ^ 2 + t * u + u ^ 2) + 4
        = (t ^ 2 + u ^ 2) ^ 2 - m ^ 2 + m * (t ^ 2 + u ^ 2) - 5 * (t ^ 2 + u ^ 2 + m) + 4 := by rw [hm]; ring
    rw [e, show t ^ 2 + u ^ 2 = 3 - m by linarith] at k
    linear_combination -k
  have k2 : (3 - m) ^ 3 + m * (3 - m) ^ 2 - 2 * m ^ 2 * (3 - m) - m ^ 3 - 42 = 0 := by
    have k : t ^ 6 + t ^ 5 * u + t ^ 4 * u ^ 2 + t ^ 3 * u ^ 3 + t ^ 2 * u ^ 4 + t * u ^ 5 + u ^ 6 - 42 = 0 :=
      mul_left_cancel₀ hd (by linear_combination h2)
    have e : t ^ 6 + t ^ 5 * u + t ^ 4 * u ^ 2 + t ^ 3 * u ^ 3 + t ^ 2 * u ^ 4 + t * u ^ 5 + u ^ 6 - 42
        = (t ^ 2 + u ^ 2) ^ 3 + m * (t ^ 2 + u ^ 2) ^ 2 - 2 * m ^ 2 * (t ^ 2 + u ^ 2) - m ^ 3 - 42 := by rw [hm]; ring
    rw [e, show t ^ 2 + u ^ 2 = 3 - m by linarith] at k
    exact k
  rcases mul_eq_zero.1 k1 with h | h
  · rw [show m = -1 by linarith] at k2; norm_num at k2
  · rw [show m = -2 by linarith] at k2; norm_num at k2

lemma fig8_exposed : ExposedArc (-3) 3 fig8 := by
  have hz : ∀ u ∈ Icc (-3 : ℝ) 3, u ≠ 3 → u ^ 7 - 42 * u < 2061 := by
    intro u hu hne
    have h3 : u < 3 := lt_of_le_of_ne hu.2 hne
    have h9 : u ^ 2 ≤ 9 := by nlinarith [hu.1, hu.2]
    have h6 : u ^ 6 ≤ 729 := by
      calc u ^ 6 = (u ^ 2) ^ 3 := by ring
        _ ≤ 9 ^ 3 := pow_le_pow_left₀ (sq_nonneg u) h9 3
        _ = 729 := by norm_num
    have h6' : 0 ≤ u ^ 6 := by positivity
    rcases le_or_gt u 0 with h | h
    · have : u ^ 7 ≤ 0 := by rw [show u ^ 7 = u ^ 6 * u by ring]; exact mul_nonpos_of_nonneg_of_nonpos h6' h
      linarith [hu.1]
    · have : u ^ 7 ≤ 729 * u := by rw [show u ^ 7 = u ^ 6 * u by ring]; exact mul_le_mul_of_nonneg_right h6 h.le
      linarith
  have hz' : ∀ u ∈ Icc (-3 : ℝ) 3, u ≠ -3 → -2061 < u ^ 7 - 42 * u := by
    intro u hu hne
    have h := hz (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ fun h => hne (by linarith)
    have e : (-u) ^ 7 - 42 * (-u) = -(u ^ 7 - 42 * u) := by ring
    rw [e] at h; linarith
  refine ⟨fig8_injective.injOn, fun u hu v hv h => ?_, fun u hu v hv h => ?_⟩
  · obtain ⟨c, c0, c1, hc⟩ := exists_weight_of_sbtw h
    have hZ : (-3 : ℝ) ^ 7 - 42 * (-3) = (1 - c) * (u ^ 7 - 42 * u) + c * (v ^ 7 - 42 * v) := by
      simpa using congrArg (fun p : E3 => p 2) hc
    have h1 := hz' u hu fun e => h.2.1 (by rw [e])
    have h2 := hz' v hv fun e => h.2.2 (by rw [e])
    norm_num at hZ
    nlinarith [mul_pos (sub_pos.2 c1) (sub_pos.2 h1), mul_pos c0 (sub_pos.2 h2)]
  · obtain ⟨c, c0, c1, hc⟩ := exists_weight_of_sbtw h
    have hZ : (3 : ℝ) ^ 7 - 42 * 3 = (1 - c) * (u ^ 7 - 42 * u) + c * (v ^ 7 - 42 * v) := by
      simpa using congrArg (fun p : E3 => p 2) hc
    have h1 := hz u hu fun e => h.2.1 (by rw [e])
    have h2 := hz v hv fun e => h.2.2 (by rw [e])
    norm_num at hZ
    nlinarith [mul_pos (sub_pos.2 c1) (sub_pos.2 h1), mul_pos c0 (sub_pos.2 h2)]

/-! ### Only one line in the order 3, 1, 4, 2 -/

/-- Four collinear points of the figure-eight have times among the roots of `t (2t⁴ - 9t² + 5)`. -/
lemma fig8_quintic_of_line {p q r s l u : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s) (l1 : l < 1) (u0 : 0 < u)
    (X1 : p ^ 3 - 3 * p = (1 - l) * (r ^ 3 - 3 * r) + l * (s ^ 3 - 3 * s))
    (Y1 : p ^ 5 - 5 * p ^ 3 + 4 * p = (1 - l) * (r ^ 5 - 5 * r ^ 3 + 4 * r) + l * (s ^ 5 - 5 * s ^ 3 + 4 * s))
    (Z1 : p ^ 7 - 42 * p = (1 - l) * (r ^ 7 - 42 * r) + l * (s ^ 7 - 42 * s))
    (X2 : s ^ 3 - 3 * s = (1 - u) * (p ^ 3 - 3 * p) + u * (q ^ 3 - 3 * q))
    (Y2 : s ^ 5 - 5 * s ^ 3 + 4 * s = (1 - u) * (p ^ 5 - 5 * p ^ 3 + 4 * p) + u * (q ^ 5 - 5 * q ^ 3 + 4 * q))
    (Z2 : s ^ 7 - 42 * s = (1 - u) * (p ^ 7 - 42 * p) + u * (q ^ 7 - 42 * q)) :
    ∀ t, t = p ∨ t = q ∨ t = r ∨ t = s → t * (2 * t ^ 4 - 9 * t ^ 2 + 5) = 0 := by
  have hl : 1 - l ≠ 0 := by linarith
  have hu : u ≠ 0 := u0.ne'
  have hX : p ^ 3 - 3 * p - (s ^ 3 - 3 * s) ≠ 0 := by
    intro h
    have hr : r ^ 3 - 3 * r - (p ^ 3 - 3 * p) = 0 := mul_left_cancel₀ hl (by linear_combination (-1 : ℝ) * X1 + l * h)
    have hq : q ^ 3 - 3 * q - (p ^ 3 - 3 * p) = 0 := mul_left_cancel₀ hu (by linear_combination (-1 : ℝ) * X2 - h)
    have := (cubic_zero (c₃ := 1) (c₂ := 0) (c₁ := -3) (c₀ := -(p ^ 3 - 3 * p)) hpq hqr hrs (by ring)
      (by linear_combination hq) (by linear_combination hr) (by linear_combination -h)).1
    exact one_ne_zero this
  obtain ⟨α, hα⟩ : ∃ α, p ^ 5 - 5 * p ^ 3 + 4 * p - (s ^ 5 - 5 * s ^ 3 + 4 * s) + α * (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)) = 0 :=
    ⟨-(p ^ 5 - 5 * p ^ 3 + 4 * p - (s ^ 5 - 5 * s ^ 3 + 4 * s)) / (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)),
      by rw [div_mul_cancel₀ _ hX]; ring⟩
  obtain ⟨β, hβ⟩ : ∃ β, p ^ 7 - 42 * p - (s ^ 7 - 42 * s) + β * (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)) = 0 :=
    ⟨-(p ^ 7 - 42 * p - (s ^ 7 - 42 * s)) / (p ^ 3 - 3 * p - (s ^ 3 - 3 * s)), by rw [div_mul_cancel₀ _ hX]; ring⟩
  obtain ⟨δ, qp⟩ : ∃ δ, p ^ 5 - 5 * p ^ 3 + 4 * p + α * (p ^ 3 - 3 * p) + δ = 0 :=
    ⟨-(p ^ 5 - 5 * p ^ 3 + 4 * p + α * (p ^ 3 - 3 * p)), by ring⟩
  obtain ⟨γ, rp⟩ : ∃ γ, p ^ 7 - 42 * p + β * (p ^ 3 - 3 * p) + γ = 0 := ⟨-(p ^ 7 - 42 * p + β * (p ^ 3 - 3 * p)), by ring⟩
  have qs : s ^ 5 - 5 * s ^ 3 + 4 * s + α * (s ^ 3 - 3 * s) + δ = 0 := by linear_combination qp - hα
  have rs : s ^ 7 - 42 * s + β * (s ^ 3 - 3 * s) + γ = 0 := by linear_combination rp - hβ
  have qr : r ^ 5 - 5 * r ^ 3 + 4 * r + α * (r ^ 3 - 3 * r) + δ = 0 :=
    mul_left_cancel₀ hl (by linear_combination qp - l * qs - Y1 - α * X1)
  have rr : r ^ 7 - 42 * r + β * (r ^ 3 - 3 * r) + γ = 0 :=
    mul_left_cancel₀ hl (by linear_combination rp - l * rs - Z1 - β * X1)
  have qq : q ^ 5 - 5 * q ^ 3 + 4 * q + α * (q ^ 3 - 3 * q) + δ = 0 :=
    mul_left_cancel₀ hu (by linear_combination qs - (1 - u) * qp - Y2 - α * X2)
  have rq : q ^ 7 - 42 * q + β * (q ^ 3 - 3 * q) + γ = 0 :=
    mul_left_cancel₀ hu (by linear_combination rs - (1 - u) * rp - Z2 - β * X2)
  obtain ⟨k3, k2, k1, k0⟩ := cubic_zero (c₃ := β - 4 + 3 * α + (5 - α) ^ 2) (c₂ := -δ)
    (c₁ := -42 - 3 * β - (5 - α) * (4 - 3 * α)) (c₀ := γ - (5 - α) * δ)
    hpq hqr hrs (by linear_combination rp - (p ^ 2 + 5 - α) * qp) (by linear_combination rq - (q ^ 2 + 5 - α) * qq)
    (by linear_combination rr - (r ^ 2 + 5 - α) * qr) (by linear_combination rs - (s ^ 2 + 5 - α) * qs)
  have d0 : δ = 0 := by linarith
  subst d0
  have a0 : α = 1 / 2 := by linear_combination (-1 / 2 : ℝ) * k1 - (3 / 2 : ℝ) * k3
  subst a0
  rintro t (rfl | rfl | rfl | rfl)
  · linear_combination 2 * qp
  · linear_combination 2 * qq
  · linear_combination 2 * qr
  · linear_combination 2 * qs

/-- The smaller and the larger positive root of `2t⁴ - 9t² + 5`. -/
noncomputable def P : ℝ := √((9 - √41) / 4)
noncomputable def Q : ℝ := √((9 + √41) / 4)

lemma s41_sq : (√41 : ℝ) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
lemma s41_gt : 6.4 < (√41 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma s41_lt : (√41 : ℝ) < 6.41 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
lemma P_sq : P ^ 2 = (9 - √41) / 4 := Real.sq_sqrt (by linarith [s41_lt])
lemma Q_sq : Q ^ 2 = (9 + √41) / 4 := Real.sq_sqrt (by linarith [s41_gt])
lemma P_gt : 0.8 < P := Real.lt_sqrt_of_sq_lt (by norm_num; linarith [s41_lt])
lemma P_lt : P < 0.81 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith [s41_gt])
lemma Q_gt : 1.96 < Q := Real.lt_sqrt_of_sq_lt (by norm_num; linarith [s41_gt])
lemma Q_lt : Q < 1.97 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num; linarith [s41_lt])
lemma P_root : 2 * P ^ 4 - 9 * P ^ 2 + 5 = 0 := by
  linear_combination (2 * P ^ 2 - (9 + √41) / 2) * P_sq + s41_sq / 8
lemma Q_root : 2 * Q ^ 4 - 9 * Q ^ 2 + 5 = 0 := by
  linear_combination (2 * Q ^ 2 - (9 - √41) / 2) * Q_sq + s41_sq / 8

lemma fig8_roots {t : ℝ} (h : t * (2 * t ^ 4 - 9 * t ^ 2 + 5) = 0) : t = -Q ∨ t = -P ∨ t = 0 ∨ t = P ∨ t = Q := by
  rcases mul_eq_zero.1 h with h | h
  · tauto
  · have h1 : ((t + Q) * (t - Q)) * ((t + P) * (t - P)) = 0 := by
      have e : (t + Q) * (t - Q) = t ^ 2 - (9 + √41) / 4 := by linear_combination -Q_sq
      have e' : (t + P) * (t - P) = t ^ 2 - (9 - √41) / 4 := by linear_combination -P_sq
      rw [e, e']; linear_combination h / 2 - s41_sq / 16
    rcases mul_eq_zero.1 h1 with h2 | h2 <;> rcases mul_eq_zero.1 h2 with h3 | h3
    · left; linarith
    · right; right; right; right; linarith
    · right; left; linarith
    · right; right; right; left; linarith

/-- First coordinates on the line. -/
noncomputable def xP : ℝ := P ^ 3 - 3 * P
noncomputable def xQ : ℝ := Q ^ 3 - 3 * Q

lemma xP_bd : -1.91 < xP ∧ xP < -1.85 := by
  have e : xP = P * (P ^ 2 - 3) := by unfold xP; ring
  have h1 := P_gt
  have h2 := P_lt
  have h3 := s41_gt
  have h4 := s41_lt
  rw [e, P_sq]
  constructor <;> nlinarith
lemma xQ_bd : 1.6 < xQ ∧ xQ < 1.7 := by
  have e : xQ = Q * (Q ^ 2 - 3) := by unfold xQ; ring
  have h1 := Q_gt
  have h2 := Q_lt
  have h3 := s41_gt
  have h4 := s41_lt
  rw [e, Q_sq]
  constructor <;> nlinarith

/-- On the special times the curve runs in the line spanned by `(1, -1/2, 71/4)`. -/
lemma fig8_on_line {t : ℝ} (h : 2 * t ^ 4 - 9 * t ^ 2 + 5 = 0) :
    fig8 t = !₂[t ^ 3 - 3 * t, -(t ^ 3 - 3 * t) / 2, 71 / 4 * (t ^ 3 - 3 * t)] :=
  E3_ext (by simp) (by simp; linear_combination (t / 2) * h) (by simp; linear_combination (t ^ 3 / 2 + 9 / 4 * t) * h)

lemma f_P : fig8 P = !₂[xP, -xP / 2, 71 / 4 * xP] := fig8_on_line P_root
lemma f_Q : fig8 Q = !₂[xQ, -xQ / 2, 71 / 4 * xQ] := fig8_on_line Q_root
lemma f_nP : fig8 (-P) = !₂[-xP, xP / 2, -(71 / 4 * xP)] := by
  rw [fig8_on_line (t := -P) (by linear_combination P_root)]
  exact E3_ext (by simp [xP]; ring) (by simp [xP]; ring) (by simp [xP]; ring)
lemma f_nQ : fig8 (-Q) = !₂[-xQ, xQ / 2, -(71 / 4 * xQ)] := by
  rw [fig8_on_line (t := -Q) (by linear_combination Q_root)]
  exact E3_ext (by simp [xQ]; ring) (by simp [xQ]; ring) (by simp [xQ]; ring)

/-- The weights of the only line. -/
noncomputable def lam8 : ℝ := (-xQ - xP) / (xQ - xP)
noncomputable def mu8 : ℝ := 2 * xQ / (xQ - xP)

lemma hdiff : xQ - xP ≠ 0 := by linarith [xP_bd.2, xQ_bd.1]
lemma lam8_eq : lam8 * (xQ - xP) = -xQ - xP := div_mul_cancel₀ _ hdiff
lemma mu8_eq : mu8 * (xQ - xP) = 2 * xQ := div_mul_cancel₀ _ hdiff
lemma lam8_bd : 0 < lam8 ∧ lam8 < 1 := by
  have h1 := xP_bd
  have h2 := xQ_bd
  have h3 : 0 < xQ - xP := by linarith [h1.2, h2.1]
  exact ⟨div_pos (by linarith [h1.2, h2.2]) h3, (div_lt_one h3).2 (by linarith [h2.1])⟩
lemma mu8_bd : 0 < mu8 ∧ mu8 < 1 := by
  have h1 := xP_bd
  have h2 := xQ_bd
  have h3 : 0 < xQ - xP := by linarith [h1.2, h2.1]
  exact ⟨div_pos (by linarith [h2.1]) h3, (div_lt_one h3).2 (by linarith [h1.2, h2.2])⟩

noncomputable def lineParam8 : Fin 6 → ℝ := ![-Q, -P, P, Q, lam8, mu8]

lemma q0 : lineParam8 0 = -Q := rfl
lemma q1 : lineParam8 1 = -P := rfl
lemma q2 : lineParam8 2 = P := rfl
lemma q3 : lineParam8 3 = Q := rfl
lemma q4 : lineParam8 4 = lam8 := rfl
lemma q5 : lineParam8 5 = mu8 := rfl

lemma lineParam8_mem : lineParam8 ∈ OpenBox (-3) 3 1 := by
  have h1 := P_gt
  have h2 := P_lt
  have h3 := Q_gt
  have h4 := Q_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, lam8_bd.1, lam8_bd.2, mu8_bd.1, mu8_bd.2⟩ <;> simp [lineParam8] <;> linarith

lemma lineMap_lineParam8 : lineMap fig8 lineParam8 = 0 := by
  have hl := lam8_eq
  have hm := mu8_eq
  unfold lineMap
  rw [q0, q1, q2, q3, q4, q5, f_P, f_Q, f_nP, f_nQ]
  refine Prod.ext (E3_ext ?_ ?_ ?_) (E3_ext ?_ ?_ ?_)
  · simp; linear_combination -hl
  · simp; linear_combination hl / 2
  · simp; linear_combination (-71 / 4 : ℝ) * hl
  · simp; linear_combination -hm
  · simp; linear_combination hm / 2
  · simp; linear_combination (-71 / 4 : ℝ) * hm

/-- Four increasing times among the five roots: one of them is left out. -/
lemma four_of_five {a b c d : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (ha : a = -Q ∨ a = -P ∨ a = 0 ∨ a = P ∨ a = Q) (hb : b = -Q ∨ b = -P ∨ b = 0 ∨ b = P ∨ b = Q)
    (hc : c = -Q ∨ c = -P ∨ c = 0 ∨ c = P ∨ c = Q) (hd : d = -Q ∨ d = -P ∨ d = 0 ∨ d = P ∨ d = Q) :
    (a = -Q ∧ b = -P ∧ c = P ∧ d = Q) ∨ (a = -Q ∧ b = -P ∧ c = 0 ∧ d = P) ∨ (a = -Q ∧ b = -P ∧ c = 0 ∧ d = Q) ∨
      (a = -Q ∧ b = 0 ∧ c = P ∧ d = Q) ∨ (a = -P ∧ b = 0 ∧ c = P ∧ d = Q) := by
  have p0 : 0 < P := by linarith [P_gt]
  have p1 : P < Q := by linarith [P_lt, Q_gt]
  have hb' : b = -P ∨ b = 0 := by
    rcases hb with h | h | h | h | h
    · exfalso; rcases ha with k | k | k | k | k <;> linarith
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rcases hc with k | k | k | k | k <;> first | linarith | (rcases hd with m | m | m | m | m <;> linarith)
    · exfalso; rcases hc with k | k | k | k | k <;> linarith
  have hc' : c = 0 ∨ c = P := by
    rcases hc with h | h | h | h | h
    · exfalso; rcases hb' with k | k <;> linarith
    · exfalso; rcases hb' with k | k <;> linarith
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rcases hd with k | k | k | k | k <;> linarith
  have ha' : a = -Q ∨ a = -P := by
    rcases ha with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals exfalso; rcases hb' with k | k <;> linarith
  have hd' : d = P ∨ d = Q := by
    rcases hd with h | h | h | h | h
    pick_goal 4
    · exact Or.inl h
    pick_goal 4
    · exact Or.inr h
    all_goals exfalso; rcases hc' with k | k <;> linarith
  rcases ha' with e0 | e0 <;> rcases hb' with e1 | e1 <;> rcases hc' with e2 | e2 <;> rcases hd' with e3 | e3 <;>
    first | (exfalso; linarith) | simp only [e0, e1, e2, e3, true_and, and_true, true_or, or_true]

lemma lineMap_unique8 {x : Fin 6 → ℝ} (hx : x ∈ OpenBox (-3) 3 0) (h0 : lineMap fig8 x = 0) : x = lineParam8 := by
  obtain ⟨-, h2, h3, h4, -, -, h7, h8, h9, h10⟩ := hx
  have E1 : fig8 (x 0) = (1 - x 4) • fig8 (x 2) + x 4 • fig8 (x 3) := sub_eq_zero.1 (congrArg Prod.fst h0)
  have E2 : fig8 (x 3) = (1 - x 5) • fig8 (x 0) + x 5 • fig8 (x 1) := sub_eq_zero.1 (congrArg Prod.snd h0)
  have X1 := congrArg (fun p : E3 => p 0) E1
  have Y1 := congrArg (fun p : E3 => p 1) E1
  have Z1 := congrArg (fun p : E3 => p 2) E1
  have X2 := congrArg (fun p : E3 => p 0) E2
  have Y2 := congrArg (fun p : E3 => p 1) E2
  have Z2 := congrArg (fun p : E3 => p 2) E2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fig8_0, fig8_1, fig8_2] at X1 Y1 Z1 X2 Y2 Z2
  have hq := fig8_quintic_of_line h2 h3 h4 h8 h9 X1 Y1 Z1 X2 Y2 Z2
  have r0 := fig8_roots (hq (x 0) (by tauto))
  have r1 := fig8_roots (hq (x 1) (by tauto))
  have r2 := fig8_roots (hq (x 2) (by tauto))
  have r3 := fig8_roots (hq (x 3) (by tauto))
  have p1 := P_gt
  have p2 := P_lt
  have p3 := Q_gt
  have hP := xP_bd
  have hQ := xQ_bd
  have eP : P ^ 3 - 3 * P = xP := rfl
  have eQ : Q ^ 3 - 3 * Q = xQ := rfl
  have nP : (-P) ^ 3 - 3 * (-P) = -xP := by unfold xP; ring
  have nQ : (-Q) ^ 3 - 3 * (-Q) = -xQ := by unfold xQ; ring
  have zz : (0 : ℝ) ^ 3 - 3 * 0 = 0 := by norm_num
  have key : (x 0 = -Q ∧ x 1 = -P ∧ x 2 = P ∧ x 3 = Q) := by
    rcases four_of_five h2 h3 h4 r0 r1 r2 r3 with h | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
    · exact h
    · exfalso
      rw [e0, e1, e3, eP, nP, nQ] at X2
      have a1 := mul_pos (sub_pos.2 h10) (show 0 < -xQ - xP by linarith [hP.2, hQ.2])
      have a2 := mul_pos h9 (show 0 < -xP by linarith [hP.2])
      linarith
    · exfalso
      rw [e0, e2, e3, eQ, nQ, zz] at X1
      have a1 := mul_pos h7 (show 0 < xQ by linarith [hQ.1])
      linarith [hQ.1]
    · exfalso
      rw [e0, e1, e3, eQ, nQ, zz] at X2
      have a1 := mul_pos (sub_pos.2 h10) (show 0 < xQ by linarith [hQ.1])
      linarith [hQ.1]
    · exfalso
      rw [e0, e2, e3, eP, eQ, nP] at X1
      have a1 := mul_pos (sub_pos.2 h8) (show 0 < -xP by linarith [hP.2])
      have a2 := mul_pos h7 (show 0 < -xP - xQ by linarith [hP.2, hQ.2])
      linarith [hP.2]
  obtain ⟨k0, k1, k2, k3⟩ := key
  rw [k0, k2, k3, eP, eQ, nQ] at X1
  rw [k0, k1, k3, nP, eQ, nQ] at X2
  have k4 : x 4 = lam8 := by
    have : x 4 - lam8 = 0 := mul_left_cancel₀ hdiff (by linear_combination -X1 - lam8_eq)
    linarith
  have k5 : x 5 = mu8 := by
    have : x 5 - mu8 = 0 := mul_left_cancel₀ hdiff (by linear_combination -X2 - mu8_eq)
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

lemma line_nondegenerate8 (h : Fin 6 → ℝ)
    (H1 : h 0 • fig8' (lineParam8 0) - ((1 - lineParam8 4) • h 2 • fig8' (lineParam8 2) - h 4 • fig8 (lineParam8 2)
      + (lineParam8 4 • h 3 • fig8' (lineParam8 3) + h 4 • fig8 (lineParam8 3))) = 0)
    (H2 : h 3 • fig8' (lineParam8 3) - ((1 - lineParam8 5) • h 0 • fig8' (lineParam8 0) - h 5 • fig8 (lineParam8 0)
      + (lineParam8 5 • h 1 • fig8' (lineParam8 1) + h 5 • fig8 (lineParam8 1))) = 0) : h = 0 := by
  have rP := P_root
  have rQ := Q_root
  have l1 := lam8_bd
  have m1 := mu8_bd
  have vel : ∀ t : ℝ, 2 * t ^ 4 - 9 * t ^ 2 + 5 = 0 → fig8' t =
      !₂[3 * t ^ 2 - 3, (15 * t ^ 2 - 17) / 2, (497 * t ^ 2 - 483) / 4] := fun t ht =>
    E3_ext (by simp) (by simp; linear_combination (5 / 2 : ℝ) * ht) (by simp; linear_combination (7 / 2 * t ^ 2 + 63 / 4) * ht)
  have nQ : fig8' (-Q) = fig8' Q := E3_ext (by simp) (by simp; ring) (by simp; ring)
  have nP : fig8' (-P) = fig8' P := E3_ext (by simp) (by simp; ring) (by simp; ring)
  rw [q0, q2, q3, q4, nQ, vel P rP, vel Q rQ, f_P, f_Q] at H1
  rw [q0, q1, q3, q5, nQ, nP, vel P rP, vel Q rQ, f_nP, f_nQ] at H2
  have X1 := congrArg (fun p : E3 => p 0) H1
  have Y1 := congrArg (fun p : E3 => p 1) H1
  have Z1 := congrArg (fun p : E3 => p 2) H1
  have X2 := congrArg (fun p : E3 => p 0) H2
  have Y2 := congrArg (fun p : E3 => p 1) H2
  have Z2 := congrArg (fun p : E3 => p 2) H2
  simp at X1 Y1 Z1 X2 Y2 Z2
  -- the two directions `y + x/2` and `z - 71x/4` vanish along the line
  have A1 : (9 * Q ^ 2 - 10) * (h 0 - lam8 * h 3) - (9 * P ^ 2 - 10) * ((1 - lam8) * h 2) = 0 := by
    linear_combination Y1 + X1 / 2
  have B1 : (71 * Q ^ 2 - 135 / 2) * (h 0 - lam8 * h 3) - (71 * P ^ 2 - 135 / 2) * ((1 - lam8) * h 2) = 0 := by
    linear_combination Z1 - 71 / 4 * X1
  have A2 : (9 * Q ^ 2 - 10) * (h 3 - (1 - mu8) * h 0) - (9 * P ^ 2 - 10) * (mu8 * h 1) = 0 := by
    linear_combination Y2 + X2 / 2
  have B2 : (71 * Q ^ 2 - 135 / 2) * (h 3 - (1 - mu8) * h 0) - (71 * P ^ 2 - 135 / 2) * (mu8 * h 1) = 0 := by
    linear_combination Z2 - 71 / 4 * X2
  have hdet : (205 / 2 : ℝ) * (Q ^ 2 - P ^ 2) ≠ 0 := by
    have : 0 < Q ^ 2 - P ^ 2 := by rw [P_sq, Q_sq]; linarith [s41_gt]
    positivity
  have c1 : h 0 - lam8 * h 3 = 0 := mul_left_cancel₀ hdet (by
    linear_combination (71 * P ^ 2 - 135 / 2) * A1 - (9 * P ^ 2 - 10) * B1)
  have c2 : (1 - lam8) * h 2 = 0 := mul_left_cancel₀ hdet (by
    linear_combination (71 * Q ^ 2 - 135 / 2) * A1 - (9 * Q ^ 2 - 10) * B1)
  have c3 : h 3 - (1 - mu8) * h 0 = 0 := mul_left_cancel₀ hdet (by
    linear_combination (71 * P ^ 2 - 135 / 2) * A2 - (9 * P ^ 2 - 10) * B2)
  have c4 : mu8 * h 1 = 0 := mul_left_cancel₀ hdet (by
    linear_combination (71 * Q ^ 2 - 135 / 2) * A2 - (9 * Q ^ 2 - 10) * B2)
  have z2 : h 2 = 0 := (mul_eq_zero.1 c2).resolve_left (by linarith [l1.2])
  have z1 : h 1 = 0 := (mul_eq_zero.1 c4).resolve_left m1.1.ne'
  have z0 : h 0 = 0 := by
    have e : (1 - lam8 * (1 - mu8)) * h 0 = 0 := by linear_combination c1 + lam8 * c3
    refine (mul_eq_zero.1 e).resolve_left ?_
    have : lam8 * (1 - mu8) < 1 := by nlinarith [l1.1, l1.2, m1.1, m1.2]
    linarith
  have z3 : h 3 = 0 := by linear_combination c3 + (1 - mu8) * z0
  rw [z0, z2, z3] at X1
  rw [z0, z1, z3] at X2
  have z4 : h 4 = 0 := mul_left_cancel₀ hdiff (by linear_combination -X1)
  have hsum : xQ - xP ≠ 0 := hdiff
  have z5 : h 5 = 0 := mul_left_cancel₀ hsum (by linear_combination -X2)
  funext i
  fin_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5

theorem fig8_uniqueLine : UniqueLine fig8 fig8' lineParam8 :=
  ⟨hasDerivAt_fig8, lineParam8_mem, lineMap_lineParam8, fun _ hx h0 => lineMap_unique8 hx h0, line_nondegenerate8⟩

/-! ### Figure-eight arcs -/

/-- `g` on `[a, b]` is deformable from the standard figure-eight arc, without crossing itself and with exposed ends throughout. -/
def FigureEightArc (a b : ℝ) (g : ℝ → E3) : Prop := DeformsFrom fig8 a b g

theorem figureEight_is_figureEightArc : FigureEightArc (-3) 3 fig8 :=
  deformsFrom_self hasDerivAt_fig8 continuous_fig8' fig8'_ne_zero fig8_exposed

/-- **Every figure-eight arc meets a line in four points in the order 3, 1, 4, 2.** -/
theorem FigureEightArc.fourPointLine {a b : ℝ} {g : ℝ → E3} (h : FigureEightArc a b g) : FourPointLine a b g :=
  DeformsFrom.fourPointLine fig8_uniqueLine h

/-- **Figure-eight cones** obey the same bound. -/
theorem figureEight_cone_k_lt {k a b : ℝ} {g T : ℝ → E3} (h : ConeTube k a b g T) (hg : FigureEightArc a b g) : k < 0.17903 :=
  h.k_lt hg.fourPointLine

/-- Solid figure-eight cones have `k < 0.19879`. -/
theorem figureEight_solid_cone_k_lt {k a b : ℝ} {g T : ℝ → E3} (h : SolidConeTube k a b g T) (hg : FigureEightArc a b g) : k < 0.19879 :=
  h.k_lt hg.fourPointLine

theorem figureEight_ten_degree_arm {k a b : ℝ} {g T : ℝ → E3} (h : ConeTube k a b g T) (hk : 0.1743 ≤ k) (hab : b ≤ 8.96 * a) :
    ¬ FigureEightArc a b g := fun hg => h.ten_degree_arm hk hab hg.fourPointLine

theorem figureEight_rope_length {a b : ℝ} {g T : ℝ → E3} (h : Rope a b g T) (hg : FigureEightArc a b g) : 3 * π + 1 ≤ b - a :=
  h.length_ge hg.fourPointLine

end KnottedCone
