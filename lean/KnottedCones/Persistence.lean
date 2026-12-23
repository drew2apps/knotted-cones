/-
The topological half, for any model arc. Let `m` be an arc with exactly one straight line met in four points in the order 3, 1, 4, 2,
and let that line be nondegenerate. Then every arc to which `m` can be deformed, without ever crossing itself and
without either end ever lying strictly between two other points of the arc, meets a line in that order.

Idea. The lines in question are the zeros of a map from a 6-dimensional box to a 6-dimensional space. During such a deformation no
zero can reach the boundary of the box, and a single nondegenerate zero cannot be removed without passing through the boundary: this is
the Brouwer fixed-point theorem (`Brouwer.lean`). `Trefoil.lean` and `FigureEight.lean` supply the models.
-/
import Mathlib
import KnottedCones.Brouwer
import KnottedCones.Geometry

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace KnottedCone

/-! ### Maps whose zero cannot be removed -/

section Essential

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A continuous map that is the identity on a sphere has a zero in the ball. -/
lemma exists_zero_of_eq_id {Φ : P → P} (hΦ : Continuous Φ) {R : ℝ} (hR : 0 < R)
    (hid : ∀ x, ‖x‖ = R → Φ x = x) : ∃ x, Φ x = 0 := by
  by_contra hne
  have hne' : ∀ x, Φ x ≠ 0 := fun x h0 => hne ⟨x, h0⟩
  have hpos : ∀ x, 0 < ‖Φ x‖ := fun x => norm_pos_iff.2 (hne' x)
  let F : P → P := fun x => (-(R / ‖Φ x‖)) • Φ x
  have hF : Continuous F :=
    ((continuous_const.div hΦ.norm (fun x => (hpos x).ne')).neg).smul hΦ
  have hn : ∀ x, ‖F x‖ = R := by
    intro x
    simp only [F]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (div_pos hR (hpos x)), div_mul_cancel₀ _ (hpos x).ne']
  let B : Set P := Metric.closedBall (0 : P) R
  have hmem : ∀ x, F x ∈ B := fun x => by simp [B, hn x]
  let f : C(B, B) := ⟨fun x => ⟨F x, hmem x⟩, (hF.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point B (convex_closedBall 0 R) (isCompact_closedBall 0 R)
    ⟨0, by simp [B, hR.le]⟩ f
  have hx' : F x = x := congrArg Subtype.val hx
  have hxR : ‖(x : P)‖ = R := by rw [← hx']; exact hn _
  have h1 := hid _ hxR
  have h2 : (-(R / ‖(x : P)‖)) • (x : P) = x := by
    have := hx'
    simp only [F] at this
    rwa [h1] at this
  rw [hxR, div_self hR.ne', neg_one_smul] at h2
  have h3 : (x : P) = 0 := by
    have h4 : (2 : ℝ) • (x : P) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [h3, norm_zero] at hxR
  exact hR.ne hxR

/-- Every continuous map on `K` with the same boundary values as `F` has a zero. -/
def Essential (K : Set P) (F : P → Q) : Prop :=
  ∀ Φ : P → Q, ContinuousOn Φ K → (∀ x ∈ frontier K, Φ x = F x) → ∃ x ∈ K, Φ x = 0

lemma essential_affine {K : Set P} (hK : IsCompact K) {x₀ : P} (h₀ : x₀ ∈ K) (A : P ≃L[ℝ] Q) :
    Essential K (fun x => A (x - x₀)) := by
  intro Φ hΦ hfr
  classical
  let Ψ : P → Q := K.piecewise Φ (fun x => A (x - x₀))
  have hΨ : Continuous Ψ := by
    apply continuous_piecewise hfr
    · rwa [hK.isClosed.closure_eq]
    · exact (A.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
  have hR' : 0 < |R| + 1 := by positivity
  obtain ⟨y, hy⟩ := exists_zero_of_eq_id (Φ := fun y => A.symm (Ψ (x₀ + y)))
    (A.symm.continuous.comp (hΨ.comp (continuous_const.add continuous_id))) hR' (by
      intro y hy
      have hnot : x₀ + y ∉ K := by
        intro hmem
        have h1 := hR hmem
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hy] at h1
        linarith [le_abs_self R]
      simp [Ψ, Set.piecewise_eq_of_notMem _ _ _ hnot])
  have hy' : Ψ (x₀ + y) = 0 := by
    have := congrArg A hy
    simpa using this
  by_cases hmem : x₀ + y ∈ K
  · exact ⟨_, hmem, by simpa [Ψ, Set.piecewise_eq_of_mem _ _ _ hmem] using hy'⟩
  · exfalso
    have h1 : A y = 0 := by simpa [Ψ, Set.piecewise_eq_of_notMem _ _ _ hmem] using hy'
    have h2 : y = 0 := by simpa using h1
    exact hmem (by simpa [h2] using h₀)

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Being essential survives a homotopy that has no zeros on the boundary. -/
lemma Essential.homotopy {K : Set P} (hK : IsCompact K) {H : ℝ × P → Q}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, H (s, x) ≠ 0)
    (h0 : Essential K (fun x => H (0, x))) : Essential K (fun x => H (1, x)) := by
  intro Φ hΦ hfr
  have hsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  let G : ℝ × P → Q := fun p => H p + p.1 • (Φ p.2 - H (1, p.2))
  have hsnd : ContinuousOn (fun p : ℝ × P => p.2) (Icc (0 : ℝ) 1 ×ˢ K) := continuous_snd.continuousOn
  have hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ K) := by
    apply hH.add
    apply continuous_fst.continuousOn.smul
    apply (hΦ.comp hsnd fun p hp => hp.2).sub
    exact hH.comp (f := fun p : ℝ × P => ((1 : ℝ), p.2)) (by fun_prop) fun p hp => ⟨⟨zero_le_one, le_rfl⟩, hp.2⟩
  have hGbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, G (s, x) ≠ 0 := by
    intro s hs x hx
    simpa [G, hfr x hx] using hbd s hs x hx
  let W : Set (ℝ × P) := (Icc (0 : ℝ) 1 ×ˢ K) ∩ G ⁻¹' {0}
  have hW : IsCompact W := by
    have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
    exact hc.of_isClosed_subset (hG.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
  let Z : Set P := Prod.snd '' W
  have hZ : IsClosed Z := (hW.image continuous_snd).isClosed
  have hdis : Disjoint (frontier K) Z := by
    rw [Set.disjoint_left]
    rintro x hx ⟨⟨s, y⟩, ⟨⟨hs, -⟩, h2⟩, rfl⟩
    exact hGbd s hs _ hx h2
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_continuous_zero_one_of_isClosed isClosed_frontier hZ hdis
  obtain ⟨x, hxK, hx⟩ := h0 (fun x => G (σ x, x))
    (hG.comp (f := fun x : P => (σ x, x)) (by fun_prop) fun x hx => ⟨hσ x, hx⟩) (by
      intro x hx
      have : σ x = 0 := hσ0 hx
      simp [G, this])
  have hxZ : x ∈ Z := ⟨(σ x, x), ⟨⟨hσ x, hxK⟩, hx⟩, rfl⟩
  have h1 : σ x = 1 := hσ1 hxZ
  exact ⟨x, hxK, by simpa [G, h1] using hx⟩

/-- A map with a single zero in a star-shaped compact set, nondegenerate and in the interior, is essential. -/
lemma essential_of_hasFDerivAt {K : Set P} (hK : IsCompact K) {x₀ : P} (h₀ : x₀ ∈ interior K)
    (hstar : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • (x - x₀) ∈ K) {F : P → Q} (hF : ContinuousOn F K)
    (hF0 : F x₀ = 0) (huniq : ∀ x ∈ K, F x = 0 → x = x₀) (A : P ≃L[ℝ] Q)
    (hA : HasFDerivAt F (A : P →L[ℝ] Q) x₀) : Essential K F := by
  have hsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  let ρ : P → Q := fun y => ‖y‖⁻¹ • (F (x₀ + y) - A y)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρ : ContinuousOn ρ {y | x₀ + y ∈ K} := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      have h1 := hasFDerivAt_iff_tendsto.1 hA
      have h2 : Tendsto (fun y : P => x₀ + y) (𝓝 0) (𝓝 x₀) := by
        have : Continuous fun y : P => x₀ + y := by fun_prop
        simpa using this.tendsto 0
      have h3 := h1.comp h2
      have h4 : Tendsto ρ (𝓝 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine h3.congr fun y => ?_
        simp [ρ, hF0, norm_smul]
      have h5 : ContinuousAt ρ 0 := by
        rw [ContinuousAt, hρ0]; exact h4
      exact h5.continuousWithinAt
    · have hc : ContinuousWithinAt (fun y : P => F (x₀ + y)) {y | x₀ + y ∈ K} y :=
        (hF (x₀ + y) hy).comp (f := fun y : P => x₀ + y) (by fun_prop) fun z hz => hz
      exact ((continuous_norm.continuousWithinAt).inv₀ (norm_ne_zero_iff.2 hy0)).smul
        (hc.sub A.continuous.continuousWithinAt)
  let H : ℝ × P → Q := fun p => A (p.2 - x₀) + ‖p.2 - x₀‖ • ρ (p.1 • (p.2 - x₀))
  have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) := by
    apply ContinuousOn.add
    · exact (A.continuous.comp (continuous_snd.sub continuous_const)).continuousOn
    · apply ContinuousOn.smul (by fun_prop)
      exact hρ.comp (f := fun p : ℝ × P => p.1 • (p.2 - x₀)) (by fun_prop) fun p hp => hstar p.2 hp.2 p.1 hp.1
  have hid : ∀ s : ℝ, 0 < s → ∀ x, s • H (s, x) = F (x₀ + s • (x - x₀)) := by
    intro s hs x
    by_cases hx : x - x₀ = 0
    · have hxx : x = x₀ := sub_eq_zero.1 hx
      simp [H, hxx, hF0]
    · have hn : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have hc : s * ‖x - x₀‖ * (s * ‖x - x₀‖)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hs.ne' hn)
      simp only [H, ρ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_add, smul_smul, smul_smul, hc, one_smul, map_smul]
      abel
  have hH0 : ∀ x, H (0, x) = A (x - x₀) := by intro x; simp [H, hρ0]
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, H (s, x) ≠ 0 := by
    intro s hs x hx h
    have hxx : x = x₀ := by
      rcases hs.1.eq_or_lt with h1 | h1
      · subst h1
        rw [hH0] at h
        exact sub_eq_zero.1 (A.injective (by rw [h, map_zero]))
      · have h2 := hid s h1 x
        rw [h, smul_zero] at h2
        have h3 := huniq _ (hstar x (hsub hx) s hs) h2.symm
        have h4 : s • (x - x₀) = 0 := by simpa using h3
        exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left h1.ne')
    exact hx.2 (hxx ▸ h₀)
  have h1 : Essential K (fun x => H (0, x)) := by
    simp only [hH0]
    exact essential_affine hK (interior_subset h₀) A
  have h2 := h1.homotopy hK hH hbd
  intro Φ hΦ hfr
  apply h2 Φ hΦ
  intro x hx
  have h3 := hid 1 one_pos x
  simp only [one_smul, add_sub_cancel] at h3
  change Φ x = H (1, x)
  rw [hfr x hx, h3]

end Essential

/-! ### Four-point lines as zeros of a map on a box -/

section Lines

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Four times in order, not all within `ε`, and two weights. -/
def Box (a b ε : ℝ) : Set (Fin 6 → ℝ) :=
  {x | a ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ b ∧ ε ≤ x 3 - x 0 ∧ 0 ≤ x 4 ∧ x 4 ≤ 1 ∧ 0 ≤ x 5 ∧ x 5 ≤ 1}

/-- The same with every inequality strict. -/
def OpenBox (a b ε : ℝ) : Set (Fin 6 → ℝ) :=
  {x | a < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧ x 3 < b ∧ ε < x 3 - x 0 ∧ 0 < x 4 ∧ x 4 < 1 ∧ 0 < x 5 ∧ x 5 < 1}

/-- Zero exactly when point 1 divides 3-4 in the ratio given by `x 4` and point 4 divides 1-2 in the ratio given by `x 5`. -/
def lineMap (g : ℝ → V) (x : Fin 6 → ℝ) : V × V :=
  (g (x 0) - ((1 - x 4) • g (x 2) + x 4 • g (x 3)), g (x 3) - ((1 - x 5) • g (x 0) + x 5 • g (x 1)))

lemma isClosed_box (a b ε : ℝ) : IsClosed (Box a b ε) := by
  simp only [Box, ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))))
  all_goals exact isClosed_le (by fun_prop) (by fun_prop)

lemma isOpen_openBox (a b ε : ℝ) : IsOpen (OpenBox a b ε) := by
  simp only [OpenBox, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_
    (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))))))))
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

lemma openBox_subset (a b ε : ℝ) : OpenBox a b ε ⊆ Box a b ε := by
  rintro x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le, h9.le, h10.le⟩

lemma openBox_subset_interior (a b ε : ℝ) : OpenBox a b ε ⊆ interior (Box a b ε) :=
  interior_maximal (openBox_subset a b ε) (isOpen_openBox a b ε)

lemma isCompact_box (a b ε : ℝ) : IsCompact (Box a b ε) := by
  have hc : IsCompact (Icc (fun _ : Fin 6 => min a 0) (fun _ => max b 1)) := isCompact_Icc
  refine hc.of_isClosed_subset (isClosed_box a b ε) ?_
  rintro x ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have ha := min_le_left a 0
  have ha' := min_le_right a (0 : ℝ)
  have hb := le_max_left b 1
  have hb' := le_max_right b (1 : ℝ)
  constructor <;> intro i <;> fin_cases i <;> simp <;> first | linarith | (left; linarith) | (right; linarith)

lemma star_box {a b ε : ℝ} {x₀ x : Fin 6 → ℝ} (h₀ : x₀ ∈ Box a b ε) (hx : x ∈ Box a b ε) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : x₀ + s • (x - x₀) ∈ Box a b ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h₀
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hx
  obtain ⟨s0, s1⟩ := hs
  have key : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ p + s * (q - p) := by
    intro p q hp hq
    nlinarith [mul_nonneg s0 hq, mul_nonneg (sub_nonneg.2 s1) hp]
  simp only [Box, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [key _ _ (sub_nonneg.2 h1) (sub_nonneg.2 k1)]
  · linarith [key _ _ (sub_nonneg.2 h2) (sub_nonneg.2 k2)]
  · linarith [key _ _ (sub_nonneg.2 h3) (sub_nonneg.2 k3)]
  · linarith [key _ _ (sub_nonneg.2 h4) (sub_nonneg.2 k4)]
  · linarith [key _ _ (sub_nonneg.2 h5) (sub_nonneg.2 k5)]
  · linarith [key _ _ (sub_nonneg.2 h6) (sub_nonneg.2 k6)]
  · linarith [key _ _ h7 k7]
  · linarith [key _ _ (sub_nonneg.2 h8) (sub_nonneg.2 k8)]
  · linarith [key _ _ h9 k9]
  · linarith [key _ _ (sub_nonneg.2 h10) (sub_nonneg.2 k10)]

/-- An arc that does not cross itself and whose ends are exposed: neither end lies strictly between two points of the arc. -/
structure ExposedArc (a b : ℝ) (g : ℝ → V) : Prop where
  inj : InjOn g (Icc a b)
  left : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ¬ Sbtw ℝ (g u) (g a) (g v)
  right : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ¬ Sbtw ℝ (g u) (g b) (g v)

lemma sbtw_of_eq {p q r : V} {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (h : q = (1 - c) • p + c • r) (hpr : p ≠ r) :
    Sbtw ℝ p q r := by
  have hq : q = AffineMap.lineMap p r c := by rw [AffineMap.lineMap_apply_module]; exact h
  rw [hq]
  exact sbtw_lineMap_iff.2 ⟨hpr, h0, h1⟩

/-- For an exposed arc a zero in the box lies strictly inside, once short stretches are known to be monotone in some direction. -/
lemma zero_strict {a b ε : ℝ} (hε : 0 < ε) {g : ℝ → V} (hg : ExposedArc a b g)
    (hloc : ∀ t ∈ Icc a b, ∃ φ : V →ₗ[ℝ] ℝ, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, t ≤ u → u < v → v ≤ t + ε → φ (g u) < φ (g v))
    {x : Fin 6 → ℝ} (hx : x ∈ Box a b ε) (h0 : lineMap g x = 0) : x ∈ OpenBox a b ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  have m0 : x 0 ∈ Icc a b := ⟨h1, by linarith⟩
  have m1 : x 1 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m2 : x 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m3 : x 3 ∈ Icc a b := ⟨by linarith, h5⟩
  have E1 : g (x 0) = (1 - x 4) • g (x 2) + x 4 • g (x 3) := sub_eq_zero.1 (congrArg Prod.fst h0)
  have E2 : g (x 3) = (1 - x 5) • g (x 0) + x 5 • g (x 1) := sub_eq_zero.1 (congrArg Prod.snd h0)
  have n03 : g (x 0) ≠ g (x 3) := fun h => by have := hg.inj m0 m3 h; linarith
  have l1 : x 4 ≠ 1 := fun h => n03 (by rw [E1, h]; simp)
  have u0 : x 5 ≠ 0 := fun h => n03 (by rw [E2, h]; simp)
  have t01 : x 0 < x 1 := lt_of_le_of_ne h2 fun h => n03 (by
    rw [← h, ← add_smul, sub_add_cancel, one_smul] at E2; exact E2.symm)
  have t23 : x 2 < x 3 := lt_of_le_of_ne h4 fun h => n03 (by
    rw [h, ← add_smul, sub_add_cancel, one_smul] at E1; exact E1)
  have l0 : x 4 ≠ 0 := fun h => by
    have : g (x 0) = g (x 2) := by rw [E1, h]; simp
    have := hg.inj m0 m2 this; linarith
  have u1 : x 5 ≠ 1 := fun h => by
    have : g (x 3) = g (x 1) := by rw [E2, h]; simp
    have := hg.inj m3 m1 this; linarith
  have l1' : x 4 < 1 := lt_of_le_of_ne h8 l1
  have l0' : 0 < x 4 := lt_of_le_of_ne h7 (Ne.symm l0)
  have u1' : x 5 < 1 := lt_of_le_of_ne h10 u1
  have u0' : 0 < x 5 := lt_of_le_of_ne h9 (Ne.symm u0)
  have t12 : x 1 < x 2 := lt_of_le_of_ne h3 fun h => by
    rw [← h] at E1
    have e : (1 - (1 - x 5) * x 4) • (g (x 3) - g (x 1)) = 0 := by
      have e1 : g (x 3) - g (x 1) = (1 - x 5) • (g (x 0) - g (x 1)) := by rw [E2]; module
      have e2 : g (x 0) - g (x 1) = x 4 • (g (x 3) - g (x 1)) := by rw [E1]; module
      rw [e2, smul_smul] at e1
      rw [sub_smul, one_smul, ← e1, sub_self]
    have hne : 1 - (1 - x 5) * x 4 ≠ 0 := by nlinarith
    have := hg.inj m3 m1 (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hne))
    linarith
  have n23 : g (x 2) ≠ g (x 3) := fun h => by have := hg.inj m2 m3 h; linarith
  have n01 : g (x 0) ≠ g (x 1) := fun h => by have := hg.inj m0 m1 h; linarith
  have S1 := sbtw_of_eq l0' l1' E1 n23
  have S2 := sbtw_of_eq u0' u1' E2 n01
  refine ⟨lt_of_le_of_ne h1 fun h => ?_, t01, t12, t23, lt_of_le_of_ne h5 fun h => ?_,
    lt_of_le_of_ne h6 fun h => ?_, l0', l1', u0', u1'⟩
  · rw [← h] at S1; exact hg.left _ m2 _ m3 S1
  · rw [h] at S2; exact hg.right _ m0 _ m1 S2
  · obtain ⟨φ, hφ⟩ := hloc (x 0) m0
    have a1 := hφ _ m0 _ m3 le_rfl (by linarith) (by linarith)
    have a2 := hφ _ m1 _ m3 h2 (by linarith) (by linarith)
    have a3 := congrArg φ E2
    simp only [map_add, map_smul, smul_eq_mul] at a3
    nlinarith

lemma fourPointLine_of_zero {a b ε : ℝ} {g : ℝ → V} (hg : InjOn g (Icc a b)) {x : Fin 6 → ℝ}
    (hx : x ∈ OpenBox a b ε) (h0 : lineMap g x = 0) : FourPointLine a b g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hx
  have m0 : x 0 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m1 : x 1 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m2 : x 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m3 : x 3 ∈ Icc a b := ⟨by linarith, by linarith⟩
  refine ⟨x 0, x 1, x 2, x 3, h1.le, h2, h3, h4, h5.le, ?_, ?_⟩
  · exact sbtw_of_eq h7 h8 (sub_eq_zero.1 (congrArg Prod.fst h0)) fun h => by have := hg m2 m3 h; linarith
  · exact sbtw_of_eq h9 h10 (sub_eq_zero.1 (congrArg Prod.snd h0)) fun h => by have := hg m0 m1 h; linarith

/-! ### Deformations -/

/-- A deformation of arcs `f s`, `0 ≤ s ≤ 1`, on the fixed interval `[a, b]`: smooth of class C¹ along the arc, with position
and velocity `f'` jointly continuous and velocity never zero; at every moment the arc does not cross itself and its ends are exposed. -/
structure Deformation (a b : ℝ) (f f' : ℝ → ℝ → V) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 1 ×ˢ Icc a b)
  deriv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, HasDerivWithinAt (f s) (f' s t) (Icc a b) t
  cont' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (Icc 0 1 ×ˢ Icc a b)
  ne_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, f' s t ≠ 0
  arc : ∀ s ∈ Icc (0 : ℝ) 1, ExposedArc a b (f s)

/-- One length `δ` below which, at every moment of the deformation, stretches of the arc advance in a fixed direction. -/
lemma Deformation.local_monotone {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ → V} (h : Deformation a b f f') :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ∃ φ : V →ₗ[ℝ] ℝ,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, t ≤ u → u < v → v ≤ t + δ → φ (f s u) < φ (f s v) := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨(0, a), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hab⟩⟩⟩ h.cont'.norm
  have hm : 0 < ‖f' p.1 p.2‖ := norm_pos_iff.2 (h.ne_zero _ hp.1 _ hp.2)
  have hu := hc.uniformContinuousOn_of_continuous h.cont'
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hd⟩ := hu _ hm
  refine ⟨δ / 2, by positivity, fun s hs t ht => ⟨(innerSL ℝ (f' s t)).toLinearMap, ?_⟩⟩
  intro u hu' v hv htu huv hvt
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu'.1 hv.2
  have hder : ∀ w ∈ Icc u v, HasDerivWithinAt (fun w => ⟪f' s t, f s w⟫) (⟪f' s t, f' s w⟫) (Icc u v) w := by
    intro w hw
    have h1 := (h.deriv s hs w (hsub hw)).mono hsub
    have h2 := (hasDerivWithinAt_const w (Icc u v) (f' s t)).inner ℝ h1
    simpa using h2
  have hpos : ∀ w ∈ Icc u v, 0 < ⟪f' s t, f' s w⟫ := by
    intro w hw
    have h1 : ‖f' s w - f' s t‖ < ‖f' p.1 p.2‖ := by
      have := hd (s, w) ⟨hs, hsub hw⟩ (s, t) ⟨hs, ht⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        have : |w - t| < δ := by rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]
        exact max_lt hδ this)
      simpa [dist_eq_norm] using this
    have h2 : ‖f' p.1 p.2‖ ≤ ‖f' s t‖ := hmin (show (s, t) ∈ _ from ⟨hs, ht⟩)
    have h3 : ⟪f' s t, f' s w⟫ = ‖f' s t‖ ^ 2 + ⟪f' s t, f' s w - f' s t⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h4 := abs_real_inner_le_norm (f' s t) (f' s w - f' s t)
    have h5 := (abs_le.1 h4).1
    nlinarith [norm_nonneg (f' s w - f' s t)]
  have hmono : StrictMonoOn (fun w => ⟪f' s t, f s w⟫) (Icc u v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u v) (fun w hw => (hder w hw).continuousWithinAt)
    intro w hw
    have hw' := interior_subset hw
    rw [((hder w hw').hasDerivAt (mem_interior_iff_mem_nhds.1 hw)).deriv]
    exact hpos w hw'
  exact hmono (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv

lemma continuousOn_lineMap {a b ε : ℝ} {f f' : ℝ → ℝ → V} (h : Deformation a b f f') :
    ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) => lineMap (f p.1) p.2) (Icc 0 1 ×ˢ Box a b ε) := by
  have key : ∀ i : Fin 6, (∀ x ∈ Box a b ε, x i ∈ Icc a b) →
      ContinuousOn (fun p : ℝ × (Fin 6 → ℝ) => f p.1 (p.2 i)) (Icc 0 1 ×ˢ Box a b ε) := fun i hi =>
    h.cont.comp (f := fun p : ℝ × (Fin 6 → ℝ) => (p.1, p.2 i)) (by fun_prop) fun p hp => ⟨hp.1, hi _ hp.2⟩
  have k0 := key 0 (by rintro x ⟨h1, h2, h3, h4, h5, h6, -⟩; exact ⟨by linarith, by linarith⟩)
  have k1 := key 1 (by rintro x ⟨h1, h2, h3, h4, h5, h6, -⟩; exact ⟨by linarith, by linarith⟩)
  have k2 := key 2 (by rintro x ⟨h1, h2, h3, h4, h5, h6, -⟩; exact ⟨by linarith, by linarith⟩)
  have k3 := key 3 (by rintro x ⟨h1, h2, h3, h4, h5, h6, -⟩; exact ⟨by linarith, by linarith⟩)
  unfold lineMap
  apply ContinuousOn.prodMk
  · exact k0.sub ((ContinuousOn.smul (by fun_prop) k2).add (ContinuousOn.smul (by fun_prop) k3))
  · exact k3.sub ((ContinuousOn.smul (by fun_prop) k0).add (ContinuousOn.smul (by fun_prop) k1))

/-- **Persistence.** If the arc at the start of a deformation has an unremovable four-point line, the arc at the end has one. -/
theorem Deformation.line_persists {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ → V} (h : Deformation a b f f') {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hstart : ∀ ε, 0 < ε → ε ≤ ε₀ → ExposedArc a b (f 0) →
      (∀ x ∈ Box a b ε, lineMap (f 0) x = 0 → x ∈ OpenBox a b ε) → Essential (Box a b ε) (lineMap (f 0))) :
    FourPointLine a b (f 1) := by
  obtain ⟨δ, hδ, hloc⟩ := h.local_monotone hab
  have hε : 0 < min δ ε₀ := lt_min hδ hε₀
  have hstrict : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Box a b (min δ ε₀), lineMap (f s) x = 0 → x ∈ OpenBox a b (min δ ε₀) := by
    intro s hs x hx h0
    refine zero_strict hε (h.arc s hs) ?_ hx h0
    intro t ht
    obtain ⟨φ, hφ⟩ := hloc s hs t ht
    exact ⟨φ, fun u hu v hv h1 h2 h3 => hφ u hu v hv h1 h2 (h3.trans (by linarith [min_le_left δ ε₀]))⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 := hstart _ hε (min_le_right _ _) (h.arc 0 i0) (hstrict 0 i0)
  have hK := isCompact_box a b (min δ ε₀)
  have e1 := Essential.homotopy (H := fun p : ℝ × (Fin 6 → ℝ) => lineMap (f p.1) p.2) hK (continuousOn_lineMap h) (by
    intro s hs x hx h0
    exact hx.2 (openBox_subset_interior _ _ _ (hstrict s hs x (hK.isClosed.frontier_subset hx) h0))) e0
  obtain ⟨x, hx, h0⟩ := e1 _ ((continuousOn_lineMap h).comp (f := fun x : Fin 6 → ℝ => ((1 : ℝ), x)) (by fun_prop)
    fun x hx => ⟨i1, hx⟩) fun x _ => rfl
  exact fourPointLine_of_zero (h.arc 1 i1).inj (hstrict 1 i1 x hx h0) h0

end Lines

/-! ### Model arcs -/

section Models

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma E3_ext {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

lemma exists_weight_of_sbtw {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q r : V} (h : Sbtw ℝ p q r) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ q = (1 - c) • p + c • r := by
  obtain ⟨⟨c, ⟨h0, h1⟩, hc⟩, hp, hr⟩ := h
  rw [AffineMap.lineMap_apply_module] at hc
  refine ⟨c, lt_of_le_of_ne h0 fun h => hp ?_, lt_of_le_of_ne h1 fun h => hr ?_, hc.symm⟩
  · rw [← hc, ← h]; simp
  · rw [← hc, h]; simp

/-- The derivative of `lineMap m`, written out. -/
lemma lineMap_hasFDerivAt {m m' : ℝ → E3} (hm : ∀ t, HasDerivAt m (m' t) t) (x : Fin 6 → ℝ) : ∃ L : (Fin 6 → ℝ) →L[ℝ] E3 × E3, HasFDerivAt (lineMap m) L x ∧ ∀ h, L h =
    (h 0 • m' (x 0) - ((1 - x 4) • h 2 • m' (x 2) - h 4 • m (x 2) + (x 4 • h 3 • m' (x 3) + h 4 • m (x 3))),
     h 3 • m' (x 3) - ((1 - x 5) • h 0 • m' (x 0) - h 5 • m (x 0) + (x 5 • h 1 • m' (x 1) + h 5 • m (x 1)))) := by
  have hc : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hg : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => m (y i))
      ((ContinuousLinearMap.toSpanSingleton ℝ (m' (x i))).comp (ContinuousLinearMap.proj i)) x := fun i =>
    (hm (x i)).hasFDerivAt.comp (f := fun y : Fin 6 → ℝ => y i) x (hc i)
  have hd : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ => 1 - y i) (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x :=
    fun i => (hc i).const_sub 1
  refine ⟨_, ((hg 0).fun_sub (((hd 4).fun_smul (hg 2)).fun_add ((hc 4).fun_smul (hg 3)))).prodMk
    ((hg 3).fun_sub (((hd 5).fun_smul (hg 0)).fun_add ((hc 5).fun_smul (hg 1)))), fun h => ?_⟩
  refine Prod.ext ?_ ?_ <;> simp <;> module

/-- `m` has, for times in `[-3, 3]`, exactly one line met in the order 3, 1, 4, 2 (its times and weights are `p`), and it is nondegenerate:
the linearised equations have only the zero solution. -/
structure UniqueLine (m m' : ℝ → E3) (p : Fin 6 → ℝ) : Prop where
  deriv : ∀ t, HasDerivAt m (m' t) t
  mem : p ∈ OpenBox (-3) 3 1
  zero : lineMap m p = 0
  unique : ∀ x ∈ OpenBox (-3) 3 0, lineMap m x = 0 → x = p
  nondegenerate : ∀ h : Fin 6 → ℝ,
    h 0 • m' (p 0) - ((1 - p 4) • h 2 • m' (p 2) - h 4 • m (p 2) + (p 4 • h 3 • m' (p 3) + h 4 • m (p 3))) = 0 →
    h 3 • m' (p 3) - ((1 - p 5) • h 0 • m' (p 0) - h 5 • m (p 0) + (p 5 • h 1 • m' (p 1) + h 5 • m (p 1))) = 0 → h = 0

/-- The only line of a model cannot be removed. -/
theorem UniqueLine.essential {m m' : ℝ → E3} {p : Fin 6 → ℝ} (h : UniqueLine m m' p) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1)
    (hstrict : ∀ x ∈ Box (-3) 3 ε, lineMap m x = 0 → x ∈ OpenBox (-3) 3 ε) :
    Essential (Box (-3) 3 ε) (lineMap m) := by
  obtain ⟨L, hL, hform⟩ := lineMap_hasFDerivAt h.deriv p
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    rw [hform] at hv
    exact h.nondegenerate v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hfin : Module.finrank ℝ (Fin 6 → ℝ) = Module.finrank ℝ (E3 × E3) := by simp
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] E3 × E3 := LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
  have he : ((e.toContinuousLinearEquiv : (Fin 6 → ℝ) ≃L[ℝ] E3 × E3) : (Fin 6 → ℝ) →L[ℝ] E3 × E3) = L := by
    ext1 x; rfl
  have hmem : p ∈ OpenBox (-3) 3 ε := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.mem
    exact ⟨h1, h2, h3, h4, h5, lt_of_le_of_lt hε h6, h7⟩
  have hopen : ∀ x ∈ OpenBox (-3) 3 ε, x ∈ OpenBox (-3) 3 0 := by
    rintro x ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h0.trans h6, h7⟩
  have hc : Continuous m := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt
  exact essential_of_hasFDerivAt (isCompact_box _ _ _) (openBox_subset_interior _ _ _ hmem)
    (fun x hx s hs => star_box (openBox_subset _ _ _ hmem) hx hs)
    (Continuous.continuousOn (by unfold lineMap; fun_prop)) h.zero
    (fun x hx hz => h.unique x (hopen x (hstrict x hx hz)) hz) e.toContinuousLinearEquiv (by rw [he]; exact hL)

/-- `g` on `[a, b]` is, after a rotation or reflection `σ`, the end of a deformation that starts at the model arc `m`
(run over `[a, b]` instead of `[-3, 3]`). Mirror images are included, since `σ` may reverse orientation. -/
def DeformsFrom (m : ℝ → E3) (a b : ℝ) (g : ℝ → E3) : Prop :=
  a < b ∧ ∃ (σ : E3 ≃ₗᵢ[ℝ] E3) (f f' : ℝ → ℝ → E3), Deformation a b f f' ∧
    (∀ t ∈ Icc a b, f 0 t = m (-3 + 6 * (t - a) / (b - a))) ∧ ∀ t ∈ Icc a b, f 1 t = σ (g t)

/-- A model arc is itself of its own kind. -/
lemma deformsFrom_self {m m' : ℝ → E3} (hd : ∀ t, HasDerivAt m (m' t) t) (hc : Continuous m') (h0 : ∀ t, m' t ≠ 0)
    (he : ExposedArc (-3) 3 m) : DeformsFrom m (-3) 3 m := by
  have hm : Continuous m := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  refine ⟨by norm_num, LinearIsometryEquiv.refl ℝ E3, fun _ => m, fun _ => m', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hm.comp continuous_snd).continuousOn
  · exact fun s _ t _ => (hd t).hasDerivWithinAt
  · exact (hc.comp continuous_snd).continuousOn
  · exact fun s _ t _ => h0 t
  · exact fun s _ => he
  · intro t _
    have e : t = -3 + 6 * (t - -3) / (3 - -3) := by rw [show (3 : ℝ) - -3 = 6 by norm_num]; ring
    exact congrArg m e
  · intro t _; rfl

/-- Changing the interval of a deformation. -/
lemma Deformation.rescale {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ → E3} (h : Deformation a b f f') :
    Deformation (-3) 3 (fun s u => f s ((b - a) / 6 * u + (a + b) / 2))
      (fun s u => ((b - a) / 6) • f' s ((b - a) / 6 * u + (a + b) / 2)) := by
  have hc : 0 < (b - a) / 6 := by linarith
  have hmem : ∀ u ∈ Icc (-3 : ℝ) 3, (b - a) / 6 * u + (a + b) / 2 ∈ Icc a b := by
    intro u hu
    constructor <;> nlinarith [hu.1, hu.2]
  have hl : (b - a) / 6 * (-3) + (a + b) / 2 = a := by ring
  have hr : (b - a) / 6 * 3 + (a + b) / 2 = b := by ring
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, (b - a) / 6 * p.2 + (a + b) / 2)) (Icc 0 1 ×ˢ Icc (-3) 3) (Icc 0 1 ×ˢ Icc a b) :=
    fun p hp => ⟨hp.1, hmem _ hp.2⟩
  refine ⟨h.cont.comp (by fun_prop) hmaps, ?_, ?_, ?_, ?_⟩
  · intro s hs u hu
    have h1 : HasDerivWithinAt (fun u : ℝ => (b - a) / 6 * u + (a + b) / 2) ((b - a) / 6) (Icc (-3) 3) u := by
      simpa using (((hasDerivAt_id u).const_mul ((b - a) / 6)).add_const ((a + b) / 2)).hasDerivWithinAt
    exact (h.deriv s hs _ (hmem u hu)).scomp u h1 hmem
  · exact (continuousOn_const (c := (b - a) / 6)).smul (h.cont'.comp (by fun_prop) hmaps)
  · intro s hs u hu
    exact smul_ne_zero hc.ne' (h.ne_zero s hs _ (hmem u hu))
  · intro s hs
    have ha := h.arc s hs
    refine ⟨fun u hu v hv huv => ?_, fun u hu v hv => ?_, fun u hu v hv => ?_⟩
    · have := ha.inj (hmem u hu) (hmem v hv) huv
      exact mul_left_cancel₀ hc.ne' (by linarith)
    · simp only [hl]; exact ha.left _ (hmem u hu) _ (hmem v hv)
    · simp only [hr]; exact ha.right _ (hmem u hu) _ (hmem v hv)

/-- **Persistence for models.** Every arc deformable from a model with a unique nondegenerate line has a line met in the order 3, 1, 4, 2. -/
theorem DeformsFrom.fourPointLine {m m' : ℝ → E3} {p : Fin 6 → ℝ} (hm : UniqueLine m m' p) {a b : ℝ} {g : ℝ → E3}
    (h : DeformsFrom m a b g) : FourPointLine a b g := by
  obtain ⟨hab, σ, f, f', hf, h0, h1⟩ := h
  have hba : b - a ≠ 0 := by linarith
  have hc : 0 < (b - a) / 6 := by linarith
  have hmem : ∀ u ∈ Icc (-3 : ℝ) 3, (b - a) / 6 * u + (a + b) / 2 ∈ Icc a b := by
    intro u hu
    constructor <;> nlinarith [hu.1, hu.2]
  have hstart : ∀ u ∈ Icc (-3 : ℝ) 3, f 0 ((b - a) / 6 * u + (a + b) / 2) = m u := by
    intro u hu
    rw [h0 _ (hmem u hu)]
    congr 1
    field_simp
    ring
  have hline : FourPointLine (-3) 3 (fun u => f 1 ((b - a) / 6 * u + (a + b) / 2)) := by
    refine (hf.rescale hab).line_persists (by norm_num) one_pos ?_
    intro ε hε hε1 _ hstrict
    have heq : ∀ x ∈ Box (-3) 3 ε, lineMap (fun u => f 0 ((b - a) / 6 * u + (a + b) / 2)) x = lineMap m x := by
      rintro x ⟨k1, k2, k3, k4, k5, -⟩
      simp only [lineMap]
      rw [hstart (x 0) ⟨by linarith, by linarith⟩, hstart (x 1) ⟨by linarith, by linarith⟩,
        hstart (x 2) ⟨by linarith, by linarith⟩, hstart (x 3) ⟨by linarith, by linarith⟩]
    have he := hm.essential hε hε1 fun x hx hz => hstrict x hx (by rw [heq x hx]; exact hz)
    intro Φ hΦ hfr
    exact he Φ hΦ fun x hx => (hfr x hx).trans (heq x ((isClosed_box _ _ _).frontier_subset hx))
  obtain ⟨t₁, t₂, t₃, t₄, k1, k2, k3, k4, k5, S1, S2⟩ := hline
  have m1 := hmem t₁ ⟨by linarith, by linarith⟩
  have m2 := hmem t₂ ⟨by linarith, by linarith⟩
  have m3 := hmem t₃ ⟨by linarith, by linarith⟩
  have m4 := hmem t₄ ⟨by linarith, by linarith⟩
  have hσ : ∀ p q r : E3, Sbtw ℝ (σ p) (σ q) (σ r) → Sbtw ℝ p q r := by
    intro p q r hpqr
    exact (Function.Injective.sbtw_map_iff (f := σ.toLinearEquiv.toLinearMap.toAffineMap) σ.injective).1 hpqr
  refine ⟨(b - a) / 6 * t₁ + (a + b) / 2, (b - a) / 6 * t₂ + (a + b) / 2, (b - a) / 6 * t₃ + (a + b) / 2,
    (b - a) / 6 * t₄ + (a + b) / 2, m1.1, ?_, ?_, ?_, m4.2, hσ _ _ _ ?_, hσ _ _ _ ?_⟩
  · linarith [mul_lt_mul_of_pos_left k2 hc]
  · linarith [mul_lt_mul_of_pos_left k3 hc]
  · linarith [mul_lt_mul_of_pos_left k4 hc]
  · rw [← h1 _ m3, ← h1 _ m1, ← h1 _ m4]; exact S1
  · rw [← h1 _ m1, ← h1 _ m4, ← h1 _ m2]; exact S2

end Models

end KnottedCone
