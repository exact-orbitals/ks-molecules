module

public import Mathlib.Analysis.Calculus.Rademacher
public import MolecularGround.Analysis.GradientBound
public import MolecularGround.Analysis.LocalDerivatives
public import MolecularGround.Analysis.UnitInequality

/-!
# The unit vectors have bounded gradients

Let `u` solve the equation of the unit vectors for a positive locally Lipschitz density `ρ`, and let
`∇u` have weak derivatives that are locally in `L²`. Then the equation holds almost everywhere
(`IsUnitSolution.laplacian_eq`), and its right side is bounded by a multiple of `1 + |∇u|²`. Such
functions pass the test for bounded gradients, so `∇u` is bounded on compact sets
(`IsUnitSolution.locallyMemLp_top_gradient`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public section

namespace MolecularGround

/-- The weak gradient of a locally Lipschitz function is bounded on compact sets. -/
lemma HasWeakGradientOn.locallyMemLp_top {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (h : HasWeakGradientOn Set.univ f g) (hf : LocallyLipschitz f)
    (hg : ∀ i, LocallyMemLp Set.univ (g i) 1) (i : Fin 3) : LocallyMemLp Set.univ (g i) ∞ := by
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨C, hC⟩ := (hf.locallyLipschitzOn (s := closedBall 0 R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  obtain ⟨f', h1, h2⟩ := hC.extend_real
  set v : R3 := EuclideanSpace.single i 1
  have h3 : MemLp (fun x => lineDeriv ℝ f' x v) ∞ volume := h1.memLp_lineDeriv v
  have h4 : ∀ {k : R3 → ℝ}, LocallyMemLp Set.univ k 1 → LocallyIntegrable k volume := fun hk =>
    locallyIntegrable_iff.2 fun K hK => memLp_one_iff_integrable.1 (hk K (Set.subset_univ K) hK)
  have h5 := (LocallyMemLp.of_memLp (Ω := Set.univ) h3).mono_exponent (q := 1) le_top
  have h6 : ∀ᵐ x, x ∈ ball (0 : R3) R → g i x - lineDeriv ℝ f' x v = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((h4 ((hg i).sub h5)).locallyIntegrableOn _) fun η e1 e2 e3 => ?_
    have hη : IsTest η := ⟨e1, e2⟩
    have e4 : ∀ x, lineDeriv ℝ η x (-v) = -partialDeriv i η x := fun x => by
      rw [((e1.differentiable (by simp)) x).lineDeriv_eq_fderiv, map_neg]
      rfl
    obtain ⟨C', hC'⟩ := e1.lipschitzWith_of_hasCompactSupport e2 (by simp)
    have e5 := h1.integral_lineDeriv_mul_eq (μ := volume) hC' e2 v
    have e6 : ∫ x, η x * g i x = ∫ x, η x * lineDeriv ℝ f' x v := by
      have e7 := h η hη (Set.subset_univ _) i
      simp only [smul_eq_mul] at e7
      simp only [mul_comm (η _)] at e7 ⊢
      rw [e5, ← neg_eq_iff_eq_neg.2 e7, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport η
      · simp only [e4, h2 (ball_subset_closedBall (e3 hx)), neg_mul]
      · have : partialDeriv i η x = 0 := partialDeriv_eq_zero_of_notMem_tsupport hx i
        simp [e4, this]
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub (hη.integrable_mul (h4 (hg i))) (hη.integrable_mul (h4 h5)), e6, sub_self]
  exact (h3.restrict K).ae_eq ((ae_restrict_iff' hK.measurableSet).2
    (h6.mono fun x hx hx' => (sub_eq_zero.1 (hx (hR hx'))).symm))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ : R3 → ℝ} {dρ : Fin 3 → R3 → ℝ} {D : H →L[ℝ] H} {u : R3 → H} {du : Fin 3 → R3 → H}
  {ddu : Fin 3 → Fin 3 → R3 → H}

namespace IsUnitSolution

/-- **The equation almost everywhere.** -/
theorem laplacian_eq (h : IsUnitSolution ρ D u du) (h0 : ∀ x, 0 < ρ x)
    (hρ : IsLocalH1 Set.univ ρ dρ) (hdu : ∀ a, HasWeakGradientOn Set.univ (du a) (ddu a))
    (hddu : ∀ a b, LocallyMemLp Set.univ (ddu a b) 2) :
    ∀ᵐ x, ∑ a, ddu a a x = ∑ a, (-(ρ x)⁻¹ * dρ a x) • du a x - (∑ a, ‖du a x‖ ^ 2) • u x +
      (2 * ⟪D (u x), u x⟫_ℝ) • u x - (2 : ℝ) • D (u x) := by
  have hu := h.isLocalH1
  have hDu := hu.bounded.clm D
  let Y : Fin 3 → R3 → H := fun a x => ρ x • ddu a a x + dρ a x • du a x
  let E : R3 → H := fun x => (∑ a, ‖du a x‖ ^ 2 - 2 * ⟪D (u x), u x⟫_ℝ) • u x + (2 : ℝ) • D (u x)
  let Z : R3 → H := fun x => ρ x • E x
  have lY : ∀ a, LocallyMemLp Set.univ (Y a) 1 := fun a =>
    ((hρ.bounded.bilin (r := 2) (ContinuousLinearMap.lsmul ℝ ℝ) (hddu a a)).mono_exponent
      one_le_two).add ((hρ.gradient a).bilin (r := 1) (ContinuousLinearMap.lsmul ℝ ℝ)
        (hu.gradient a))
  have lE : LocallyMemLp Set.univ E 1 := by
    refine LocallyMemLp.add ?_ ((hDu.clm ((2 : ℝ) • ContinuousLinearMap.id ℝ H)).mono_exponent
      le_top)
    exact (h.locallyMemLp_gradient_sq.sub (((hDu.inner (r := ∞) hu.bounded).const_mul
      2).mono_exponent le_top)).bilin (r := 1) (ContinuousLinearMap.lsmul ℝ ℝ) hu.bounded
  have lZ : LocallyMemLp Set.univ Z 1 :=
    hρ.bounded.bilin (r := 1) (ContinuousLinearMap.lsmul ℝ ℝ) lE
  have lX : LocallyMemLp Set.univ (fun x => ∑ a, Y a x + Z x) 1 := (LocallyMemLp.sum fun a _ =>
    lY a).add lZ
  have key : ∀ᵐ x, ∑ a, Y a x + Z x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_iff.2 fun K hK =>
      memLp_one_iff_integrable.1 (lX K (Set.subset_univ K) hK)) fun η e1 e2 => ?_
    have hη : IsTest η := ⟨e1, e2⟩
    have hs := Set.subset_univ (tsupport η)
    have hd := fun a => hη.partialDeriv a
    have iY := fun a => (lY a).integrable_smul le_rfl hη.smooth.continuous hη.compact hs
    have iZ := lZ.integrable_smul le_rfl hη.smooth.continuous hη.compact hs
    have i1 := fun a => ((hρ.bounded.bilin (r := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
      (hu.gradient a)).integrable_smul one_le_two (hd a).smooth.continuous (hd a).compact
        (Set.subset_univ _))
    have e3 := fun a => HasWeakGradientOn.bilin isOpen_univ (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ.weak hρ.memLp_two hρ.gradient (hdu a) (hu.gradient a) (hddu a) η hη hs a
    simp only [ContinuousLinearMap.lsmul_apply] at e3 i1
    have e4 : ∫ x, η x • (∑ a, Y a x + Z x) =
        -∑ a, (∫ x, partialDeriv a η x • ρ x • du a x) + ∫ x, η x • Z x := by
      simp only [smul_add, Finset.smul_sum]
      rw [integral_add (integrable_finsetSum _ fun a _ => iY a) iZ,
        integral_finsetSum _ fun a _ => iY a, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [e3 a, neg_neg]
    refine ext_inner_left ℝ fun y => ?_
    have e5 := h.equation _ _ ((IsLocalH1.of_contDiff hη.smooth).smul isOpen_univ (.const y))
      hη.compact.smul_right
    have i2 : ∀ a, Integrable fun x => ⟪y, partialDeriv a η x • ρ x • du a x⟫_ℝ := fun a =>
      (i1 a).const_inner y
    rw [e4, inner_add_right, inner_neg_right, inner_sum, inner_zero_right, ← integral_inner iZ,
      ← neg_eq_zero, neg_add, neg_neg, ← e5]
    simp only [← integral_inner (i1 _)]
    rw [← integral_finsetSum _ fun a _ => i2 a, ← sub_eq_add_neg,
      ← integral_sub (integrable_finsetSum _ fun a _ => i2 a) (iZ.const_inner y)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Z, E, smul_zero, zero_add, real_inner_smul_left, real_inner_smul_right,
      inner_add_right, mul_sub, Finset.mul_sum]
    rw [sub_sub]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring
  filter_upwards [key] with x hx
  have h1 := (h0 x).ne'
  have h2 := congrArg (fun y => (ρ x)⁻¹ • y) hx
  simp only [Y, Z, E, smul_add, Finset.smul_sum, smul_zero, inv_smul_smul₀ h1,
    Finset.sum_add_distrib, sub_smul] at h2
  simp only [neg_mul, neg_smul, Finset.sum_neg_distrib, mul_smul]
  rw [← sub_eq_zero, ← h2]
  simp only [mul_smul]
  abel

/-- **The gradient is bounded on compact sets.** -/
theorem locallyMemLp_top_gradient (h : IsUnitSolution ρ D u du)
    (hdu : ∀ a, HasWeakGradientOn Set.univ (du a) (ddu a))
    (hddu : ∀ a b, LocallyMemLp Set.univ (ddu a b) 2) {c : Fin 3 → R3 → ℝ}
    (hc : ∀ a, LocallyMemLp Set.univ (c a) ∞)
    (he : ∀ᵐ x, ∑ a, ddu a a x = ∑ a, c a x • du a x - (∑ a, ‖du a x‖ ^ 2) • u x +
      (2 * ⟪D (u x), u x⟫_ℝ) • u x - (2 : ℝ) • D (u x)) (a : Fin 3) :
    LocallyMemLp Set.univ (du a) ∞ := by
  intro K hKu hK
  have hu := h.isLocalH1
  obtain ⟨ζ, z1, -, z2, V, z3, z4, z5⟩ := exists_cutoff_eq_one isOpen_univ hK hKu
  obtain ⟨ξ, y1, -, y2, V', -, y4, y5⟩ := exists_cutoff_eq_one isOpen_univ z1.compact.isCompact
    (Set.subset_univ _)
  -- the cutoff of `u` is in `H²`
  have hw := hu.weak.hasH1Gradient_smul hu.memLp_two hu.gradient z1 (Set.subset_univ _)
  have hg := fun a => ((hdu a).hasH1Gradient_smul (hu.gradient a) (hddu a) z1
    (Set.subset_univ _)).add (hu.weak.hasH1Gradient_smul hu.memLp_two hu.gradient
      (z1.partialDeriv a) (Set.subset_univ _))
  have hH := hw.hasH2Laplacian hg
  -- a function in `H¹` whose square bounds the Laplacian
  have hf := fun a => ((hdu a).hasH1Gradient_smul (hu.gradient a) (hddu a) y1
    (Set.subset_univ _)).norm
  have hF := y1.hasH1Gradient.add (((hf 0).add (hf 1)).add (hf 2))
  have b1 : ∀ a, ∃ C, ∀ᵐ x, x ∈ tsupport ζ → |c a x| ≤ C := fun a => by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_memLp_top (memLp_indicator_iff_restrict
      (isClosed_tsupport ζ).measurableSet.nullMeasurableSet |>.2
        (hc a _ (Set.subset_univ _) z1.compact.isCompact))
    exact ⟨C, hC.mono fun x hx hx' => by rwa [Set.indicator_of_mem hx'] at hx⟩
  choose Cc hCc using b1
  have b2 : ∀ a, ∃ C, ∀ x, |partialDeriv a ζ x| ≤ C := fun a =>
    (z1.partialDeriv a).smooth.continuous.bounded_above_of_compact_support
      (z1.partialDeriv a).compact
  have b3 : ∀ a, ∃ C, ∀ x, |partialDeriv a (partialDeriv a ζ) x| ≤ C := fun a =>
    ((z1.partialDeriv a).partialDeriv a).smooth.continuous.bounded_above_of_compact_support
      ((z1.partialDeriv a).partialDeriv a).compact
  choose C1 hC1 using b2
  choose C2 hC2 using b3
  set M := ∑ a, (|Cc a| + 2 * |C1 a| + |C2 a|) + 1 + 4 * ‖D‖
  have hb : IsPotentialBounded _ := IsPotentialBounded.of_mul (l := fun x => ∑ a,
      ((ζ x • ddu a a x + partialDeriv a ζ x • du a x) +
        (partialDeriv a ζ x • du a x + partialDeriv a (partialDeriv a ζ) x • u x)))
      hF (hF.const_smul M) hH.memLp_laplacian.aestronglyMeasurable ?_
  · obtain ⟨C, hC⟩ := hH.exists_gradient_le hb
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine MemLp.of_bound (hu.gradient a K hKu hK).aestronglyMeasurable C
      ((ae_restrict_iff' hK.measurableSet).2 ((hC a).mono fun x hx hxK => ?_))
    simpa [z5 x (z4 hxK), partialDeriv_eq_zero_of_eq_one z3 z5 (z4 hxK) a] using hx
  filter_upwards [he, h.norm_eq, ae_all_iff.2 hCc] with x h1 h2 h3
  by_cases hx : x ∈ tsupport ζ
  swap
  · have e1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have e2 : ∀ a, partialDeriv a ζ x = 0 := fun a => image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_partialDeriv ζ a h)
    have e3 : ∀ a, partialDeriv a (partialDeriv a ζ) x = 0 := fun a =>
      image_eq_zero_of_notMem_tsupport fun h =>
        hx (tsupport_partialDeriv ζ a (tsupport_partialDeriv _ a h))
    simp only [e1, e2, e3, zero_smul, add_zero, Finset.sum_const_zero, norm_zero]
    positivity
  set T := ‖du 0 x‖ + ‖du 1 x‖ + ‖du 2 x‖ with hT
  have t0 : ∀ a, 0 ≤ ‖du a x‖ := fun a => norm_nonneg _
  have t1 : ∀ a, ‖du a x‖ ≤ T := fun a => by
    have := t0 0; have := t0 1; have := t0 2
    fin_cases a <;> simp only [hT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hT0 : 0 ≤ T := (t0 0).trans (t1 0)
  have hP : ∀ a, ‖du a x‖ ≤ (1 + T) ^ 2 := fun a => by nlinarith [t1 a]
  have hP1 : 1 ≤ (1 + T) ^ 2 := by nlinarith
  have hP2 : ∑ a, ‖du a x‖ ^ 2 ≤ (1 + T) ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith [mul_nonneg (t0 0) (t0 1), mul_nonneg (t0 0) (t0 2), mul_nonneg (t0 1) (t0 2)]
  have t2 : ‖D (u x)‖ ≤ ‖D‖ := by simpa [h2] using D.le_opNorm (u x)
  have t3 : |⟪D (u x), u x⟫_ℝ| ≤ ‖D‖ :=
    (abs_real_inner_le_norm _ _).trans (by rwa [h2, mul_one])
  -- the right side of the equation
  have t4 : ‖∑ a, ddu a a x‖ ≤ (∑ a, |Cc a| + 1 + 4 * ‖D‖) * (1 + T) ^ 2 := by
    rw [h1]
    have s1 : ‖∑ a, c a x • du a x‖ ≤ (∑ a, |Cc a|) * (1 + T) ^ 2 := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul]
      exact mul_le_mul ((h3 a hx).trans (le_abs_self _)) (hP a) (t0 a) (abs_nonneg _)
    have s2 : ‖(∑ a, ‖du a x‖ ^ 2) • u x‖ ≤ (1 + T) ^ 2 := by
      rwa [norm_smul, h2, mul_one, Real.norm_of_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    have s3 : ‖(2 * ⟪D (u x), u x⟫_ℝ) • u x‖ ≤ 2 * ‖D‖ := by
      rw [norm_smul, h2, mul_one, norm_mul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left t3 zero_le_two
    have s4 : ‖(2 : ℝ) • D (u x)‖ ≤ 2 * ‖D‖ := by
      rw [norm_smul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left t2 zero_le_two
    have s5 := mul_le_mul_of_nonneg_left hP1 (mul_nonneg zero_le_four (norm_nonneg D))
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_sub_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith
  have t5 : ‖∑ a, (partialDeriv a ζ x • du a x + (partialDeriv a ζ x • du a x +
      partialDeriv a (partialDeriv a ζ) x • u x))‖ ≤
        (∑ a, (2 * |C1 a| + |C2 a|)) * (1 + T) ^ 2 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have s1 : ‖partialDeriv a ζ x • du a x‖ ≤ |C1 a| * (1 + T) ^ 2 := by
      rw [norm_smul]
      exact mul_le_mul ((hC1 a x).trans (le_abs_self _)) (hP a) (t0 a) (abs_nonneg _)
    have s2 : ‖partialDeriv a (partialDeriv a ζ) x • u x‖ ≤ |C2 a| * (1 + T) ^ 2 := by
      rw [norm_smul, h2]
      exact mul_le_mul ((hC2 a x).trans (le_abs_self _)) hP1 zero_le_one (abs_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add s1 ((norm_add_le _ _).trans
      (add_le_add s1 s2))).trans (le_of_eq ?_))
    ring
  have hξ : ξ x = 1 := y5 x (y4 hx)
  simp only [hξ, one_smul]
  have t6 : ‖1 + (‖du 0 x‖ + ‖du 1 x‖ + ‖du 2 x‖)‖ = 1 + T := Real.norm_of_nonneg (by linarith)
  have hM : 0 ≤ M := by positivity
  rw [norm_smul, t6, Real.norm_of_nonneg hM]
  have t7 : ∑ a, ((ζ x • ddu a a x + partialDeriv a ζ x • du a x) + (partialDeriv a ζ x • du a x +
      partialDeriv a (partialDeriv a ζ) x • u x)) = ζ x • ∑ a, ddu a a x +
        ∑ a, (partialDeriv a ζ x • du a x + (partialDeriv a ζ x • du a x +
          partialDeriv a (partialDeriv a ζ) x • u x)) := by
    simp only [add_assoc, Finset.sum_add_distrib, Finset.smul_sum]
  rw [t7]
  refine (norm_add_le _ _).trans ?_
  have t8 : ‖ζ x • ∑ a, ddu a a x‖ ≤ ‖∑ a, ddu a a x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (z2 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (z2 x).2
  have t9 : M = (∑ a, |Cc a| + 1 + 4 * ‖D‖) + ∑ a, (2 * |C1 a| + |C2 a|) := by
    simp only [M, Finset.sum_add_distrib]
    ring
  calc _ ≤ _ := add_le_add (t8.trans t4) t5
    _ = (1 + T) * (M * (1 + T)) := by rw [t9]; ring

end IsUnitSolution

end MolecularGround
