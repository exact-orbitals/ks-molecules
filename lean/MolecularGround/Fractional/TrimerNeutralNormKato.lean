module

public import MolecularGround.Fractional.TrimerPhysicalIonicExterior
public import MolecularGround.Analysis.DensityEquations
public import MolecularGround.Analysis.LocalRepresentatives
public import MolecularGround.Analysis.PointSingularity

/-! Density and norm inequalities on the neutral tagged exterior. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem real_laplacian_square_on {Ω : Set R3} (hΩ : IsOpen Ω)
    {u : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {x : R3} (hx : x ∈ Ω) :
    Δ (fun y => u y ^ 2) x = 2 * u x * Δ u x + 2 * ∑ i, partialDeriv i u x ^ 2 := by
  obtain ⟨χ, hχ, hSupp, -, V, hV, hXV, hOne⟩ := exists_cutoff_eq_one hΩ
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  let U := fun y => χ y • u y
  have hU : IsTest U := ⟨contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.smooth.contDiffAt.smul (hu.contDiffAt (hΩ.mem_nhds (hSupp hy)))
    · refine (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : R3 => (0 : ℝ)) y).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [U, image_eq_zero_of_notMem_tsupport hz], hχ.compact.smul_right⟩
  have he : U =ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds (hXV (mem_singleton x))] with y hy
    simp [U, hOne y hy]
  have heSq : (fun y => U y ^ 2) =ᶠ[𝓝 x] fun y => u y ^ 2 :=
    he.mono fun y hy => congrArg (fun t : ℝ => t ^ 2) hy
  rw [← (InnerProductSpace.laplacian_congr_nhds heSq).eq_of_nhds,
    ← (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, ← he.eq_of_nhds]
  have hg (i : Fin 3) : partialDeriv i U x = partialDeriv i u x :=
    congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) he.fderiv_eq
  simp_rw [← hg]
  rw [show (fun y => U y ^ 2) = fun y => U y • U y by funext y; simp [pow_two],
    laplacian_smul_eq hU.smooth hU.smooth]
  simp only [smul_eq_mul, pow_two]
  ring

private theorem laplacian_add_const_on {Ω : Set R3} (hΩ : IsOpen Ω)
    {u : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {x : R3} (hx : x ∈ Ω) (c : ℝ) :
    Δ (fun y => u y + c) x = Δ u x := by
  have h2 := (hu.contDiffAt (hΩ.mem_nhds hx)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hc : ContDiffAt ℝ 2 (fun _ : R3 => c) x := contDiffAt_const
  have h := ContDiffAt.laplacian_add h2 hc
  have h0 : Δ (fun _ : R3 => c) x = 0 := by
    rw [laplacian_eq_sum_partialDeriv contDiff_const]
    have hc' (i : Fin 3) : partialDeriv i (fun _ : R3 => c) = fun _ => 0 := by
      funext y
      simp [partialDeriv]
    simp_rw [hc']
    simp [partialDeriv]
  have he : (u + fun _ : R3 => c) = fun y => u y + c := rfl
  rwa [he, h0, add_zero] at h

/-- The regularized density norm has the exact one-sided Laplacian bound.
The nonnegative kinetic term pays the derivative of the square root. -/
theorem density_sqrt_add_laplacian_lower {Ω : Set R3} (hΩ : IsOpen Ω)
    {ρ : R3 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω)
    {x : R3} (hx : x ∈ Ω) (hNonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    {V T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hL : 4 * V * ρ x + 2 * T ≤ Δ ρ x)
    (hG : (∑ i, partialDeriv i ρ x ^ 2) ≤ 4 * ρ x * T) :
    let f := fun y => Real.sqrt (ρ y + ε ^ 2)
    2 * V * ρ x / f x ≤ Δ f x := by
  let f := fun y => Real.sqrt (ρ y + ε ^ 2)
  have hp (y : R3) (hy : y ∈ Ω) : 0 < ρ y + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (hNonneg y hy) (sq_pos_of_pos hε)
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (hρ.add contDiffOn_const).sqrt (fun y hy => (hp y hy).ne')
  have hPos : 0 < f x := Real.sqrt_pos_of_pos (hp x hx)
  have he (y : R3) (hy : y ∈ Ω) : f y ^ 2 = ρ y + ε ^ 2 :=
    Real.sq_sqrt (hp y hy).le
  have hN : (fun y => f y ^ 2) =ᶠ[𝓝 x] fun y => ρ y + ε ^ 2 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ω from hΩ.mem_nhds hx).mono fun y hy => he y hy
  have hg (i : Fin 3) : partialDeriv i ρ x = 2 * f x * partialDeriv i f x := by
    have hd := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    have hp : partialDeriv i (fun y => f y ^ 2) x = partialDeriv i ρ x := by
      unfold partialDeriv
      rw [hN.fderiv_eq, fderiv_add_const]
    rw [← hp, show (fun y => f y ^ 2) = fun y => f y * f y by funext y; simp [pow_two],
      partialDeriv_mul hd hd]
    ring
  have hK : (∑ i, partialDeriv i f x ^ 2) ≤ T := by
    have h : (4 * f x ^ 2) * (∑ i, partialDeriv i f x ^ 2) ≤ 4 * f x ^ 2 * T := by
      calc
        _ = ∑ i, partialDeriv i ρ x ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hg]; ring
        _ ≤ _ := hG.trans (by rw [he x hx]; nlinarith only [mul_nonneg (sq_nonneg ε) hT])
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * f x ^ 2)).mp h
  have hl : Δ ρ x = 2 * f x * Δ f x + 2 * ∑ i, partialDeriv i f x ^ 2 := by
    rw [← laplacian_add_const_on hΩ hρ hx (ε ^ 2),
      ← (InnerProductSpace.laplacian_congr_nhds hN).eq_of_nhds]
    exact real_laplacian_square_on hΩ hf hx
  apply (div_le_iff₀ hPos).mpr
  linarith only [hL, hl, hK]

theorem real_laplacian_sum_on {Ω : Set R3} (hΩ : IsOpen Ω)
    {u : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {x : R3} (hx : x ∈ Ω) :
    Δ u x = ∑ i, partialDeriv i (partialDeriv i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hu.contDiffAt (hΩ.mem_nhds hx)
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x _
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem real_laplacian_pair_on {Ω : Set R3} (hΩ : IsOpen Ω)
    {u : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) {η : R3 → ℝ} (hη : IsTest η)
    (hs : tsupport η ⊆ Ω) :
    Integrable (fun x => Δ u x * η x) ∧ ∫ x, Δ η x * u x = ∫ x, Δ u x * η x := by
  have h1 := fun i => contDiffOn_partialDeriv hΩ hu i
  have h2 : ∀ i, LocallyMemLp Ω (partialDeriv i (partialDeriv i u)) 1 := fun i =>
    .of_continuousOn (contDiffOn_partialDeriv hΩ (h1 i) i).continuousOn
  have hI (i : Fin 3) : Integrable (fun x => η x * partialDeriv i (partialDeriv i u) x) :=
    (h2 i).integrable_smul le_rfl hη.smooth.continuous hη.compact hs
  have hI' (i : Fin 3) : Integrable (fun x => partialDeriv i (partialDeriv i η) x * u x) :=
    (LocallyMemLp.of_continuousOn (p := 1) hu.continuousOn).integrable_smul le_rfl
      ((hη.partialDeriv i).partialDeriv i).smooth.continuous
      ((hη.partialDeriv i).partialDeriv i).compact
      (((tsupport_partialDeriv _ i).trans (tsupport_partialDeriv η i)).trans hs)
  have he : (fun x => Δ u x * η x) = fun x => ∑ i, η x * partialDeriv i (partialDeriv i u) x := by
    funext x
    by_cases hη' : η x = 0
    · simp [hη']
    rw [real_laplacian_sum_on hΩ hu (hs (subset_tsupport _ hη')),
      mul_comm (∑ i, partialDeriv i (partialDeriv i u) x), Finset.mul_sum]
  refine ⟨he.symm ▸ (integrable_finsetSum _ fun i _ => hI i), ?_⟩
  rw [he]
  simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hI' i), integral_finsetSum _ (fun i _ => hI i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t1 := hasWeakGradientOn_of_contDiffOn hΩ hu _ (hη.partialDeriv i)
    ((tsupport_partialDeriv η i).trans hs) i
  have t2 := hasWeakGradientOn_of_contDiffOn hΩ (h1 i) η hη hs i
  simp only [smul_eq_mul] at t1 t2
  rw [t1, t2, neg_neg]

/-- Test-function pairing for regularized neutral norms. -/
theorem density_sqrt_add_weak_lower {Ω : Set R3} (hΩ : IsOpen Ω)
    {ρ V T : R3 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hNonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    (hV : ContinuousOn V Ω)
    (hEq : ∀ᵐ x, x ∈ Ω → 0 ≤ T x ∧
      4 * V x * ρ x + 2 * T x ≤ Δ ρ x ∧
      (∑ i, partialDeriv i ρ x ^ 2) ≤ 4 * ρ x * T x)
    {ε : ℝ} (hε : 0 < ε) {η : R3 → ℝ} (hη : IsTest η) (hs : tsupport η ⊆ Ω)
    (hη₀ : ∀ x, 0 ≤ η x) :
    let f := fun y => Real.sqrt (ρ y + ε ^ 2)
    (∫ y, 2 * V y * ρ y / f y * η y) ≤ ∫ y, Δ η y * f y := by
  let f := fun y => Real.sqrt (ρ y + ε ^ 2)
  have hp (y : R3) (hy : y ∈ Ω) : 0 < ρ y + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (hNonneg y hy) (sq_pos_of_pos hε)
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (hρ.add contDiffOn_const).sqrt (fun y hy => (hp y hy).ne')
  have hcont : ContinuousOn (fun y => 2 * V y * ρ y / f y) Ω :=
    ((continuousOn_const.mul hV).mul hρ.continuousOn).div hf.continuousOn
      (fun y hy => (Real.sqrt_pos_of_pos (hp y hy)).ne')
  have hI : Integrable (fun y => (2 * V y * ρ y / f y) * η y) := by
    have h := (LocallyMemLp.of_continuousOn (p := 1) hcont).integrable_smul le_rfl
      hη.smooth.continuous hη.compact hs
    simpa only [smul_eq_mul, mul_comm (η _)] using h
  obtain ⟨hJ, hPair⟩ := real_laplacian_pair_on hΩ hf hη hs
  change (∫ y, 2 * V y * ρ y / f y * η y) ≤ ∫ y, Δ η y * f y
  rw [hPair]
  apply integral_mono_ae hI hJ
  filter_upwards [hEq] with y hy
  by_cases h : η y = 0
  · simp [h]
  have hyΩ := hs (subset_tsupport _ h)
  exact mul_le_mul_of_nonneg_right
    (density_sqrt_add_laplacian_lower hΩ hρ hyΩ hNonneg hε (hy hyΩ).1 (hy hyΩ).2.1 (hy hyΩ).2.2)
    (hη₀ y)


/-- Weak tagged norm inequality after removing the regularization.
It requires no strictly positive density or lower bound on that density. -/
theorem density_sqrt_weak_lower {Ω : Set R3} (hΩ : IsOpen Ω)
    {ρ V T : R3 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ Ω) (hNonneg : ∀ y ∈ Ω, 0 ≤ ρ y)
    (hV : ContinuousOn V Ω)
    (hEq : ∀ᵐ x, x ∈ Ω → 0 ≤ T x ∧
      4 * V x * ρ x + 2 * T x ≤ Δ ρ x ∧
      (∑ i, partialDeriv i ρ x ^ 2) ≤ 4 * ρ x * T x)
    {η : R3 → ℝ} (hη : IsTest η) (hs : tsupport η ⊆ Ω)
    (hη₀ : ∀ x, 0 ≤ η x) :
    (∫ y, 2 * V y * Real.sqrt (ρ y) * η y) ≤ ∫ y, Δ η y * Real.sqrt (ρ y) := by
  let ε (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  let f := fun k y => Real.sqrt (ρ y + ε k ^ 2)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε1 (k : ℕ) : ε k ≤ 1 := by
    dsimp only [ε]
    exact (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf (k : ℕ) : ContDiffOn ℝ ∞ (f k) Ω :=
    (hρ.add contDiffOn_const).sqrt fun y hy =>
      (add_pos_of_nonneg_of_pos (hNonneg y hy) (sq_pos_of_pos (hε k))).ne'
  have hf₀ : ContinuousOn (fun y => Real.sqrt (ρ y)) Ω :=
    Real.continuous_sqrt.comp_continuousOn hρ.continuousOn
  have hfLim (y : R3) : Tendsto (fun k => f k y) atTop (𝓝 (Real.sqrt (ρ y))) := by
    have H := ((ht.pow 2).const_add (ρ y)).sqrt
    simpa only [f, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using H
  have hfPos (k : ℕ) {y : R3} (hy : y ∈ Ω) : 0 < f k y :=
    Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hNonneg y hy) (sq_pos_of_pos (hε k)))
  have hI {a U : R3 → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
      (hs' : tsupport a ⊆ Ω) (hU : ContinuousOn U Ω) :
      Integrable (fun y => a y * U y) :=
    (LocallyMemLp.of_continuousOn (p := 1) hU).integrable_smul le_rfl ha hc hs'
  have hΔs : tsupport (Δ η) ⊆ Ω := by
    have hS : Function.support (Δ η) ⊆ tsupport η := fun _ hy => by
      by_contra hn
      exact hy (laplacian_eq_zero_of_notMem_tsupport hn)
    exact (closure_minimal hS (isClosed_tsupport η)).trans hs
  have hΔa : tsupport (fun y => |Δ η y|) ⊆ Ω := by
    refine (closure_mono fun y hy => ?_).trans hΔs
    exact fun hz => hy (by simp [hz])
  have hLeft : Tendsto (fun k => ∫ y, Δ η y * f k y) atTop
      (𝓝 (∫ y, Δ η y * Real.sqrt (ρ y))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => |Δ η y| * (Real.sqrt (ρ y) + 1))
      (fun k =>
        (hI hη.laplacian.smooth.continuous hη.laplacian.compact hΔs (hf k).continuousOn).aestronglyMeasurable)
      (hI hη.laplacian.smooth.continuous.abs (hη.laplacian.compact.comp_left (abs_zero))
        hΔa (hf₀.add continuousOn_const))
      (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => (hfLim y).const_mul (Δ η y))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      Real.sqrt (ρ y + ε k ^ 2) ≤ Real.sqrt (ρ y + 1) :=
        Real.sqrt_le_sqrt (by linarith only [show ε k ^ 2 ≤ 1 from pow_le_one₀ (hε k).le (hε1 k)])
      _ ≤ Real.sqrt (ρ y) + 1 := by
        by_cases hy : 0 ≤ ρ y
        · apply (Real.sqrt_le_iff).2
          exact ⟨by positivity, by nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg (ρ y)]⟩
        · have H := Real.sqrt_le_sqrt (show ρ y + 1 ≤ 1 by linarith)
          rw [Real.sqrt_one] at H
          exact H.trans (by linarith [Real.sqrt_nonneg (ρ y)])
  let R := fun k y => 2 * V y * ρ y / f k y * η y
  have hRight : Tendsto (fun k => ∫ y, R k y) atTop
      (𝓝 (∫ y, 2 * V y * Real.sqrt (ρ y) * η y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => η y * (|2 * V y| * Real.sqrt (ρ y))) (fun k => ?_)
      (hI hη.smooth.continuous hη.compact hs
        ((continuousOn_const.mul hV).abs.mul hf₀))
      (fun k => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · have H := (((continuousOn_const (c := (2 : ℝ))).mul hV).mul hρ.continuousOn).div (hf k).continuousOn
        (fun y hy => (hfPos k hy).ne')
      exact (hI hη.smooth.continuous hη.compact hs H).aestronglyMeasurable.congr
        (ae_of_all _ fun y => mul_comm _ _)
    · by_cases h : η y = 0
      · simp [R, h]
      have hy := hs (subset_tsupport _ h)
      have hle : ρ y / f k y ≤ Real.sqrt (ρ y) := by
        apply (div_le_iff₀ (hfPos k hy)).mpr
        calc
          ρ y = Real.sqrt (ρ y) * Real.sqrt (ρ y) := (Real.mul_self_sqrt (hNonneg y hy)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (Real.sqrt_nonneg _)
      have hz : 0 ≤ ρ y / f k y := div_nonneg (hNonneg y hy) (hfPos k hy).le
      have hr : R k y = (2 * V y) * (ρ y / f k y) * η y := by dsimp only [R]; ring
      rw [hr, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg (hη₀ y)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) (hη₀ y)).trans_eq
        (by ring)
    · by_cases h : η y = 0
      · simp [R, h]
      have hy := hs (subset_tsupport _ h)
      by_cases hz : ρ y = 0
      · simp [R, hz]
      have hp : 0 < ρ y := lt_of_le_of_ne (hNonneg y hy) (Ne.symm hz)
      have hlim := ((tendsto_const_nhds (x := 2 * V y * ρ y)).div (hfLim y)
        (Real.sqrt_pos_of_pos hp).ne').mul_const (η y)
      have he : (2 * V y * ρ y) / Real.sqrt (ρ y) = 2 * V y * Real.sqrt (ρ y) := by
        apply (div_eq_iff (Real.sqrt_pos_of_pos hp).ne').mpr
        calc
          _ = (2 * V y) * (Real.sqrt (ρ y) * Real.sqrt (ρ y)) := by rw [Real.mul_self_sqrt hp.le]
          _ = _ := by ring
      rwa [he] at hlim
  exact le_of_tendsto_of_tendsto' hRight hLeft (fun k =>
    density_sqrt_add_weak_lower hΩ hρ hNonneg hV hEq (hε k) hη hs hη₀)

end MolecularGround.Fractional.ReciprocalCrossing
