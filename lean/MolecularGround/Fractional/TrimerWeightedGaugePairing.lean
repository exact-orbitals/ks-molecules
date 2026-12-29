module

public import MolecularGround.Fractional.TrimerWeightedComparison

/-! The weighted compact Sobolev test used in the crossing comparison
follows from a local classical divergence inequality. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A smooth locally defined vector field with nonnegative divergence
satisfies the density-weighted subsolution test. -/
theorem weightedSubsolution_of_divergence_nonneg {Ω : Set R3} (hΩ : IsOpen Ω)
    {ρ : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (fun x => ρ x * g i x) Ω)
    (hDiv : ∀ x ∈ Ω, 0 ≤ ∑ i, partialDeriv i (fun y => ρ y * g i y) x) :
    WeightedSubsolution Ω ρ g := by
  intro η dη hη hηc hηΩ hηnonneg
  obtain ⟨χ, hχ, hχΩ, _, V, hV, hηV, hχ1⟩ :=
    exists_cutoff_eq_one hΩ hηc.isCompact hηΩ
  let a (i : Fin 3) (x : R3) := ρ x * g i x
  let ψ (i : Fin 3) (x : R3) := χ x * a i x
  have hψ (i : Fin 3) : IsTest (ψ i) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hχ.compact.mul_right⟩
    by_cases hx : x ∈ Ω
    · exact hχ.smooth.contDiffAt.mul ((hSmooth i).contDiffAt (hΩ.mem_nhds hx))
    · have hz : ψ i =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hx (hχΩ h))] with y hy
        simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hψeq (i : Fin 3) {x : R3} (hx : x ∈ V) :
      partialDeriv i (ψ i) x = partialDeriv i (a i) x := by
    have he : ψ i =ᶠ[𝓝 x] a i := Filter.Eventually.mono (hV.mem_nhds hx) fun y hy => by
      simp [ψ, hχ1 y hy]
    exact congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) he.fderiv_eq
  have hd0 (i : Fin 3) := hη.weak.gradient_eq_zero hη.gradient i
  have hcongr : (fun x => ρ x * ∑ i, g i x * dη i x) =ᵐ[volume]
      (fun x => ∑ i, ψ i x * dη i x) := by
    have hAll : ∀ᵐ x, ∀ i, x ∉ tsupport η → dη i x = 0 := ae_all_iff.2 hd0
    filter_upwards [hAll] with x hx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hxs : x ∈ tsupport η
    · simp [ψ, a, hχ1 x (hηV hxs), mul_assoc]
    · simp [hx i hxs]
  have hleft (i : Fin 3) : Integrable (fun x => ψ i x * dη i x) volume :=
    (hη.gradient i).integrable_smul one_le_two (hψ i).smooth.continuous (hψ i).compact (subset_univ _)
  have hright (i : Fin 3) : Integrable (fun x => partialDeriv i (ψ i) x * η x) volume :=
    hη.bounded.integrable_smul (by simp) ((hψ i).partialDeriv i).smooth.continuous
      ((hψ i).partialDeriv i).compact (subset_univ _)
  have hIBP (i : Fin 3) :
      (∫ x, ψ i x * dη i x) = -(∫ x, partialDeriv i (ψ i) x * η x) := by
    have he := hη.weak (ψ i) (hψ i) (subset_univ _) i
    change (∫ x, partialDeriv i (ψ i) x * η x) = -(∫ x, ψ i x * dη i x) at he
    linarith
  rw [integral_congr_ae hcongr, integral_finsetSum _ (fun i _ => hleft i)]
  simp_rw [hIBP]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hright i), neg_nonpos]
  apply integral_nonneg_of_ae
  filter_upwards [hηnonneg] with x hx
  rw [← Finset.sum_mul]
  by_cases hxs : x ∈ tsupport η
  · have h := hDiv x (hηΩ hxs)
    simp_rw [hψeq _ (hηV hxs)]
    exact mul_nonneg h hx
  · simp [image_eq_zero_of_notMem_tsupport hxs]

/-- A classical gauge subsolution supplies the weighted Sobolev inequality
with weight equal to the squared gauge amplitude. -/
theorem weightedSubsolution_of_gaugeDrift_nonneg {Ω : Set R3} (hΩ : IsOpen Ω)
    {A u : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A Ω) (hu : ContDiffOn ℝ ∞ u Ω)
    (hAnz : ∀ x ∈ Ω, A x ≠ 0) (hU : ∀ x ∈ Ω, 0 ≤ gaugeDrift A u x) :
    WeightedSubsolution Ω (fun x => A x ^ 2) (fun i => partialDeriv i u) := by
  apply weightedSubsolution_of_divergence_nonneg hΩ
  · exact fun i => (hA.pow 2).mul (contDiffOn_partialDeriv hΩ hu i)
  intro x hx
  have hA' := hA.contDiffAt (hΩ.mem_nhds hx)
  have hu' := hu.contDiffAt (hΩ.mem_nhds hx)
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hLap : Δ u x = ∑ i, partialDeriv i (partialDeriv i u) x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partialDeriv
    rw [fderiv_clm_apply hD (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  have hProd (i : Fin 3) :
      partialDeriv i (fun y => A y ^ 2 * partialDeriv i u y) x =
        A x ^ 2 * partialDeriv i (partialDeriv i u) x +
          A x ^ 2 * (2 * ((partialDeriv i A x / A x) * partialDeriv i u x)) := by
    have hAi := hA'.differentiableAt (by simp)
    have hui := ((contDiffOn_partialDeriv hΩ hu i).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    simp only [pow_two]
    have hSq : DifferentiableAt ℝ (fun y => A y * A y) x := hAi.mul hAi
    rw [partialDeriv_mul hSq hui, partialDeriv_mul hAi hAi]
    field_simp [hAnz x hx]
    ring
  simp_rw [hProd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_add, ← hLap]
  exact mul_nonneg (sq_nonneg _) (hU x hx)

end MolecularGround.Fractional.ReciprocalCrossing
