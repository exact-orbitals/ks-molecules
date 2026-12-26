module

public import MolecularGround.Analysis.ContinuumNonnegativeSpectralAtoms
public import MolecularGround.Analysis.StieltjesInversion

/-!
# A pairing without a jump across the positive axis is zero

Let `B` be the inverse of `h + c`. The finite pairing `∑ i, ⟨g i, (h - z)⁻¹ f i⟩` is a combination
of Stieltjes transforms of the energy measures of `g i ± f i` and `g i ± I f i`. If these measures
cancel on `(-∞, 0)`, if `0` is no eigenvalue of `h`, and if the pairing has no jump across `(0, ∞)`,
then `∑ i, ⟨g i, f i⟩ = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

public section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The mass of the energy measure of `u` is the square of the length of `u`. -/
theorem continuumEnergyMeasure_real_univ (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) (u : H) :
    (((continuumEnergyMeasure B hB c u).real univ : ℝ) : ℂ) = inner ℂ u u := by
  have h1 : (continuumEnergyMeasure B hB c u).real univ =
      (continuumSpectralMeasure B hB u).real univ :=
    map_measureReal_apply ((continuumEnergyMap_measurable c).comp measurable_subtype_coe) .univ
  have h2 := continuumSpectralMeasure_continuous_integral B hB u (fun _ => 1) continuous_const
  rw [cfc_const_one ℝ B, integral_const, smul_eq_mul, mul_one] at h2
  rw [h1, h2, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- If the pairing of the resolvent has no jump across the positive axis, and the energy measures
cancel on `(-∞, 0)`, and if `c⁻¹` is no eigenvalue of `B`, then the pairing itself is zero. -/
theorem sum_inner_eq_zero_of_jump (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hinj : Function.Injective B) (c : ℝ) {M : ℕ} (g f : Fin M → H)
    (hzero : Function.Injective (B - c⁻¹ • ContinuousLinearMap.id ℂ H))
    (hneg : (∑ i, continuumEnergyMeasure B hB c (g i + f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - f i)).restrict (Iio 0))
    (hnegi : (∑ i, continuumEnergyMeasure B hB c (g i + Complex.I • f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - Complex.I • f i)).restrict (Iio 0))
    {Φ : ℂ → ℂ}
    (hΦ : ∀ (z : ℂ) (hz : z.im ≠ 0), Φ z =
      continuumPairing g f (continuumBoundedResolvent B hB ((c : ℂ) + z) (by simpa using hz)))
    (hjump : TendstoLocallyUniformlyOn
      (fun (ε x : ℝ) => Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)) 0 (𝓝[>] 0) (Ioi 0)) :
    ∑ i, inner ℂ (g i) (f i) = 0 := by
  have (u : H) : IsFiniteMeasure (continuumEnergyMeasure B hB c u) :=
    continuumEnergyMeasure_finite B hB c u
  have hatom (u : H) : continuumEnergyMeasure B hB c u {0} = 0 := by
    rw [← measureReal_eq_zero_iff, continuumEnergyMeasure_atom, zero_add, measureReal_def,
      continuumSpectralMeasure_no_atom B hB c⁻¹ hzero u, ENNReal.toReal_zero]
  let u : Fin 4 → Fin M → H := ![fun i => g i + f i, fun i => g i - f i,
    fun i => g i + Complex.I • f i, fun i => g i - Complex.I • f i]
  let μ (k : Fin 4) : Measure ℝ := ∑ i, continuumEnergyMeasure B hB c (u k i)
  have hreal (s : Set ℝ) (u : Fin M → H) :
      (∑ i, continuumEnergyMeasure B hB c (u i)).real s =
        ∑ i, (continuumEnergyMeasure B hB c (u i)).real s := by
    rw [measureReal_def, sum_apply, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
    rfl
  have h := sum_measureReal_univ_eq_zero_of_jump μ ![1 / 4, -1 / 4, -Complex.I / 4, Complex.I / 4]
    (Φ := Φ) (fun z hz => ?_) hjump (fun k => ?_) ?_
  · simp only [Fin.sum_univ_four, μ, u, Matrix.cons_val, hreal, Complex.ofReal_sum,
      continuumEnergyMeasure_real_univ] at h
    rw [← h]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := continuum_complex_quadratic_polarization (ContinuousLinearMap.id ℂ H) (g i) (f i)
    simp only [ContinuousLinearMap.id_apply] at h
    rw [h]
    ring
  · have hint (u : H) : Integrable (fun s : ℝ => ((s : ℂ) - z)⁻¹)
        (continuumEnergyMeasure B hB c u) :=
      .of_bound (continuumPhysicalKernel_continuous z hz).aestronglyMeasurable |z.im|⁻¹
        (.of_forall (continuumPhysicalKernel_norm_le z hz))
    simp only [Fin.sum_univ_four, μ, u, Matrix.cons_val]
    simp_rw [integral_finsetSum_measure fun i _ => hint _]
    rw [hΦ z hz, continuumPairing]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [continuumEnergyMeasure_resolvent_cross B hB hinj c _ _ z hz]
    simp only [continuumPhysicalKernel]
    ring
  · simp [μ, sum_apply, hatom]
  · have h1 := congrArg (fun m : Measure ℝ => m.real univ) hneg
    have h2 := congrArg (fun m : Measure ℝ => m.real univ) hnegi
    simp only [measureReal_restrict_apply_univ] at h1 h2
    simp only [Fin.sum_univ_four, μ, u, Matrix.cons_val, h1, h2]
    ring

/-- The conclusion of `Continuum` for one molecule, if the pairing of the resolvent has no jump
across the positive axis. -/
theorem sum_integral_inner_eq_zero_of_jump (hReduced : ReducedInverse) (hLev : OneElectronLevels)
    (mol : Molecule) (hn : 0 < mol.numNuclei) {c : ℝ} (hc : c ≠ 0)
    (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ, (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0)
    {Φ : ℂ → ℂ}
    (hΦ : ∀ (z : ℂ) (hz : z.im ≠ 0), Φ z =
      continuumPairing (fun i => (hg i).toLp (g i)) (fun i => (hf i).toLp (f i))
        (continuumBoundedResolvent B hB.isPositive.isSelfAdjoint ((c : ℂ) + z)
          (by simpa using hz)))
    (hjump : TendstoLocallyUniformlyOn
      (fun (ε x : ℝ) => Φ (x + ε * Complex.I) - Φ (x - ε * Complex.I)) 0 (𝓝[>] 0) (Ioi 0)) :
    ∑ i, ∫ y, inner ℂ (g i y) (f i y) = 0 := by
  have hneg := continuum_negative_sum_eq_zero hReduced hLev mol c B hB g f hg hf hzero
  rw [← continuumPairing_id_toLp g f hg hf, continuumPairing_id]
  refine sum_inner_eq_zero_of_jump B hB.isPositive.isSelfAdjoint
    (continuumShiftedInverse_injective mol c B hB.eq_iff) c _ _ ?_ hneg.1 hneg.2 hΦ hjump
  refine (injective_iff_map_eq_zero _).2 fun U hU => ?_
  have hU : B U = c⁻¹ • U := sub_eq_zero.1 hU
  have h : B ((c : ℂ) • U) = U := by
    rw [map_smul, hU]
    exact smul_inv_smul₀ hc U
  refine continuumMolecular_shifted_noZero mol c
    (fun u hu => continuumNonnegativeWeakEigen_zero mol hn 0 le_rfl c B hB u (by simpa using hu))
    (continuum_oneElectron_test_memLp mol) U fun η hη => ?_
  rw [(hB.eq_iff _ _).1 h η hη, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul (c : ℂ) U] with y hy
  rw [hy, Pi.smul_apply, smul_comm]

end MolecularGround
