module

public import MolecularGround.Analysis.ContinuumJump
public import MolecularGround.Proofs.SheetJump

/-!
# The conclusion of `Continuum` from two sheets

`continuumAggregateStieltjes B hB c g f` is the pairing `∑ i, ⟨g i, (h - z)⁻¹ f i⟩`, continued
through the negative axis. It is at most a constant times `1 / |z|` for `Re z ≤ 0`, and complex
conjugation exchanges `g` and `f`. So it has no jump across the positive axis, if it has a sheet and
continues across this axis for `g, f` and for `f, g`.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace Real

public section

namespace MolecularGround

/-- For `Re z ≤ 0` the Stieltjes transform of a measure on `[0, ∞)` is at most the mass of the
measure divided by `|z|`. -/
theorem norm_mul_integral_physicalKernel_le (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : z.re ≤ 0) : ‖z * ∫ x in Ici (0 : ℝ), continuumPhysicalKernel z x ∂μ‖ ≤ μ.real univ := by
  rw [← integral_const_mul]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have h1 : ‖z‖ ≤ ‖(x : ℂ) - z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [mul_nonneg (mem_Ici.1 hx) (neg_nonneg.2 hz), sq_nonneg x]
    rw [continuumPhysicalKernel, ← div_eq_mul_inv, norm_div]
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  · rw [one_mul, measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `|z Φ(z)|` is bounded for `Re z ≤ 0`, where `Φ` is the pairing of the resolvent. -/
theorem exists_norm_mul_continuumAggregateStieltjes_le (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) {M : ℕ} (g f : Fin M → H) :
    ∃ C, ∀ z : ℂ, z.re ≤ 0 → ‖z * continuumAggregateStieltjes B hB c g f z‖ ≤ C := by
  let m (u : Fin M → H) := ∑ i, (continuumEnergyMeasure B hB c (u i)).real univ
  have h1 (u : Fin M → H) {z : ℂ} (hz : z.re ≤ 0) : ‖z * ∑ i, ∫ x in Ici (0 : ℝ),
      continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (u i)‖ ≤ m u := by
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    have := continuumEnergyMeasure_finite B hB c (u i)
    exact norm_mul_integral_physicalKernel_le _ hz
  refine ⟨(m (fun i => g i + f i) + m fun i => g i - f i) / 4 +
    (m (fun i => g i + Complex.I • f i) + m fun i => g i - Complex.I • f i) / 4, fun z hz => ?_⟩
  unfold continuumAggregateStieltjes
  rw [mul_sub, mul_div_assoc', mul_div_assoc', mul_left_comm, mul_sub z, mul_sub z]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (h1 _ hz) (h1 _ hz)))
      (by norm_num)
  · rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_I, one_mul]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (h1 _ hz) (h1 _ hz)))
      (by norm_num)

/-- A phase does not change the energy measure. -/
theorem continuumEnergyMeasure_smul (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) {a : ℂ}
    (ha : ‖a‖ = 1) (u : H) :
    continuumEnergyMeasure B hB c (a • u) = continuumEnergyMeasure B hB c u := by
  have h1 : continuumSpectralFunctional B hB (a • u) = continuumSpectralFunctional B hB u := by
    ext f
    rw [continuumSpectralFunctional_apply, continuumSpectralFunctional_apply, map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ha]
    simp
  rw [continuumEnergyMeasure, continuumEnergyMeasure, continuumSpectralMeasure,
    continuumSpectralMeasure, h1]

theorem continuumEnergyMeasure_sub_comm (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) (f g : H) :
    continuumEnergyMeasure B hB c (f - g) = continuumEnergyMeasure B hB c (g - f) := by
  rw [← continuumEnergyMeasure_smul B hB c (a := -1) (by simp)]
  simp

theorem continuumEnergyMeasure_add_I_smul (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ)
    (f g : H) : continuumEnergyMeasure B hB c (f + Complex.I • g) =
      continuumEnergyMeasure B hB c (g - Complex.I • f) := by
  rw [← continuumEnergyMeasure_smul B hB c Complex.norm_I (g - _), smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

/-- Complex conjugation exchanges the two families in the pairing of the resolvent. -/
theorem conj_continuumAggregateStieltjes (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) {M : ℕ}
    (g f : Fin M → H) (z : ℂ) : conj (continuumAggregateStieltjes B hB c g f (conj z)) =
      continuumAggregateStieltjes B hB c f g z := by
  have h1 (μ : Measure ℝ) : conj (∫ x in Ici (0 : ℝ), continuumPhysicalKernel (conj z) x ∂μ) =
      ∫ x in Ici (0 : ℝ), continuumPhysicalKernel z x ∂μ := by
    rw [← integral_conj]
    simp [continuumPhysicalKernel]
  have h2 (i : Fin M) : f i + g i = g i + f i := add_comm _ _
  simp only [continuumAggregateStieltjes, map_sub, map_div₀, map_mul, map_sum, h1, h2,
    continuumEnergyMeasure_sub_comm B hB c (f _), continuumEnergyMeasure_add_I_smul,
    Complex.conj_I, map_ofNat]
  ring

/-- The conclusion of `Continuum` for one molecule, if the pairing of the resolvent has a sheet and
continues across the positive axis, for `g, f` and for `f, g`. -/
theorem sum_integral_inner_eq_zero_of_sheets (hReduced : ReducedInverse) (hLev : OneElectronLevels)
    (mol : Molecule) (hn : 0 < mol.numNuclei) {c : ℝ} (hc : c ≠ 0)
    (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ, (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0)
    {δ β₁ x₁ M₁ c₁ β₂ x₂ M₂ c₂ : ℝ} {A₁ A₂ : ℂ → ℂ} (hδ : 0 < δ) (hδ' : δ < π / 2)
    (hβ₁ : π / 2 < β₁) (hβ₂ : π / 2 < β₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : IsSheet (continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c
      (fun i => (hg i).toLp (g i)) fun i => (hf i).toLp (f i)) A₁ δ β₁ x₁ M₁ c₁)
    (h₂ : IsSheet (continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c
      (fun i => (hf i).toLp (f i)) fun i => (hg i).toLp (g i)) A₂ δ β₂ x₂ M₂ c₂)
    (hΨ₁ : ContinuesAcross (continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c
      (fun i => (hg i).toLp (g i)) fun i => (hf i).toLp (f i)))
    (hΨ₂ : ContinuesAcross (continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c
      (fun i => (hf i).toLp (f i)) fun i => (hg i).toLp (g i))) :
    ∑ i, ∫ y, inner ℂ (g i y) (f i y) = 0 := by
  have hneg := continuum_negative_sum_eq_zero hReduced hLev mol c B hB g f hg hf hzero
  obtain ⟨C, hC⟩ := exists_norm_mul_continuumAggregateStieltjes_le B hB.isPositive.isSelfAdjoint c
    (fun i => (hg i).toLp (g i)) fun i => (hf i).toLp (f i)
  have hconj := funext (conj_continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c
    (fun i => (hg i).toLp (g i)) fun i => (hf i).toLp (f i))
  rw [← hconj] at h₂ hΨ₂
  exact sum_integral_inner_eq_zero_of_jump hReduced hLev mol hn hc B hB g f hg hf hzero
    (continuumAggregateStieltjes_eq_resolvent B hB.isPositive.isSelfAdjoint
      (continuumShiftedInverse_injective mol c B hB.eq_iff) c _ _ hneg.1 hneg.2)
    (tendsto_jump_of_sheets hδ hδ' hβ₁ hβ₂ hc₁ hc₂
      (continuumAggregateStieltjes_analytic B hB.isPositive.isSelfAdjoint c _ _).differentiableOn
      (fun z hz => hC z hz.le) h₁ h₂ hΨ₁ hΨ₂)

end MolecularGround
