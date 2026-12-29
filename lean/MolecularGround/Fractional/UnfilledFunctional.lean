module

public import MolecularGround.Fractional.OrbitalEquations
public import MolecularGround.Fractional.UnfilledFactorSplit
public import MolecularGround.Analysis.CompactVariations
public import MolecularGround.Fractional.WeakLaplacianL1Pairing

/-!
# The supporting functional on the unfilled density

Use the kinetic factor of the rotated matrix. Its filled projection is kept
fixed in the trial, so the linear contribution comes from the residual.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

abbrev OrbitalFactorSpace := Lp ℝ 2 (volume : Measure R3)

/-- The kinetic and supporting-functional data for one rotated minimizer. -/
structure UnfilledFunctionalData {N : ℝ} (ρ : R3 → ℝ) (X : DensityMatrix ℝ N)
    (T : ℝ) (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) (F : Finset ℕ) where
  gradients : ℕ → Fin 3 → R3 → ℝ
  vectors : ℕ → OrbitalFactorSpace
  factor : R3 → OrbitalFactorSpace
  derivative : Fin 3 → R3 → OrbitalFactorSpace
  orbitalGradient : ∀ i, X.occupation i ≠ 0 → HasH1Gradient (X.orbital i) (gradients i)
  kinetic : IsFactor factor derivative ρ T
  ortho : ∀ i ∈ F, ∀ j ∈ F, ⟪vectors i, vectors j⟫_ℝ = if i = j then 1 else 0
  coordinates : ∀ᵐ x, ∀ i, ⟪vectors i, factor x⟫_ℝ = √(X.occupation i) * X.orbital i x ∧
    ∀ a, ⟪vectors i, derivative a x⟫_ℝ = √(X.occupation i) * gradients i a x
  functional : ∀ u du, IsRelativeVariation ρ u du →
    let P := filledProjection F vectors
    let U := fun x => factor x - P (factor x)
    let G₀ := fun a x => derivative a x - P (derivative a x)
    let p := fun x => 1 - ∑ i ∈ F, 2 * (X.orbital i x ^ 2 / ρ x)
    2 * ℓ (fun x => u x * p x) =
      ∑ a, ∫ x, (u x * ‖G₀ a x‖ ^ 2 + du a x * ⟪G₀ a x, U x⟫_ℝ)

/-- The all-mass supporting inequality survives rotation because the base
density and kinetic value are unchanged. Apply it to the actual unfilled
factor, with no assumption on the number of occupied orbitals. -/
theorem exists_unfilledFunctionalData {N T : ℝ} {ρ : R3 → ℝ} {γ X : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {F : Finset ℕ} {ε : ℕ → ℝ} {ds : Fin 3 → R3 → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x)
    (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (support : SupportsKineticEnergy ρ γ T ℓ) (hX : SolvesZeroGaugeEquations ρ X T q F ε) :
    Nonempty (UnfilledFunctionalData ρ X T ℓ F) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology OrbitalFactorSpace := inferInstance
  have hs₀ (x : R3) : 0 < √(ρ x) := Real.sqrt_pos.2 (hρ₀ x)
  have hsρ (x : R3) : (√(ρ x)) ^ 2 = ρ x := Real.sq_sqrt (hρ₀ x).le
  obtain ⟨g, hg, hT⟩ := hX.least.2.1
  obtain ⟨e, U, G, hfactor, he, hcoord, hsum, -⟩ := X.exists_factor_of_gradient hX.least.1 hg hT
  have hF0 (i : ℕ) (hi : i ∈ F) : X.occupation i ≠ 0 := by
    rw [(hX.filled i).1 hi]
    norm_num
  have heF : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := by
    intro i hi j _
    rw [he i j]
    simp [hF0 i hi]
  have hφ (i : ℕ) (hi : i ∈ F) : ∀ᵐ x, X.orbital i x ^ 2 ≤ ρ x := by
    filter_upwards [hX.least.1] with x hx
    have hh := le_hasSum hx i fun j _ => mul_nonneg (X.occupation_nonneg j) (sq_nonneg _)
    rw [(hX.filled i).1 hi, Real.norm_eq_abs, sq_abs] at hh
    linarith [sq_nonneg (X.orbital i x)]
  let p := fun x => 1 - ∑ i ∈ F, 2 * (X.orbital i x ^ 2 / ρ x)
  obtain ⟨dp, hp⟩ := exists_unfilledFraction_variation hρ hρ₀ hs hρ.sqrt hs₀ hsρ F
    (fun i hi => hg i (hF0 i hi)) hφ
  have hsupport : SupportsKineticEnergy ρ X T ℓ := ⟨hX.least, support.bounded, support.support⟩
  refine ⟨⟨g, e, U, G, hg, hfactor, heF, hcoord, ?_⟩⟩
  intro u du hu
  obtain ⟨g₁, h₁⟩ := exists_relativeVariation_mul hρ hρ₀ hs hρ.sqrt hs₀ hsρ hu hp
  change IsRelativeVariation ρ (fun x => u x * p x) g₁ at h₁
  obtain ⟨g₂, h₂⟩ := exists_relativeVariation_mul hρ hρ₀ hs hρ.sqrt hs₀ hsρ hu h₁
  have h₂' : IsRelativeVariation ρ (fun x => u x ^ 2 * p x) g₂ := by
    simpa only [pow_two, mul_assoc] using h₂
  obtain ⟨trials⟩ := exists_unfilledTrials_of_densityFactor X hρ hρ₀ hu hfactor hX.filled heF
    (hcoord.mono fun _ hx i => (hx i).1) hsum
  refine (trials.functional_eq hsupport (fun x => (hρ₀ x).le) hρ.aestronglyMeasurable h₁ h₂').trans ?_
  dsimp only
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae (ae_of_all _ fun x => ?_)
  exact unfilled_factor_linear_eq heF (U x) (G a x) (u x) (du a x)

/-- Add the filled terms using the occupied orbital equations tested with
each orbital multiplied by the same relative variation. -/
theorem UnfilledFunctionalData.functional_add_filled {N T : ℝ} {ρ u : R3 → ℝ}
    {du : Fin 3 → R3 → ℝ} {γ X : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {F : Finset ℕ} {ε : ℕ → ℝ} (d : UnfilledFunctionalData ρ X T ℓ F)
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hu : IsRelativeVariation ρ u du)
    (hX : SolvesZeroGaugeEquations ρ X T q F ε) (hq : IsSupportedEnergyForm ρ γ ℓ q) :
    let P := filledProjection F d.vectors
    let U := fun x => d.factor x - P (d.factor x)
    let G₀ := fun a x => d.derivative a x - P (d.derivative a x)
    ℓ u = (1 / 2) * (∑ a, ∫ x, u x * ‖G₀ a x‖ ^ 2 + du a x * ⟪G₀ a x, U x⟫_ℝ) +
      ∑ i ∈ F, 2 * ((1 / 2) * (∫ x, ∑ a, (u x * d.gradients i a x +
        du a x * X.orbital i x) * d.gradients i a x) -
        ε i * ∫ x, u x * X.orbital i x ^ 2) := by
  dsimp only
  let p := fun x => 1 - ∑ i ∈ F, 2 * (X.orbital i x ^ 2 / ρ x)
  have hsplit : u = (fun x => u x * p x) + ∑ i ∈ F, (2 : ℝ) •
      (fun x => (u x * X.orbital i x) * X.orbital i x / ρ x) := by
    funext x
    have hh : (∑ i ∈ F, u x * (2 * (X.orbital i x ^ 2 / ρ x))) =
        ∑ i ∈ F, 2 * ((u x * X.orbital i x) * X.orbital i x / ρ x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [p, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_one, Finset.mul_sum, hh, sub_add_cancel]
  have hFilled i (hi : i ∈ F) :
      ℓ (fun x => (u x * X.orbital i x) * X.orbital i x / ρ x) =
        (1 / 2) * (∫ x, ∑ a, (u x * d.gradients i a x + du a x * X.orbital i x) *
          d.gradients i a x) - ε i * ∫ x, u x * X.orbital i x ^ 2 := by
    have hzero : X.occupation i ≠ 0 := by rw [(hX.filled i).1 hi]; norm_num
    obtain ⟨M, hM⟩ := (hX.domain i hzero).2
    let L := (eLpNorm u ∞ volume).toReal
    have hbound : ∀ᵐ x, (u x * X.orbital i x) ^ 2 ≤ L ^ 2 * M * ρ x := by
      filter_upwards [hu.abs_le, hM] with x hx hy
      have hx' : u x ^ 2 ≤ L ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
      rw [mul_pow, mul_assoc]
      exact mul_le_mul hx' hy (sq_nonneg _) (sq_nonneg _)
    have hφ := d.orbitalGradient i hzero
    have hprod := hu.hasH1Gradient_mul hρ hρ₀ hφ hM
    have hroot : (fun x => u x * X.orbital i x) ∈ rootDomain ρ :=
      ⟨⟨_, hprod⟩, _, hbound⟩
    have heq := hX.equation i hzero _ hroot
    rw [hq.formula _ hroot _ (hX.domain i hzero) _ _ hprod hφ] at heq
    simp only [pow_two, mul_assoc] at heq ⊢
    linarith
  conv_lhs => rw [hsplit]
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  have he : ∑ i ∈ F, 2 * ℓ (fun x => (u x * X.orbital i x) * X.orbital i x / ρ x) =
      ∑ i ∈ F, 2 * ((1 / 2) * (∫ x, ∑ a, (u x * d.gradients i a x +
        du a x * X.orbital i x) * d.gradients i a x) - ε i * ∫ x, u x * X.orbital i x ^ 2) := by
    exact Finset.sum_congr rfl fun i hi => congrArg (2 * ·) (hFilled i hi)
  rw [he]
  have hf := d.functional u du hu
  dsimp only at hf
  change 2 * ℓ (fun x => u x * p x) = _ at hf
  linarith

/-- The inner product splits into its residual and finite filled terms. -/
private theorem factor_inner_split {F : Finset ℕ} {e : ℕ → OrbitalFactorSpace}
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (a b : OrbitalFactorSpace) :
    let P := filledProjection F e
    ⟪a, b⟫_ℝ = ⟪a - P a, b - P b⟫_ℝ + ∑ i ∈ F, ⟪e i, a⟫_ℝ * ⟪e i, b⟫_ℝ := by
  dsimp only
  let P := filledProjection F e
  have hp : ⟪P a, P b⟫_ℝ = ∑ i ∈ F, ⟪e i, a⟫_ℝ * ⟪e i, b⟫_ℝ := by
    have ha := filledProjection_apply F e a
    change ⟪P a, P b⟫_ℝ = _
    calc
      _ = ⟪∑ i ∈ F, ⟪e i, a⟫_ℝ • e i, P b⟫_ℝ := congrArg (fun x => ⟪x, P b⟫_ℝ) ha
      _ = _ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [real_inner_smul_left, inner_filledProjection he hi]
  have h₁ := filledProjection_inner_residual he a b
  have h₂ := filledProjection_inner_residual he b a
  rw [inner_sub_right] at h₁ h₂
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ← hp]
  change ⟪P a, b⟫_ℝ - ⟪P a, P b⟫_ℝ = 0 at h₁
  change ⟪P b, a⟫_ℝ - ⟪P b, P a⟫_ℝ = 0 at h₂
  change ⟪a, b⟫_ℝ = ⟪a, b⟫_ℝ - ⟪a, P b⟫_ℝ - (⟪P a, b⟫_ℝ - ⟪P a, P b⟫_ℝ) + ⟪P a, P b⟫_ℝ
  rw [← real_inner_comm (P b) a, ← real_inner_comm (P b) (P a)] at h₂
  linarith

/-- Express the supporting functional using the full kinetic factor and the
finite sum of filled orbital energies. -/
theorem UnfilledFunctionalData.functional_full {N T : ℝ} {ρ u : R3 → ℝ}
    {du : Fin 3 → R3 → ℝ} {γ X : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {F : Finset ℕ} {ε : ℕ → ℝ} (d : UnfilledFunctionalData ρ X T ℓ F)
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hu : IsRelativeVariation ρ u du)
    (hX : SolvesZeroGaugeEquations ρ X T q F ε) (hq : IsSupportedEnergyForm ρ γ ℓ q) :
    ℓ u = (1 / 2) * (∑ a, ∫ x, u x * ‖d.derivative a x‖ ^ 2 +
      du a x * ⟪d.derivative a x, d.factor x⟫_ℝ) -
      ∑ i ∈ F, 2 * ε i * ∫ x, u x * X.orbital i x ^ 2 := by
  let P := filledProjection F d.vectors
  let U := fun x => d.factor x - P (d.factor x)
  let G₀ := fun a x => d.derivative a x - P (d.derivative a x)
  let C := fun i a x => (u x * d.gradients i a x + du a x * X.orbital i x) * d.gradients i a x
  let R := fun a x => u x * ‖G₀ a x‖ ^ 2 + du a x * ⟪G₀ a x, U x⟫_ℝ
  have hiC (i : ℕ) (hi : i ∈ F) (a : Fin 3) : Integrable (C i a) volume := by
    have hn : X.occupation i ≠ 0 := by rw [(hX.filled i).1 hi]; norm_num
    obtain ⟨_, hb⟩ := (hX.domain i hn).2
    have hg := d.orbitalGradient i hn
    have hp := hu.hasH1Gradient_mul hρ hρ₀ hg hb
    exact (hp.memLp_gradient a).integrable_mul (hg.memLp_gradient a)
  have hiR (a : Fin 3) : Integrable (R a) volume := by
    let Q : OrbitalFactorSpace →L[ℝ] OrbitalFactorSpace := ContinuousLinearMap.id ℝ _ - P
    have hQ := d.kinetic.gradient.clm Q
    have hdom : ∀ᵐ x, ‖U x‖ ^ 2 ≤ ρ x := by
      filter_upwards [d.kinetic.density] with x hx
      have hpy := filledProjection_pythagoras d.ortho (d.factor x)
      rw [hx] at hpy
      dsimp only [U]
      linarith [sq_nonneg ‖P (d.factor x)‖]
    have hm := unfilled_product_gradient hu hρ hρ₀ hQ hdom
    refine (integrable_inner_of_memLp (hQ.memLp_gradient a) (hm.memLp_gradient a)).congr
      (ae_of_all _ fun x => ?_)
    dsimp only [R]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rfl
  have hpoint (a : Fin 3) : ∀ᵐ x,
      u x * ‖d.derivative a x‖ ^ 2 + du a x * ⟪d.derivative a x, d.factor x⟫_ℝ =
        R a x + 2 * ∑ i ∈ F, C i a x := by
    filter_upwards [d.coordinates] with x hx
    have h₁ := factor_inner_split d.ortho (d.derivative a x) (d.factor x)
    have h₂ := factor_inner_split d.ortho (d.derivative a x) (d.derivative a x)
    dsimp only at h₁ h₂
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₂
    rw [h₁, h₂]
    simp only [R, G₀, U, P, mul_add, Finset.mul_sum]
    have heq : ∑ i ∈ F, u x * (⟪d.vectors i, d.derivative a x⟫_ℝ *
        ⟪d.vectors i, d.derivative a x⟫_ℝ) + ∑ i ∈ F, du a x *
        (⟪d.vectors i, d.derivative a x⟫_ℝ * ⟪d.vectors i, d.factor x⟫_ℝ) =
        ∑ i ∈ F, 2 * C i a x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(hx i).1, (hx i).2 a, (hX.filled i).1 hi]
      calc
        _ = (√(2 : ℝ)) ^ 2 * C i a x := by dsimp only [C]; ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hsum : (∑ a, ∫ x, u x * ‖d.derivative a x‖ ^ 2 +
      du a x * ⟪d.derivative a x, d.factor x⟫_ℝ) =
        (∑ a, ∫ x, R a x) + 2 * ∑ i ∈ F, ∫ x, ∑ a, C i a x := by
    have ha (a : Fin 3) : (∫ x, u x * ‖d.derivative a x‖ ^ 2 +
        du a x * ⟪d.derivative a x, d.factor x⟫_ℝ) =
          (∫ x, R a x) + 2 * ∑ i ∈ F, ∫ x, C i a x := by
      rw [integral_congr_ae (hpoint a)]
      have hI := integral_add (hiR a)
        ((integrable_finsetSum F (fun i hi => hiC i hi a)).const_mul 2)
      simpa only [Pi.add_def, integral_const_mul, integral_finsetSum _ (fun i hi => hiC i hi a)]
        using hI
    simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (integral_finsetSum _ fun a _ => hiC i hi a).symm
  rw [hsum, d.functional_add_filled hρ hρ₀ hu hX hq]
  change (1 / 2 : ℝ) * (∑ a, ∫ x, R a x) +
      ∑ i ∈ F, 2 * ((1 / 2) * (∫ x, ∑ a, C i a x) - ε i * ∫ x, u x * X.orbital i x ^ 2) = _
  have heq : ∑ i ∈ F, 2 * ((1 / 2) * (∫ x, ∑ a, C i a x) -
      ε i * ∫ x, u x * X.orbital i x ^ 2) =
        (∑ i ∈ F, ∫ x, ∑ a, C i a x) - ∑ i ∈ F, 2 * ε i * ∫ x, u x * X.orbital i x ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  ring

/-- On compact relative variations the supporting functional is integration
against the scalar potential in the zero Fermi gauge. -/
theorem UnfilledFunctionalData.functional_eq_potential {N T : ℝ} {ρ u l : R3 → ℝ}
    {du : Fin 3 → R3 → ℝ} {γ X : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {F : Finset ℕ} {ε : ℕ → ℝ} (d : UnfilledFunctionalData ρ X T ℓ F)
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hu : IsRelativeVariation ρ u du)
    (hX : SolvesZeroGaugeEquations ρ X T q F ε) (hq : IsSupportedEnergyForm ρ γ ℓ q)
    (hl : IsWeakLaplacian ρ l)
    (hc : HasCompactSupport u) :
    ℓ u = -∫ x, (l x / 4 - (1 / 2) * (∑ a, ‖d.derivative a x‖ ^ 2) +
      ∑ i ∈ F, 2 * ε i * X.orbital i x ^ 2) / ρ x * (ρ x * u x) := by
  let τ := fun x => (1 / 2 : ℝ) * ∑ a, ‖d.derivative a x‖ ^ 2
  let e := fun x => ∑ i ∈ F, 2 * ε i * X.orbital i x ^ 2
  have hu₁ := hu.hasH1Gradient hρ hρ₀ hc
  have hLap := hl.integral_gradient_eq_of_bounded hρ d.kinetic.gradient d.kinetic.density
    hu₁ hu.bounded hc
  have hm := unfilled_product_gradient hu hρ hρ₀ d.kinetic.gradient (d.kinetic.density.mono fun _ hx => hx.le)
  have ig (a : Fin 3) : Integrable (fun x => u x * ‖d.derivative a x‖ ^ 2) volume :=
    ((d.kinetic.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero).bdd_mul
      hu.locallyIntegrable_self.aestronglyMeasurable hu.abs_le
  have ic (a : Fin 3) : Integrable (fun x => du a x * ⟪d.derivative a x, d.factor x⟫_ℝ) volume := by
    have hmul : MemLp (fun x => du a x • d.factor x) 2 volume := by
      have hz := (hm.memLp_gradient a).sub (hu.bounded.smul (d.kinetic.gradient.memLp_gradient a))
      have heq : (fun x => u x • d.derivative a x + du a x • d.factor x) -
          u • d.derivative a = fun x => du a x • d.factor x := by
        funext x
        change u x • d.derivative a x + du a x • d.factor x - u x • d.derivative a x = _
        exact add_sub_cancel_left _ _
      rwa [heq] at hz
    exact (integrable_inner_of_memLp (d.kinetic.gradient.memLp_gradient a) hmul).congr
      (ae_of_all _ fun _ => real_inner_smul_right _ _ _)
  have ie (i : ℕ) (hi : i ∈ F) : Integrable (fun x => u x * X.orbital i x ^ 2) volume := by
    have hn : X.occupation i ≠ 0 := by rw [(hX.filled i).1 hi]; norm_num
    exact (X.memLp i hn).integrable_sq.bdd_mul hu.locallyIntegrable_self.aestronglyMeasurable hu.abs_le
  have il : Integrable (fun x => u x * l x) volume := by
    simpa only [mul_comm (l _)] using integrable_mul_of_bounded hl.locallyIntegrable hu.bounded hc
  have hτ : (∫ x, u x * τ x) = (1 / 2) * ∑ a, ∫ x, u x * ‖d.derivative a x‖ ^ 2 := by
    have hh : (fun x => u x * τ x) = fun x => (1 / 2 : ℝ) * ∑ a, u x * ‖d.derivative a x‖ ^ 2 := by
      funext x
      dsimp [τ]
      rw [← Finset.mul_sum]
      ring
    rw [hh, integral_const_mul, integral_finsetSum _ fun a _ => ig a]
  have he : (∫ x, u x * e x) = ∑ i ∈ F, 2 * ε i * ∫ x, u x * X.orbital i x ^ 2 := by
    have hh : (fun x => u x * e x) = fun x => ∑ i ∈ F, (2 * ε i) * (u x * X.orbital i x ^ 2) := by
      funext x
      dsimp [e]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hh, integral_finsetSum _ (fun i hi => (ie i hi).const_mul _)]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have iτ : Integrable (fun x => u x * τ x) volume := by
    refine ((integrable_finsetSum Finset.univ (fun a _ => ig a)).const_mul (1 / 2)).congr
      (ae_of_all _ fun x => ?_)
    dsimp only [τ]
    rw [← Finset.mul_sum]
    ring
  have ie' : Integrable (fun x => u x * e x) volume := by
    simp only [e, Finset.mul_sum]
    refine integrable_finsetSum _ (fun i hi => ((ie i hi).const_mul (2 * ε i)).congr ?_)
    exact ae_of_all _ fun x => by dsimp only; ring
  have hall := d.functional_full hρ hρ₀ hu hX hq
  simp_rw [integral_add (ig _) (ic _), Finset.sum_add_distrib] at hall
  rw [hLap, ← he] at hall
  rw [hall]
  have hI : (∫ x, (l x / 4 - τ x + e x) / ρ x * (ρ x * u x)) =
      (1 / 4) * (∫ x, u x * l x) - (∫ x, u x * τ x) + (∫ x, u x * e x) := by
    calc
      _ = ∫ x, (1 / 4 : ℝ) * (u x * l x) - u x * τ x + u x * e x := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        field_simp [(hρ₀ x).ne']
      _ = _ := by
        have h₁ := integral_add ((il.const_mul (1 / 4)).sub iτ) ie'
        have h₂ := integral_sub (il.const_mul (1 / 4)) iτ
        simp only [Pi.sub_def, integral_const_mul] at h₁ h₂
        rw [h₁, h₂]
  change _ = -(∫ x, (l x / 4 - τ x + e x) / ρ x * (ρ x * u x))
  rw [hI]
  linarith

/-- The identified scalar potential is locally integrable and bounded above
on compact sets. The compact functional identity pairs bounded Sobolev tests
with the locally integrable weak Laplacian. -/
theorem UnfilledFunctionalData.exists_localPotential {N T : ℝ} {ρ l : R3 → ℝ}
    {γ X : DensityMatrix ℝ N} {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ}
    {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {F : Finset ℕ} {ε : ℕ → ℝ} (d : UnfilledFunctionalData ρ X T ℓ F)
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x)
    (hX : SolvesZeroGaugeEquations ρ X T q F ε) (hq : IsSupportedEnergyForm ρ γ ℓ q)
    (hl : IsWeakLaplacian ρ l)
    (hlUpper : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → l x ≤ C * ρ x) :
    ∃ v : R3 → ℝ, LocallyIntegrable v volume ∧
      (∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) ∧
      ∀ u du, IsRelativeVariation ρ u du → HasCompactSupport u →
        ℓ u = -∫ x, v x * (ρ x * u x) := by
  let τ := fun x => (1 / 2 : ℝ) * ∑ a, ‖d.derivative a x‖ ^ 2
  let e := fun x => ∑ i ∈ F, 2 * ε i * X.orbital i x ^ 2
  let v := fun x => (l x / 4 - τ x + e x) / ρ x
  refine ⟨v, ?_, ?_, fun u du hu hc => d.functional_eq_potential hρ hρ₀ hu hX hq hl hc⟩
  · have hτ : Integrable τ volume := (integrable_finsetSum Finset.univ
      (fun a _ => (d.kinetic.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero)).const_mul _
    have he : Integrable e volume := by
      refine integrable_finsetSum F fun i hi => ?_
      have hn : X.occupation i ≠ 0 := by rw [(hX.filled i).1 hi]; norm_num
      exact (X.memLp i hn).integrable_sq.const_mul _
    have h₁ : LocallyIntegrable (fun x => l x / 4) volume := by
      convert hl.locallyIntegrable.smul (1 / 4 : ℝ) using 1
      funext x
      simp [div_eq_inv_mul]
    have hInv : Continuous (fun x => (ρ x)⁻¹) := hρ.inv₀ fun x => (hρ₀ x).ne'
    have hloc := ((h₁.sub hτ.locallyIntegrable).add he.locallyIntegrable).continuous_mul hInv
    simpa only [v, div_eq_mul_inv, mul_comm, Pi.add_apply, Pi.sub_apply] using hloc
  · intro K hK
    obtain ⟨C, hC⟩ := hlUpper K hK
    refine ⟨C / 4, ?_⟩
    filter_upwards [hC] with x hx hKx
    have hτ : 0 ≤ τ x := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have he : e x ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have hn : X.occupation i ≠ 0 := by rw [(hX.filled i).1 hi]; norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hX.energy i hn).1
    exact (div_le_iff₀ (hρ₀ x)).2 (by linarith [hx hKx])

end MolecularGround.Fractional
