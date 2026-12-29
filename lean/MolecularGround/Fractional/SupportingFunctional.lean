module

public import MolecularGround.Fractional.OneBody
public import MolecularGround.Analysis.RelativeVariations
public import MolecularGround.Analysis.Subgradient

/-!
# Supporting the kinetic energy under changes of mass

The value sets use the actual mass of each trial density. In particular,
constant variations can be tested by the same supporting functional.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- Nearby densities have finite-kinetic trials with a uniform upper bound. -/
def HasNearbyTrials (ρ : R3 → ℝ) : Prop :=
  ∃ C : ℝ, ∀ u g, IsRelativeVariation ρ u g → variationSize ρ u g ≤ 1 / 2 →
    ∃ (M T : ℝ) (η : DensityMatrix ℝ M),
      η.HasDensity (fun x => ρ x * (1 + u x)) ∧ η.HasKineticEnergy T ∧ T ≤ C

/-- Mixing finite-kinetic trials preserves their convexly combined density and gives
at most the convex combination of their kinetic energies. -/
def CanMixKineticTrials : Prop :=
  ∀ {N M T U : ℝ} {ρ σ : R3 → ℝ} {γ : DensityMatrix ℝ N} {η : DensityMatrix ℝ M},
    γ.HasDensity ρ → γ.HasKineticEnergy T → η.HasDensity σ → η.HasKineticEnergy U →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ (G : DensityMatrix ℝ (a * N + b * M)) (V : ℝ),
        G.HasDensity (fun x => a * ρ x + b * σ x) ∧ G.HasKineticEnergy V ∧
          V ≤ a * T + b * U

/-- Kinetic minimality at a base density and support against trials of all real masses. -/
structure SupportsKineticEnergy (ρ : R3 → ℝ) {N : ℝ} (γ : DensityMatrix ℝ N) (T : ℝ)
    (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) : Prop where
  least : γ.IsLeastKinetic ρ T
  bounded : ∃ C : ℝ, ∀ u g, IsRelativeVariation ρ u g → |ℓ u| ≤ C * variationSize ρ u g
  support : ∀ u g, IsRelativeVariation ρ u g →
    ∀ (M U : ℝ) (η : DensityMatrix ℝ M),
      η.HasDensity (fun x => ρ x * (1 + u x)) → η.HasKineticEnergy U → T + ℓ u ≤ U

private theorem variationSize_nonneg (ρ u : R3 → ℝ) (g : Fin 3 → R3 → ℝ) :
    0 ≤ variationSize ρ u g :=
  add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

private theorem variationSize_smul (ρ u : R3 → ℝ) (g : Fin 3 → R3 → ℝ) (c : ℝ) :
    variationSize ρ (fun x => c * u x) (fun a x => c * g a x) =
      |c| * variationSize ρ u g := by
  have hnorm : (eLpNorm (fun x => c * u x) ∞ volume).toReal =
      |c| * (eLpNorm u ∞ volume).toReal := by
    rw [show (fun x => c * u x) = c • u from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul]
    simp
  have hgrad : ∫ x, ρ x * ∑ a, (c * g a x) ^ 2 =
      c ^ 2 * ∫ x, ρ x * ∑ a, g a x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [variationSize, variationSize, hnorm, hgrad, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, mul_add]

/-- A continuous supporting functional before the number constraint is imposed. The
least-kinetic trial, nearby trials, and mixing are kept as separate hypotheses. -/
theorem exists_supportingFunctional {N T : ℝ} {ρ : R3 → ℝ} {γ : DensityMatrix ℝ N}
    (hρ : ∀ x, 0 ≤ ρ x) (hρm : AEStronglyMeasurable ρ volume) (hN : ∫ x, ρ x = N)
    (least : γ.IsLeastKinetic ρ T)
    (nearby : HasNearbyTrials ρ) (mix : CanMixKineticTrials) :
    ∃ ℓ, SupportsKineticEnergy ρ γ T ℓ := by
  obtain ⟨C, hC⟩ := nearby
  let Y : Submodule ℝ (R3 → ℝ) :=
    { carrier := {u | ∃ g, IsRelativeVariation ρ u g}
      zero_mem' := ⟨_, .const ρ 0⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add hρ h' hρm⟩
      smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, h.const_mul c⟩ }
  let F : Y → Set ℝ := fun u => {r | ∃ (M : ℝ) (η : DensityMatrix ℝ M),
    η.HasDensity (fun x => ρ x * (1 + u.1 x)) ∧ η.HasKineticEnergy (T + r)}
  have hnear : ∀ (u : Y) g, IsRelativeVariation ρ u.1 g → variationSize ρ u.1 g ≤ 1 / 2 →
      ∃ r ∈ F u, r ≤ C - T := by
    intro u g hu hsize
    obtain ⟨M, U, η, hD, hK, hU⟩ := hC _ _ hu hsize
    exact ⟨U - T, ⟨M, η, hD, by rwa [add_sub_cancel]⟩, by linarith⟩
  obtain ⟨f, hf⟩ := MolecularGround.exists_linearMap_le F
    ⟨N, γ, by simpa using least.1, by simpa using least.2.1⟩
    (fun r ⟨M, η, hD, hK⟩ => by
      have hD' : η.HasDensity ρ := by simpa using hD
      have hM := (η.integral_density hD').symm.trans hN
      subst M
      have := least.2.2 η (T + r) hD' hK
      linarith)
    (fun u v r ⟨M, η, hD, hK⟩ s ⟨L, θ, hD', hK'⟩ a b ha hb hab => by
      obtain ⟨ζ, U, hζ, hζK, hU⟩ := mix hD hK hD' hK' ha.le hb.le hab
      have hfun :
          (fun x => a * (ρ x * (1 + u.1 x)) + b * (ρ x * (1 + v.1 x))) =
          (fun x => ρ x * (1 + (a • u + b • v : Y).1 x)) := by
        funext x
        simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        linear_combination ρ x * hab
      refine ⟨U - T, ⟨_, ζ, hfun ▸ hζ, by rwa [add_sub_cancel]⟩, ?_⟩
      linear_combination hU + T * hab)
    (fun u => by
      obtain ⟨g, hu⟩ := u.2
      let t := (2 * variationSize ρ u.1 g + 1)⁻¹
      have hsize := variationSize_nonneg ρ u.1 g
      have hden : 0 < 2 * variationSize ρ u.1 g + 1 := by linarith
      have ht : 0 < t := inv_pos.2 hden
      obtain ⟨r, hr, _⟩ := hnear (t • u) _ (hu.const_mul t) (by
        change variationSize ρ (fun x => t * u.1 x) (fun a x => t * g a x) ≤ _
        rw [variationSize_smul, abs_of_pos ht]
        dsimp [t]
        rw [inv_mul_le_iff₀ hden]
        linarith)
      exact ⟨t, ht, r, hr⟩)
  obtain ⟨ℓ, hℓ⟩ := f.exists_extend
  have hℓY (u : Y) : ℓ u.1 = f u := LinearMap.congr_fun hℓ u
  have hupper : ∀ (u : Y) g, IsRelativeVariation ρ u.1 g → variationSize ρ u.1 g ≤ 1 / 2 →
      f u ≤ C - T := by
    intro u g hu hsize
    obtain ⟨r, hr, hrC⟩ := hnear u g hu hsize
    exact (hf u r hr).trans hrC
  refine ⟨ℓ, least, ⟨2 * (C - T), ?_⟩, ?_⟩
  · intro u g hu
    let z : Y := ⟨u, g, hu⟩
    have hsmall (c : ℝ) (hc : |c| * variationSize ρ u g ≤ 1 / 2) :
        c * ℓ u ≤ C - T := by
      have h := hupper (c • z) _ (hu.const_mul c) (by
        change variationSize ρ (fun x => c * u x) (fun a x => c * g a x) ≤ _
        rwa [variationSize_smul])
      rwa [f.map_smul, smul_eq_mul, ← hℓY z] at h
    have hnonneg := hsmall 0 (by simp)
    rcases (variationSize_nonneg ρ u g).eq_or_lt with hzero | hpos
    · have hval : ℓ u = 0 := by
        by_contra hne
        have h := hsmall ((C - T + 1) / ℓ u) (by rw [← hzero]; norm_num)
        rw [div_mul_cancel₀ _ hne] at h
        linarith
      simp [hval, ← hzero]
    · have hscale : |(2 * variationSize ρ u g)⁻¹| * variationSize ρ u g ≤ 1 / 2 := by
        rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      have hp := hsmall _ hscale
      have hn := hsmall (-(2 * variationSize ρ u g)⁻¹) (by rwa [abs_neg])
      rw [neg_mul, ← mul_neg] at hn
      rw [inv_mul_le_iff₀ (by positivity)] at hp hn
      exact abs_le'.2 ⟨by linarith, by linarith⟩
  · intro u g hu M U η hD hK
    let z : Y := ⟨u, g, hu⟩
    have h := hf z (U - T) ⟨M, η, hD, by rwa [add_sub_cancel]⟩
    rw [← hℓY z] at h
    change ℓ u ≤ U - T at h
    linarith

end MolecularGround.Fractional
