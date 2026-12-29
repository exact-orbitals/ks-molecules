module

public import MolecularGround.Fractional.ComplexCutoffParts
public import MolecularGround.Fractional.CutoffTraceValues
public import MolecularGround.Fractional.RealCutoffEstimates
public import MolecularGround.Fractional.RealKineticCutoffUpper

/-!
# The real localized form at fixed density

The original occupations weight both localized traces. The compact potential
term depends only on the density, for real and complex orbitals alike.
-/

open MeasureTheory

public section

namespace MolecularGround.Fractional.DensityMatrix

variable {N T : ℝ} {ρ w χ θ : R3 → ℝ} {B : ℝ}

/-- Absorb the square root of each occupation into the real orbital length. -/
theorem hasSum_cutPotential {𝕜 : Type} [RCLike 𝕜] {X : DensityMatrix 𝕜 N}
    (hρ : X.HasDensity ρ) (hc : Continuous ρ)
    (hw : LocallyIntegrable w volume) (hχ : IsTest χ) :
    HasSum (fun i => X.occupation i * ∫ x, w x * ‖χ x • X.orbital i x‖ ^ 2)
      (∫ x, w x * (χ x ^ 2 * ρ x)) := by
  let f := fun i x => √(X.occupation i) * ‖X.orbital i x‖
  have hf : ∀ i, MemLp (f i) 2 volume := by
    intro i
    by_cases hi : X.occupation i = 0
    · rw [show f i = 0 by ext x; simp [f, hi]]
      exact MemLp.zero
    · exact (X.memLp i hi).norm.const_mul _
  have hs : ∀ᵐ x, HasSum (fun i => f i x ^ 2) (ρ x) := by
    filter_upwards [hρ] with x hx
    simpa only [f, mul_pow, Real.sq_sqrt (X.occupation_nonneg _)] using hx
  refine (hasSum_real_cutPotential hf hc hs hw hχ).congr_fun fun i => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (X.occupation_nonneg _)]
  ring

variable {X : DensityMatrix ℝ N}

/-- The finite real localized form witness associated with the chosen cut gradients. -/
lemma hasSum_real_cut_form (hρ : X.HasDensity ρ) (hc : Continuous ρ)
    (hw : LocallyIntegrable w volume) (hχ : IsTest χ)
    {g : ℕ → Fin 3 → R3 → ℝ}
    (hg : ∀ i, X.occupation i ≠ 0 → HasH1Gradient (fun x => χ x • X.orbital i x) (g i))
    (hs : HasSum (fun i => X.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T) :
    ∃ e : ℕ → ℝ,
      (∀ i, X.occupation i ≠ 0 → HasClosedFormValue w (fun x => χ x • X.orbital i x) (e i)) ∧
      HasSum (fun i => X.occupation i * e i) (T + ∫ x, w x * (χ x ^ 2 * ρ x)) := by
  refine ⟨fun i => (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2) +
    ∫ x, w x * ‖χ x • X.orbital i x‖ ^ 2, fun i hi => ?_,
    (hs.add (hasSum_cutPotential hρ hc hw hχ)).congr_fun fun i => by rw [mul_add]⟩
  have hb := (hρ.locallyMemLp_orbital hc hi).memLp_smul hχ.smooth.continuous
    hχ.compact (Set.subset_univ _)
  have hl := IsLocalH1.of_hasH1Gradient (hg i hi) (LocallyMemLp.of_memLp hb (Ω := Set.univ))
  simpa only [Real.norm_eq_abs, sq_abs] using
    hl.hasClosedFormValue hw hχ.compact.smul_right

/-- The real trace identity used to cancel the potential at each cutoff. -/
theorem real_cutoff_form_identity (hT : X.HasKineticEnergy T)
    (hρ : X.HasDensity ρ) (hc : Continuous ρ) (hw : InClosableClass ℝ w)
    (h : IsCosCutoff θ B) :
    X.localizedFormTrace w (fun x => Real.cos (θ x)) =
      X.localizedKineticTrace (fun x => Real.cos (θ x)) +
        ((∫ x, w x * (Real.cos (θ x) ^ 2 * ρ x) : ℝ) : EReal) := by
  obtain ⟨g, U, hg, hs, -⟩ := exists_cut_kinetic_le hT h
  obtain ⟨e, he, hE⟩ := hasSum_real_cut_form hρ hc hw.locallyIntegrable h.isTest hg hs
  rw [localizedKineticTrace_eq (X := X) (χ := fun x => Real.cos (θ x)) hg hs, ← EReal.coe_add]
  refine extendedTrace_eq_of_unique ⟨e, he, hE⟩ ?_
  rintro F ⟨f, hf, hF⟩
  refine (hF.congr_fun fun i => ?_).unique hE
  by_cases hi : X.occupation i = 0
  · simp [hi]
  let d := formDataOfInC2 w hw
  have hm := (hg i hi).memLp
  obtain ⟨y, hy, hyF⟩ := d.domain_of_closureValue hm (hf i hi)
  obtain ⟨z, hz, hzE⟩ := d.domain_of_closureValue hm (he i hi)
  rw [d.formEmbed_injective (hy.trans hz.symm), hzE] at hyF
  rw [hyF]

end MolecularGround.Fractional.DensityMatrix
