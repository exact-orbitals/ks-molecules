module
public import MolecularGround.Analysis.ContinuumLensMomentCurve
public import MolecularGround.Analysis.ContinuumMomentAngularL2
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLensIntegral_patch {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (R s t : ℝ) (hRs : R ≤ s) (hst : s ≤ t) (f₀ f₁ : A × ℝ → ℂ)
    (hf₀ : Integrable f₀ (μ.prod (volume.restrict (Ioi R))))
    (hf₁ : Integrable f₁ (μ.prod (volume.restrict (Ioi R))))
    (hOutside : ∀ᵐ a ∂μ, ∀ᵐ r ∂volume.restrict (Ioi R), r ∉ Ioc s t → f₀ (a,r) = f₁ (a,r))
    (hInside : ∀ᵐ a ∂μ, (∫ r in s..t,f₀ (a,r)) = ∫ r in s..t,f₁ (a,r)) :
    ∫ p,f₀ p ∂μ.prod (volume.restrict (Ioi R)) =
      ∫ p,f₁ p ∂μ.prod (volume.restrict (Ioi R)) := by
  rw [integral_prod _ hf₀,integral_prod _ hf₁]
  apply integral_congr_ae
  filter_upwards [hf₀.prod_right_ae,hf₁.prod_right_ae,hOutside,hInside] with a ha₀ ha₁ hOut hIn
  let ν := volume.restrict (Ioi R)
  let I := Ioc s t
  have hI : MeasurableSet I := measurableSet_Ioc
  have hRes : ν.restrict I = volume.restrict I := by
    unfold ν I
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (show Ioc s t ⊆ Ioi R from fun r hr=>hRs.trans_lt hr.1)]
  have hInside' : (∫ r in I,f₀ (a,r) ∂ν) = ∫ r in I,f₁ (a,r) ∂ν := by
    rw [hRes]
    simpa only [intervalIntegral.integral_of_le hst] using hIn
  have hOutside' : (∫ r in Iᶜ,f₀ (a,r) ∂ν) = ∫ r in Iᶜ,f₁ (a,r) ∂ν := by
    apply integral_congr_ae
    change ∀ᵐ r ∂ν.restrict Iᶜ, f₀ (a,r) = f₁ (a,r)
    rw [ae_restrict_iff' hI.compl]
    exact hOut
  rw [←integral_add_compl hI ha₀,←integral_add_compl hI ha₁,hInside',hOutside']

end MolecularGround
