module
public import MolecularGround.Analysis.ContinuumMomentAngularL2
open MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentAngular_setIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure ℝ) [SigmaFinite ν]
    (f : α×ℝ→ℂ) (hf : Integrable f (μ.prod ν)) (S : Set α) (hS : MeasurableSet S) :
    (∫ p in S×ˢ(univ:Set ℝ),f p ∂μ.prod ν)=∫ a in S,∫ r,f (a,r) ∂ν ∂μ := by
  rw [←integral_indicator (hS.prod MeasurableSet.univ),integral_prod _ (hf.indicator (hS.prod MeasurableSet.univ)),←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a∈S
  · rw [indicator_of_mem ha]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun r=>indicator_of_mem (show (a,r)∈S×ˢ(univ:Set ℝ) from ⟨ha,mem_univ _⟩) _
  · rw [indicator_of_notMem ha]
    have he : (fun r=>(S×ˢ(univ:Set ℝ)).indicator f (a,r))=0 := by
      funext r
      exact indicator_of_notMem (show (a,r)∉S×ˢ(univ:Set ℝ) from fun h=>ha h.1) _
    rw [he];exact integral_zero _ _

theorem continuumMomentAngular_ae_eq_shared {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (w₀ w₁ : α×ℝ→ℂ) (R : ℝ) (hR : 0<R) (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hw₀ : MemLp w₀ 2 (μ.prod (volume.restrict (Ioi R))))
    (hw₁ : MemLp w₁ 2 (μ.prod (volume.restrict (Ioi R))))
    (hMom : ∀ m : ℕ,0 < m → ∀ S : Set α, MeasurableSet S →
      (∫ p in S×ˢ(univ:Set ℝ),w₀ p/(continuumMomentRay θ₀ p.2)^m ∂μ.prod (volume.restrict (Ioi R)))=
      (∫ p in S×ˢ(univ:Set ℝ),w₁ p/(continuumMomentRay θ₁ p.2)^m ∂μ.prod (volume.restrict (Ioi R)))) :
    ∀ᵐ a ∂μ,∀ᵐ r : ℝ ∂volume.restrict (Ioi R),
      continuumMomentRay θ₀ r=continuumMomentRay θ₁ r → w₀ (a,r)=w₁ (a,r) := by
  let ν := volume.restrict (Ioi R)
  have hMomAE : ∀ m:ℕ, ∀ᵐ a ∂μ,0 < m →
      (∫ r,w₀ (a,r)/(continuumMomentRay θ₀ r)^m ∂ν)=
      (∫ r,w₁ (a,r)/(continuumMomentRay θ₁ r)^m ∂ν) := by
    intro m
    by_cases hm : 0 < m
    · have h₀ := continuumMomentAngular_kernel_integrable μ θ₀ hθ₀ R hR w₀ hw₀ m hm
      have h₁ := continuumMomentAngular_kernel_integrable μ θ₁ hθ₁ R hR w₁ hw₁ m hm
      have hEq : (fun a=>∫ r,w₀ (a,r)/(continuumMomentRay θ₀ r)^m ∂ν)=ᵐ[μ]
          (fun a=>∫ r,w₁ (a,r)/(continuumMomentRay θ₁ r)^m ∂ν) := by
        apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        · intro S hS hfin
          exact h₀.integral_prod_left.integrableOn
        · intro S hS hfin
          exact h₁.integral_prod_left.integrableOn
        · intro S hS hfin
          have h := hMom m hm S hS
          rw [continuumMomentAngular_setIntegral μ ν _ h₀ S hS,continuumMomentAngular_setIntegral μ ν _ h₁ S hS] at h
          exact h
      filter_upwards [hEq] with a ha _
      exact ha
    · exact Filter.Eventually.of_forall fun _ h=>False.elim (hm h)
  have hAll := ae_all_iff.mpr hMomAE
  filter_upwards [continuumMomentAngular_slice_memLp μ R w₀ hw₀, continuumMomentAngular_slice_memLp μ R w₁ hw₁,hAll] with a ha₀ ha₁ hA
  exact continuumMoment_ae_eq_shared θ₀ θ₁ hθ₀ hθ₁ (fun r=>w₀ (a,r)) (fun r=>w₁ (a,r)) R hR hθ ha₀ ha₁ hA

end MolecularGround
