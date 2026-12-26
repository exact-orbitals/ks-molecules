module
public import MolecularGround.Analysis.ContinuumCutoffWeightedPointwise
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumCutoffEnergy_sqrt_memLp (ν : ℝ→ℝ) (e : ℝ) (he : 0≤e)
    (v : ContinuumPhysicalH1)
    (hK : Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet ν v))
    (hM : Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet ν e v)) :
    ∃ hF : MemLp (fun x=>Real.sqrt (continuumCutoffEnergy ν e v x)) 2 volume,
      ‖hF.toLp _‖=continuumWeightedXNorm continuumPhysicalH1Jet ν e v := by
  let H := continuumCutoffEnergy ν e v
  have hI : Integrable H := hK.add hM
  have hN : ∀ᵐ x,0≤H x := by
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    exact continuumCutoffEnergy_nonneg ν e he v x (by simpa using hx)
  have hEq : (fun x=>‖Real.sqrt (H x)‖^2)=ᵐ[volume] H := by
    filter_upwards [hN] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hx]
  have hF : MemLp (fun x=>Real.sqrt (H x)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hI.aestronglyMeasurable)).2
    exact hI.congr hEq.symm
  refine ⟨hF,?_⟩
  unfold continuumWeightedXNorm
  apply le_antisymm
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hF,integral_congr_ae hEq,
      Real.sq_sqrt (by rw [←integral_add hK hM];exact integral_nonneg_of_ae hN)]
    exact le_of_eq (integral_add hK hM)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hF,integral_congr_ae hEq,
      Real.sq_sqrt (by rw [←integral_add hK hM];exact integral_nonneg_of_ae hN)]
    exact le_of_eq (integral_add hK hM).symm

theorem continuumCutoffWeighted_estimate (ν φ θ τ : ℝ→ℝ) (e s t b D m : ℝ)
    (he : 0≤e) (ht : 0≤t) (hb : 0≤b) (hD : 0≤D)
    (hsupp : ∀ r,deriv φ r≠0 → s≤r ∧ r≤t)
    (hm : ∀ r,s≤r → r≤t → m≤ν r)
    (hφ : ∀ r,s≤r → r≤t → |deriv φ r| ≤ b)
    (hν : ∀ r,s≤r → r≤t → |deriv ν r| ≤ D)
    (y z : ContinuumPhysicalH1)
    (hKy : Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet ν y))
    (hMy : Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet ν e y))
    (hKz : Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet (fun _=>0) z))
    (hMz : Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet (fun _=>0) e z)) :
    let J := continuumPhysicalH1Jet
    let F : R3→ℂ := fun x=>((deriv φ ‖x‖:ℝ):ℂ)/(2*continuumContourQP (θ ‖x‖) (τ ‖x‖))*
      ((∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) y x)*J none z x-
        J none y x*(∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) z x))
    ‖∫ x,F x‖ ≤ b/2*Real.exp (-m)*(2*Real.sqrt t+D*t)*
      (continuumWeightedXNorm J ν e y*continuumWeightedXNorm J (fun _=>0) e z) := by
  intro J F
  obtain ⟨hY,hYeq⟩ := continuumCutoffEnergy_sqrt_memLp ν e he y hKy hMy
  obtain ⟨hZ,hZeq⟩ := continuumCutoffEnergy_sqrt_memLp (fun _=>0) e he z hKz hMz
  let C := b/2*Real.exp (-m)*(2*Real.sqrt t+D*t)
  have hC : 0≤C := by unfold C;positivity
  have hp : ∀ᵐ x,‖F x‖≤C*(Real.sqrt (continuumCutoffEnergy ν e y x)*
      Real.sqrt (continuumCutoffEnergy (fun _=>0) e z x)) := by
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    by_cases h0 : deriv φ ‖x‖=0
    · simp [F,h0]
      positivity
    · obtain ⟨h1,h2⟩ := hsupp ‖x‖ h0
      exact continuumCutoffWeighted_pointwise ν φ θ τ e s t b D m he hb hD y z x (by simpa using hx)
        h1 h2 (hm _ h1 h2) (hφ _ h1 h2) (hν _ h1 h2)
  have h := continuumWeightedSource_bound F _ _ hY hZ C hC hp
  rw [hYeq,hZeq] at h
  exact h

end MolecularGround
