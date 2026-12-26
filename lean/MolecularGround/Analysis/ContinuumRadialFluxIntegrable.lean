module
public import MolecularGround.Analysis.ContinuumRadialExteriorGeometry
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumGradientNormSum_radial_integrable (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (hH : HasH1Gradient u g) (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (R : ℝ) (hR : 0≤R) (hExt : ∀ x:R3,R≤‖x‖ → x∈U) :
    IntegrableOn (fun r : ℝ=>∫ dir : ContinuumSphere,r^2*(continuumGradientNormSum u (r • (dir:R3)))^2 ∂continuumSphereMeasure) (Ioi R) := by
  let K := {x:R3 | R≤‖x‖}
  let μ := volume.restrict K
  have hme : MeasurableSet K := measurableSet_le measurable_const measurable_norm
  have hg (i : Fin 3) : MemLp (fun x=>‖partialDeriv i u x‖) 2 μ :=
    (continuumExteriorClassicalGradient_memLp u g hH U hU hu R hExt i).norm
  have hG : MemLp (continuumGradientNormSum u) 2 μ := by
    unfold continuumGradientNormSum
    generalize (Finset.univ : Finset (Fin 3))=s
    induction s using Finset.induction_on with
    | empty => simpa using (MemLp.zero : MemLp (fun _ : R3=>(0:ℝ)) 2 μ)
    | @insert i s hi ih =>
      convert (hg i).add ih using 1
      funext x
      simp [Finset.sum_insert hi]
  have hG' : IntegrableOn (fun x=>continuumGradientNormSum u x^2) K := by
    change Integrable (fun x=>continuumGradientNormSum u x^2) μ

    have h := hG.integrable_norm_pow two_ne_zero
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hF := (integrable_indicator_iff hme).2 hG'
  have h := continuum_integrable_radial_integral _ hF R hR
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  apply integral_congr_ae
  filter_upwards [] with dir
  have hx : r • (dir:R3)∈K := by
    change R≤‖r • (dir:R3)‖
    rw [continuumSphereRay_norm r (hR.trans hr.le)]
    exact hr.le
  rw [Set.indicator_of_mem hx]

theorem continuumRadialFluxP_bound (u : R3 → ℂ) (V : R3 → ℝ)
    (U : Set R3) (hu : ContinuousOn u U) (hV : ContinuousOn V U)
    (r C : ℝ) (hSphere : ∀ dir : ContinuumSphere,r • (dir:R3)∈U)
    (hb : ∀ dir : ContinuumSphere,-C≤V (r • (dir:R3))) :
    -(continuumPhysicalRadialFluxData u V).P r ≤ C*(continuumPhysicalRadialFluxData u V).A r := by
  let W := continuumEigenRadialValue u r
  let T := fun dir : ContinuumSphere=>V (r • (dir:R3))
  let μ := continuumSphereMeasure
  letI : IsFiniteMeasure μ := by unfold μ continuumSphereMeasure;infer_instance
  have hc : Continuous (fun dir : ContinuumSphere=>r • (dir:R3)) :=
    (continuous_const (y:=r)).smul continuous_subtype_val
  have hcont {G : Type} [TopologicalSpace G] (f : R3 → G) (hf : ContinuousOn f U) :
      Continuous (fun dir : ContinuumSphere=>f (r • (dir:R3))) := by
    rw [←continuousOn_univ]
    exact hf.comp hc.continuousOn (fun dir _=>hSphere dir)
  have hW : Continuous W := (hcont u hu).const_smul r
  have hT : Continuous T := hcont V hV
  have hA : Integrable (fun dir=>‖W dir‖^2) μ :=
    (hW.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : Integrable (fun dir=>T dir*‖W dir‖^2) μ :=
    (hT.mul (hW.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let w := continuumPhysicalRadialFluxData u V
  have hp : w.P r=∫ dir,T dir*‖W dir‖^2 ∂μ := by
    unfold w continuumPhysicalRadialFluxData continuumSpherePair μ
    apply integral_congr_ae
    filter_upwards [] with dir
    change inner ℝ (W dir) (T dir • W dir)=_
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have ha : w.A r=∫ dir,‖W dir‖^2 ∂μ := continuumSpherePair_self W
  change -w.P r≤C*w.A r
  rw [hp,ha,←integral_neg,←integral_const_mul]
  apply integral_mono hP.neg (hA.const_mul C)
  intro dir
  have hh := mul_le_mul_of_nonneg_right (hb dir) (sq_nonneg ‖W dir‖)
  change -(T dir*‖W dir‖^2) ≤ C*‖W dir‖^2
  linarith only [hh]

theorem continuumRadialFlux_integrable (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (hH : HasH1Gradient u g)
    (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ x∈U,Δ u x=V x • u x) (R C : ℝ) (hR : 1≤R) (hC : 0≤C)
    (hExt : ∀ x:R3,R≤‖x‖ → x∈U)
    (hVlo : ∀ x:R3,R≤‖x‖ → -C≤V x) (hVhi : ∀ x:R3,R≤‖x‖ → V x≤0) :
    let w := continuumPhysicalRadialFluxData u V
    IntegrableOn (w.F (1/2)) (Ioi R) := by
  intro w
  have hR0 : 0≤R := by linarith
  let J := fun r : ℝ=>∫ dir : ContinuumSphere,r^2*(continuumGradientNormSum u (r • (dir:R3)))^2 ∂continuumSphereMeasure
  have hJ : IntegrableOn J (Ioi R) := continuumGradientNormSum_radial_integrable u g hH U hU hu R hR0 hExt
  have hA : IntegrableOn w.A (Ioi R) := continuumRadialFluxMass_integrable u hH.memLp V R hR0
  have hId (r : ℝ) (hr : r∈Ioi R) := continuumRadialExteriorIdentities u V U hU hu hV hEq R hR0 hExt r hr
  have hSphere (r : ℝ) (hr : r∈Ioi R) (dir : ContinuumSphere) : r • (dir:R3)∈U :=
    hExt _ (by rw [continuumSphereRay_norm r (hR0.trans hr.le)];exact hr.le)
  have hSigns (r : ℝ) (hr : r∈Ioi R) := continuumRadialFluxSigns u V U hU hu r (hSphere r hr)
    (fun dir=>hVhi _ (by rw [continuumSphereRay_norm r (hR0.trans hr.le)];exact hr.le))
  have hK (r : ℝ) (hr : r∈Ioi R) := continuumRadialFluxKineticBounds u V U hU hu r (hR.trans hr.le) (hSphere r hr)
  have hBcont : ContinuousOn w.B (Ioi R) := fun r hr=>(hId r hr).2.1.differentiableAt.continuousAt.continuousWithinAt
  have hCcont : ContinuousOn w.C (Ioi R) := fun r hr=>(hId r hr).2.2.1.continuousAt.continuousWithinAt
  have hDcont : ContinuousOn w.D (Ioi R) := fun r hr=>(hId r hr).2.2.2.2.differentiableAt.continuousAt.continuousWithinAt
  have hPcont : ContinuousOn w.P (Ioi R) := fun r hr=>(hId r hr).2.2.2.1.continuousAt.continuousWithinAt
  have hB : IntegrableOn w.B (Ioi R) := by
    apply ((hA.const_mul 2).add (hJ.const_mul 2)).mono' (hBcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hSigns r hr).2.1]
    exact (hK r hr).1
  have hCr : ContinuousOn (fun r=>w.C r/r^2) (Ioi R) :=
    hCcont.div (continuous_id.pow 2).continuousOn (fun r hr=>pow_ne_zero _ (lt_of_le_of_lt hR0 hr).ne')
  have hCint : IntegrableOn (fun r=>w.C r/r^2) (Ioi R) := by
    apply (hJ.const_mul 18).mono' (hCr.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (div_nonneg (hSigns r hr).2.2.1 (sq_nonneg _))]
    exact (hK r hr).2
  have hDr : ContinuousOn (fun r=>w.D r/r) (Ioi R) :=
    hDcont.div continuous_id.continuousOn (fun r hr=>(lt_of_le_of_lt hR0 hr).ne')
  have hDint : IntegrableOn (fun r=>w.D r/r) (Ioi R) := by
    apply ((hA.add hB).const_mul (1/2)).mono' (hDr.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrp := hR0.trans_lt hr
    have hs := hSigns r hr
    have h := (hs.2.2.2.2 0).2
    simp [ContinuumRadialFluxData.Bm] at h
    have hAB : Real.sqrt (w.A r)*Real.sqrt (w.B r)≤(w.A r+w.B r)/2 := by
      have hn := sq_nonneg (Real.sqrt (w.A r)-Real.sqrt (w.B r))
      rw [sub_sq,Real.sq_sqrt hs.1,Real.sq_sqrt hs.2.1] at hn
      linarith
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hrp.le]
    have h1 : |w.D r|/r≤|w.D r| := (div_le_iff₀ hrp).2 (le_mul_of_one_le_right (abs_nonneg _) (hR.trans hr.le))
    exact h1.trans (h.trans (by simpa [div_eq_mul_inv,mul_comm] using hAB))
  have hPint : IntegrableOn w.P (Ioi R) := by
    apply (hA.const_mul C).mono' (hPcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs,abs_of_nonpos (hSigns r hr).2.2.2.1]
    exact continuumRadialFluxP_bound u V U hu.continuousOn hV.continuousOn r C (hSphere r hr)
      (fun dir=>hVlo _ (by rw [continuumSphereRay_norm r (hR0.trans hr.le)];exact hr.le))
  have h := ((hB.sub hCint).sub hPint).sub (hDint.const_mul (1/2))
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  unfold ContinuumRadialFluxData.F
  change w.B r-w.C r/r^2-w.P r-(1/2)*(w.D r/r)=_
  ring

end MolecularGround
