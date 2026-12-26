module
public import MolecularGround.Analysis.ContinuumMolecularVirial
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialFluxVirial (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3)
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hV : ContDiffOn ℝ ∞ V U) (r c : ℝ) (hr : 0<r)
    (hSphere : ∀ dir : ContinuumSphere,r • (dir:R3)∈U)
    (hF : ∀ dir : ContinuumSphere,(3/2)*V (r • (dir:R3))+r*deriv (fun t : ℝ=>V (t • (dir:R3))) r ≤ -c/r)
    (hG : ∀ dir : ContinuumSphere,V (r • (dir:R3))+(r/2)*deriv (fun t : ℝ=>V (t • (dir:R3))) r ≤ -c/r) :
    let w := continuumPhysicalRadialFluxData u V
    (c*w.A r/r ≤ -(3/2)*w.P r-r*w.Q r) ∧ (c*w.A r/r ≤ -w.P r-r*w.Q r/2) := by

  intro w
  let W := continuumEigenRadialValue u r
  let T := fun dir : ContinuumSphere=>V (r • (dir:R3))
  let T' := fun dir : ContinuumSphere=>deriv (fun t : ℝ=>V (t • (dir:R3))) r
  have hc : Continuous (fun dir : ContinuumSphere=>r • (dir:R3)) :=
    (continuous_const (y:=r)).smul continuous_subtype_val
  have hcont {G : Type} [TopologicalSpace G] (f : R3 → G) (hf : ContinuousOn f U) :
      Continuous (fun dir : ContinuumSphere=>f (r • (dir:R3))) := by
    rw [←continuousOn_univ]
    exact hf.comp hc.continuousOn (fun dir _=>hSphere dir)
  have hW : Continuous W := (hcont u hu.continuousOn).const_smul r
  have hT : Continuous T := hcont V hV.continuousOn
  have hT' : Continuous T' := by
    have hE : T' = fun dir : ContinuumSphere=>r⁻¹ * radialEuler V (r • (dir:R3)) := by
      funext dir
      rw [continuumEuler_radial_deriv_local hU hV r (dir:R3) (hSphere dir),smul_eq_mul,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
    rw [hE]
    exact continuous_const.mul (hcont _ (continuumEuler_smooth_local hU hV).continuousOn)
  let a := fun dir=>‖W dir‖^2
  let μ := continuumSphereMeasure
  letI : IsFiniteMeasure μ := by unfold μ continuumSphereMeasure;infer_instance
  have ha : Continuous a := hW.norm.pow 2
  have hInt (f : ContinuumSphere → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : w.A r=∫ dir,a dir ∂μ := continuumSpherePair_self W
  have hP : w.P r=∫ dir,T dir*a dir ∂μ := by
    unfold w continuumPhysicalRadialFluxData continuumSpherePair μ
    apply integral_congr_ae
    filter_upwards [] with dir
    change inner ℝ (W dir) (T dir • W dir)=_
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hQ : w.Q r=∫ dir,T' dir*a dir ∂μ := by
    unfold w continuumPhysicalRadialFluxData continuumSpherePair μ
    apply integral_congr_ae
    filter_upwards [] with dir
    change inner ℝ (W dir) (T' dir • W dir)=_
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hI1 : Integrable (fun dir=>T dir*a dir) μ := hInt _ (hT.mul ha)
  have hI2 : Integrable (fun dir=>T' dir*a dir) μ := hInt _ (hT'.mul ha)
  have hIa := hInt _ ha
  have h (k l : ℝ) (hkl : ∀ dir,k*T dir+l*T' dir≤ -c/r) :
      k*w.P r+l*w.Q r ≤ (-c/r)*w.A r := by
    rw [hA,hP,hQ,←integral_const_mul,←integral_const_mul,←integral_add (hI1.const_mul k) (hI2.const_mul l),←integral_const_mul]
    apply integral_mono ((hI1.const_mul k).add (hI2.const_mul l)) (hIa.const_mul (-c/r))
    intro dir
    have hh := mul_le_mul_of_nonneg_right (hkl dir) (sq_nonneg ‖W dir‖)
    change k*(T dir*a dir)+l*(T' dir*a dir)≤(-c/r)*a dir
    change (k*T dir+l*T' dir)*a dir≤(-c/r)*a dir at hh
    calc
      _ = (k*T dir+l*T' dir)*a dir := by ring
      _ ≤ _ := hh
  have h1 := h (3/2) r hF
  have h2 := h 1 (r/2) (by intro dir;simpa only [one_mul] using hG dir)
  rw [show -c/r*w.A r= -(c*w.A r/r) by ring] at h1 h2
  constructor
  · linarith only [h1]
  · rw [show r/2*w.Q r = r*w.Q r/2 by ring] at h2
    linarith only [h2]

end MolecularGround
