module
public import MolecularGround.Analysis.ContinuumExteriorClassicalGradient
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumGradientNormSum (u : R3 → ℂ) (x : R3) : ℝ := ∑ i : Fin 3, ‖partialDeriv i u x‖

theorem continuumGradientNormSum_continuousOn (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (continuumGradientNormSum u) U := by
  unfold continuumGradientNormSum
  have h (i : Fin 3) : ContinuousOn (fun x=>‖partialDeriv i u x‖) U := by
    intro x hx
    obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hu hx
    have hc : ContinuousAt (fun y=>‖partialDeriv i F y‖) x := (contDiff_partialDeriv hF i).continuous.norm.continuousAt
    have he := (scalar_partial_congr hEq i).fun_comp norm
    exact (hc.congr he).continuousWithinAt
  generalize (Finset.univ : Finset (Fin 3))=s
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : R3=>(0:ℝ)) U)
  | @insert i s hi ih =>
    apply ((h i).add ih).congr
    intro x hx
    change (∑ j ∈ insert i s,‖partialDeriv j u x‖)=‖partialDeriv i u x‖+∑ j∈s,‖partialDeriv j u x‖
    exact Finset.sum_insert hi

theorem continuumEuler_norm_bound (u : R3 → ℂ) (x : R3) :
    ‖radialEuler u x‖ ≤ ‖x‖*continuumGradientNormSum u x := by
  unfold radialEuler continuumGradientNormSum
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)

theorem continuumRotation_norm_bound (u : R3 → ℂ) (x : R3) (i j : Fin 3) :
    ‖angularRotation i j u x‖ ≤ 2*‖x‖*continuumGradientNormSum u x := by
  have hG (i : Fin 3) : ‖partialDeriv i u x‖ ≤ continuumGradientNormSum u x :=
    by unfold continuumGradientNormSum; exact Finset.single_le_sum (f:=fun k=>‖partialDeriv k u x‖) (fun k _=>norm_nonneg _) (Finset.mem_univ i)
  unfold angularRotation
  apply (norm_sub_le _ _).trans
  simp only [norm_smul]
  have h1 := mul_le_mul (PiLp.norm_apply_le x i) (hG j) (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (PiLp.norm_apply_le x j) (hG i) (norm_nonneg _) (norm_nonneg _)
  linarith

/-- The exterior radial kinetic terms are controlled by the physical
Cartesian H¹ density, with constants independent of radius. -/
theorem continuumRadialFluxKineticBounds (u : R3 → ℂ) (V : R3 → ℝ)
    (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (r : ℝ) (hr : 1≤r) (hSphere : ∀ dir : ContinuumSphere,r • (dir:R3)∈U) :
    let w := continuumPhysicalRadialFluxData u V
    let J := ∫ dir : ContinuumSphere,r^2*(continuumGradientNormSum u (r • (dir:R3)))^2 ∂continuumSphereMeasure
    w.B r ≤ 2*w.A r+2*J ∧ w.C r/r^2 ≤ 18*J := by
  intro w J
  let μ := continuumSphereMeasure
  letI : IsFiniteMeasure μ := by unfold μ continuumSphereMeasure;infer_instance
  have hrp : 0<r := by linarith
  have hnorm (dir : ContinuumSphere) : ‖r • (dir:R3)‖=r := by
    have hdir : ‖(dir:R3)‖=1 := by simp [mem_sphere,dist_zero_right] at dir ⊢
    rw [norm_smul,Real.norm_of_nonneg hrp.le,hdir,mul_one]
  have hc : Continuous (fun dir : ContinuumSphere=>r • (dir:R3)) :=
    (continuous_const (y:=r)).smul continuous_subtype_val
  have hcont {G : Type} [TopologicalSpace G] (f : R3 → G) (hf : ContinuousOn f U) :
      Continuous (fun dir : ContinuumSphere=>f (r • (dir:R3))) := by
    rw [←continuousOn_univ]
    exact hf.comp hc.continuousOn (fun dir _=>hSphere dir)
  have hInt (f : ContinuumSphere → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU0 := hcont u hu.continuousOn
  have hG := hcont _ (continuumGradientNormSum_continuousOn u U hU hu)
  let W := continuumEigenRadialValue u r
  let Y := continuumEigenRadialFirst u r
  have hW : Continuous W := hU0.const_smul r
  have hY : Continuous Y := by
    have he : Y=fun dir : ContinuumSphere=>continuumRadialFluxFirstField u (r • (dir:R3)) :=
      funext fun dir=>continuumRadialFluxFirstField_eq u U hU hu r dir (hSphere dir)
    rw [he]
    exact hcont _ (continuumRadialFluxFirstField_smooth u U hU hu).continuousOn
  have hJ : Integrable (fun dir : ContinuumSphere=>r^2*(continuumGradientNormSum u (r • (dir:R3)))^2) μ :=
    hInt _ ((hG.pow 2).const_mul _)
  have hA : Integrable (fun dir=>‖W dir‖^2) μ := hInt _ (hW.norm.pow 2)
  have hB : Integrable (fun dir=>‖Y dir‖^2) μ := hInt _ (hY.norm.pow 2)
  have hAeq : w.A r=∫ dir,‖W dir‖^2 ∂μ := continuumSpherePair_self W
  have hBeq : w.B r=∫ dir,‖Y dir‖^2 ∂μ := continuumSpherePair_self Y
  constructor
  · rw [hAeq,hBeq,←integral_const_mul,←integral_const_mul,←integral_add (hA.const_mul 2) (hJ.const_mul 2)]
    apply integral_mono hB ((hA.const_mul 2).add (hJ.const_mul 2))
    intro dir
    have he := continuumRadialFluxFirstField_eq u U hU hu r dir (hSphere dir)
    have hn : ‖Y dir‖ ≤ ‖u (r • (dir:R3))‖+r*continuumGradientNormSum u (r • (dir:R3)) := by
      change ‖continuumEigenRadialFirst u r dir‖ ≤ _
      rw [he]
      unfold continuumRadialFluxFirstField
      exact (norm_add_le _ _).trans (add_le_add_right ((continuumEuler_norm_bound u _).trans_eq (by rw [hnorm])) _)
    have hs := pow_le_pow_left₀ (norm_nonneg (Y dir)) hn 2
    have hw : ‖u (r • (dir:R3))‖≤‖W dir‖ := by
      unfold W continuumEigenRadialValue
      rw [norm_smul,Real.norm_of_nonneg hrp.le]
      exact le_mul_of_one_le_left (norm_nonneg _) hr
    have hws := pow_le_pow_left₀ (norm_nonneg _) hw 2
    change ‖Y dir‖^2≤2*‖W dir‖^2+2*(r^2*(continuumGradientNormSum u (r • (dir:R3)))^2)
    nlinarith only [hs,hws,sq_nonneg (‖u (r • (dir:R3))‖-r*continuumGradientNormSum u (r • (dir:R3)))]
  · have hC (i j : Fin 3) : continuumSpherePair (continuumEigenRadialValue (angularRotation i j u) r)
        (continuumEigenRadialValue (angularRotation i j u) r) ≤ 4*r^2*J := by
      rw [continuumSpherePair_self]
      have hRot := hcont _ (continuumRotation_smooth_local hU hu i j).continuousOn
      have hRot' : Continuous (continuumEigenRadialValue (angularRotation i j u) r) := hRot.const_smul r
      change (∫ dir,‖continuumEigenRadialValue (angularRotation i j u) r dir‖^2 ∂μ) ≤ _
      rw [←integral_const_mul]
      apply integral_mono (hInt _ (hRot'.norm.pow 2)) (hJ.const_mul _)
      intro dir
      change ‖r • angularRotation i j u (r • (dir:R3))‖^2 ≤ _
      rw [norm_smul,Real.norm_of_nonneg hrp.le,mul_pow]
      have hn := continuumRotation_norm_bound u (r • (dir:R3)) i j
      rw [hnorm] at hn
      have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
      change r^2*‖angularRotation i j u (r • (dir:R3))‖^2 ≤ (4*r^2)*(r^2*(continuumGradientNormSum u (r • (dir:R3)))^2)
      nlinarith only [hs']
    have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>Finset.sum_le_sum (fun j (_ : j∈Finset.univ)=>hC i j))
    norm_num at hsum
    apply (div_le_iff₀ (sq_pos_of_pos hrp)).2
    change (1/2:ℝ)*_ ≤ _
    nlinarith only [hsum]
end MolecularGround
