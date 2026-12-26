module
public import MolecularGround.Analysis.ContinuumWeightedMomentDensity
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround
theorem continuumWeightedMoment_density_of_normalized_memLp (θ : ℝ → ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 1 ≤ R) (v : R3 → ℂ)
    (hW : MemLp (continuumMomentWeightedNormalize θ R v) 2 volume)
    (d : ℝ → ℂ) (hd : Measurable d) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ r,‖d r‖ ≤ C) (hdne : ∀ r>R,d r≠0) (hdin : ∀ r ≤ R,d r=1)
    (hMom : ∀ m : ℕ,3 ≤ m  →  ∀ S : Set ContinuumSphere, MeasurableSet S  → 
      (∫ x,d ‖x‖*v x*continuumMomentPhysicalTail θ m R S x)=0)
    (hInner : ∀ g : R3 → ℂ, MemLp g 2 volume  →  (∀ x, R<‖x‖  →  g x=0)  → 
      (∫ x,d ‖x‖*v x*g x)=0) : v=ᵐ[volume] 0 := by
  let w := hW.toLp _
  have hwae : (w : R3 → ℂ)=ᵐ[volume] continuumMomentWeightedNormalize θ R v := hW.coeFn_toLp
  have hW0 : w=0 := by
    apply continuumMomentPhysical_density θ hθ w R (zero_lt_one.trans_le hR) d hd C hC hB hdne hdin
    · intro m hm S hS
      rw [←hMom (m+2) (by omega) S hS]
      apply integral_congr_ae
      filter_upwards [hwae,continuumMomentPhysicalTail_shift_two θ m R S,continuumMomentPhysicalTail_inner_zero_ae θ m R S] with x hx hShift hZero
      rw [hx,hShift]
      unfold continuumMomentWeightedNormalize
      by_cases hr : ‖x‖ ≤ R
      · rw [ite_eq_left hr,ite_eq_left hr]
        simp [hZero hr]
      · rw [ite_eq_right hr,ite_eq_right hr]
        ring
    · intro g hg hg0
      rw [←hInner g hg hg0]
      apply integral_congr_ae
      filter_upwards [hwae] with x hx
      rw [hx]
      unfold continuumMomentWeightedNormalize
      by_cases hr : ‖x‖ ≤ R
      · rw [ite_eq_left hr]
      · rw [ite_eq_right hr,hg0 x (lt_of_not_ge hr),mul_zero,mul_zero]
  filter_upwards [hwae,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure R3))] with x hx hz
  rw [hW0] at hx
  have hn : continuumMomentWeightedNormalize θ R v x=0 := hx.symm.trans hz
  unfold continuumMomentWeightedNormalize at hn
  by_cases hr : ‖x‖ ≤ R
  · rwa [ite_eq_left hr] at hn
  · rw [ite_eq_right hr] at hn
    have hq : continuumMomentRay θ ‖x‖≠0 := by
      rw [←norm_ne_zero_iff,continuumMomentRay_norm θ ‖x‖ (norm_nonneg _)]
      exact (zero_lt_one.trans (hR.trans_lt (lt_of_not_ge hr))).ne'
    change v x=0
    exact (div_eq_zero_iff.mp hn).resolve_right (pow_ne_zero _ hq)


theorem continuumMomentWeightedNormalize_scaled_memLp (θ : ℝ → ℝ) (hθ : Continuous θ)
    (R : ℝ) (hR : 1 ≤ R) (W : R3 → ℂ) (hW : MemLp W 2 volume) :
    MemLp (continuumMomentWeightedNormalize θ R (fun x=>(1+‖x‖^2) • W x)) 2 volume := by
  classical
  let K := closedBall (0:R3) R
  let a : R3 → ℂ := fun x=>if x∈K then ((1+‖x‖^2:ℝ):ℂ) else ((1+‖x‖^2:ℝ):ℂ)/(continuumMomentRay θ ‖x‖)^2
  have ha : Measurable a := by
    unfold a
    have hc : Measurable (fun x : R3=>((1+‖x‖^2:ℝ):ℂ)) := by fun_prop
    exact Measurable.ite measurableSet_closedBall hc
      (hc.div (((continuumMomentRay_continuous θ hθ).measurable.comp measurable_norm).pow_const 2))
  have hb (x : R3) : ‖a x‖ ≤ 2+R^2 := by
    unfold a
    by_cases hx : x∈K
    · rw [ite_eq_left hx,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      have hr : ‖x‖ ≤ R := by simpa [K,mem_closedBall,dist_zero_right] using hx
      nlinarith [norm_nonneg x]
    · rw [ite_eq_right hx,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity),continuumMomentRay_norm θ ‖x‖ (norm_nonneg _)]
      have hr : R<‖x‖ := by simpa [K,mem_closedBall,dist_zero_right] using hx
      have hr1 : 1<‖x‖ := hR.trans_lt hr
      apply (div_le_iff₀ (by positivity : 0<‖x‖^2)).2
      have hq : 1≤‖x‖^2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg ‖x‖)]
  have h : MemLp (fun x=>a x • W x) 2 volume := by
    apply hW.of_le_mul (c:=2+R^2) (ha.aestronglyMeasurable.smul hW.aestronglyMeasurable)
    filter_upwards [] with x
    change ‖a x • W x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  refine (memLp_congr_ae ?_).1 h
  filter_upwards [] with x
  unfold a continuumMomentWeightedNormalize
  by_cases hx : x∈K
  · have hr : ‖x‖ ≤ R := by simpa [K,mem_closedBall,dist_zero_right] using hx
    rw [ite_eq_left hx,ite_eq_left hr]
    simp [Algebra.smul_def]
  · have hr : ¬‖x‖ ≤ R := by simpa [K,mem_closedBall,dist_zero_right] using hx
    rw [ite_eq_right hx,ite_eq_right hr]
    simp [Algebra.smul_def,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end MolecularGround
