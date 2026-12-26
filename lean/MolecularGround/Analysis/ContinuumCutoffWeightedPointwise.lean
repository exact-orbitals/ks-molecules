module
public import MolecularGround.Analysis.ContinuumCutoffWeightedAlgebra
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumCutoffEnergy (ν : ℝ→ℝ) (e : ℝ) (v : ContinuumPhysicalH1) (x : R3) : ℝ :=
  continuumWeightedKineticDensity continuumPhysicalH1Jet ν v x+
  continuumWeightedMassDensity continuumPhysicalH1Jet ν e v x

theorem continuumCutoffEnergy_nonneg (ν : ℝ→ℝ) (e : ℝ) (he : 0≤e)
    (v : ContinuumPhysicalH1) (x : R3) (hx : x≠0) :
    0≤continuumCutoffEnergy ν e v x :=
  add_nonneg (continuumWeightedKineticDensity_nonneg _ _ _ _ hx)
    (continuumWeightedMassDensity_nonneg _ _ _ he _ _)

theorem continuumCutoffEnergy_radial (ν : ℝ→ℝ) (e : ℝ) (he : 0≤e)
    (v : ContinuumPhysicalH1) (x : R3) (hx : x≠0) :
    ‖continuumWeightedReducedDerivative (Real.exp (ν ‖x‖)) ‖x‖ (deriv ν ‖x‖)
      (continuumDirection x) (fun i=>continuumPhysicalH1Jet i v x)‖ ≤
      Real.sqrt (continuumCutoffEnergy ν e v x) := by
  apply Real.le_sqrt_of_sq_le
  have h := continuumWeightedAngularSq_nonneg ‖x‖ (Real.exp (ν ‖x‖)) (continuumDirection x)
    (fun i=>continuumPhysicalH1Jet i v x) (continuumDirection_sum_sq x hx)
  unfold continuumCutoffEnergy continuumWeightedKineticDensity
  dsimp only
  exact (le_add_of_nonneg_right (div_nonneg h (sq_nonneg ‖x‖))).trans
    (le_add_of_nonneg_right (continuumWeightedMassDensity_nonneg continuumPhysicalH1Jet ν e he v x))

theorem continuumCutoffEnergy_value (ν : ℝ→ℝ) (e t : ℝ) (he : 0≤e)
    (v : ContinuumPhysicalH1) (x : R3) (hx : x≠0) (ht : ‖x‖≤t) :
    ‖continuumPhysicalH1Jet none v x‖ ≤
      Real.exp (-ν ‖x‖)*(Real.sqrt t*Real.sqrt (continuumCutoffEnergy ν e v x)) := by
  have hr := norm_pos_iff.2 hx
  have htp := hr.trans_le ht
  let H := continuumCutoffEnergy ν e v x
  have hH := continuumCutoffEnergy_nonneg ν e he v x hx
  have hK := continuumWeightedKineticDensity_nonneg continuumPhysicalH1Jet ν v x hx
  let U := (Real.exp (ν ‖x‖):ℂ)*continuumPhysicalH1Jet none v x
  have hSq : ‖U‖^2 ≤ t*H := by
    have hD : ‖U‖^2 / ‖x‖ ≤ H := by
      unfold H continuumCutoffEnergy continuumWeightedMassDensity U
      dsimp only
      linarith [mul_nonneg he (sq_nonneg ‖(Real.exp (ν ‖x‖):ℂ)*continuumPhysicalH1Jet none v x‖)]
    exact ((div_le_iff₀ hr).1 hD).trans (by
      rw [mul_comm H]
      exact mul_le_mul_of_nonneg_right ht hH)
  have hU : ‖U‖ ≤ Real.sqrt t*Real.sqrt H := by
    rw [←Real.sqrt_mul htp.le]
    exact Real.le_sqrt_of_sq_le hSq
  unfold U at hU
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)] at hU
  have h := mul_le_mul_of_nonneg_left hU (Real.exp_nonneg (-ν ‖x‖))
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h
  exact h

theorem continuumCutoffWeighted_pointwise (ν φ θ τ : ℝ→ℝ) (e s t b D m : ℝ)
    (he : 0≤e) (hb : 0≤b) (hD : 0≤D)
    (y z : ContinuumPhysicalH1) (x : R3) (hx : x≠0)
    (_hs : s≤‖x‖) (ht : ‖x‖≤t)
    (hm : m≤ν ‖x‖) (hφ : |deriv φ ‖x‖| ≤ b) (hν : |deriv ν ‖x‖| ≤ D) :
    let J := continuumPhysicalH1Jet
    let F := ((deriv φ ‖x‖:ℝ):ℂ)/(2*continuumContourQP (θ ‖x‖) (τ ‖x‖))*
      ((∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) y x)*J none z x-
        J none y x*(∑ i : Fin 3,(continuumDirection x i:ℂ)*J (some i) z x))
    ‖F‖ ≤ b/2*Real.exp (-m)*(2*Real.sqrt t+D*t)*
      (Real.sqrt (continuumCutoffEnergy ν e y x)*Real.sqrt (continuumCutoffEnergy (fun _=>0) e z x)) := by
  intro J F
  let Y := Real.sqrt (continuumCutoffEnergy ν e y x)
  let Z := Real.sqrt (continuumCutoffEnergy (fun _=>0) e z x)
  let w := fun i=>J i y x
  let v := fun i=>J i z x
  have ht0 : 0≤t := (norm_nonneg x).trans ht
  have hY : 0≤Y := Real.sqrt_nonneg _
  have hZ : 0≤Z := Real.sqrt_nonneg _
  have hvaly : ‖w none‖≤Real.exp (-ν ‖x‖)*(Real.sqrt t*Y) :=
    continuumCutoffEnergy_value ν e t he y x hx ht
  have hvalz : ‖v none‖≤Real.sqrt t*Z := by
    simpa [v,J,Z] using continuumCutoffEnergy_value (fun _=>0) e t he z x hx ht
  have hrady : ‖continuumWeightedReducedDerivative (Real.exp (ν ‖x‖)) ‖x‖ (deriv ν ‖x‖) (continuumDirection x) w‖≤Y :=
    continuumCutoffEnergy_radial ν e he y x hx
  have hradz : ‖continuumWeightedReducedDerivative 1 ‖x‖ 0 (continuumDirection x) v‖≤Z := by
    simpa [v,J,Z] using continuumCutoffEnergy_radial (fun _=>0) e he z x hx
  have h := continuumCutoffWeighted_radial_le ‖x‖ (ν ‖x‖) (deriv ν ‖x‖) (continuumDirection x) w v
    (Real.sqrt t*Y) (Real.sqrt t*Z) Y Z (by positivity) (by positivity) hY hZ hvaly hvalz hrady hradz
  have hcoef : ‖((deriv φ ‖x‖:ℝ):ℂ)/(2*continuumContourQP (θ ‖x‖) (τ ‖x‖))‖ ≤ b/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_ofNat]
    have hq := (continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).1
    apply (div_le_iff₀ (by positivity : 0<2*‖continuumContourQP (θ ‖x‖) (τ ‖x‖)‖)).2
    calc
      _ ≤ b := hφ
      _ ≤ b/2*(2*‖continuumContourQP (θ ‖x‖) (τ ‖x‖)‖) := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hq)]
  have hE : Real.exp (-ν ‖x‖)≤Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
  have hN : Y*(Real.sqrt t*Z)+(Real.sqrt t*Y)*Z+|deriv ν ‖x‖| *(Real.sqrt t*Y)*(Real.sqrt t*Z) ≤
      (2*Real.sqrt t+D*t)*(Y*Z) := calc
    _ ≤ Y*(Real.sqrt t*Z)+(Real.sqrt t*Y)*Z+D*(Real.sqrt t*Y)*(Real.sqrt t*Z) := by
      gcongr
    _ = _ := by ring_nf;rw [Real.sq_sqrt ht0];ring
  unfold F
  rw [norm_mul]
  exact (mul_le_mul hcoef h (norm_nonneg _) (by positivity)).trans (by
    have hN0 : 0≤(2*Real.sqrt t+D*t)*(Y*Z) := by positivity
    have hh := mul_le_mul hE hN (by positivity) (Real.exp_nonneg _)
    have hh' := mul_le_mul_of_nonneg_left hh (show 0≤b/2 by positivity)
    exact hh'.trans_eq (by ring))

end MolecularGround
