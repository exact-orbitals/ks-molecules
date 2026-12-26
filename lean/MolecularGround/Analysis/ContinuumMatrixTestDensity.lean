module
public import MolecularGround.Analysis.ContinuumMatrixTestIndex
public import MolecularGround.Analysis.ContinuumMomentPhysicalDensity
public import MolecularGround.Analysis.ContinuumFredholmPhase
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumAnalyticSource_density (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0<R) (hB : 0≤B) (hT : 0≤T)
    (hθ : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤T)
    (hflat : ∀ r≤R,θ r=0) (t : ℝ) (u : ContinuumL2)
    (hZero : ∀ f : ContinuumTestIndex R, continuumMatrixBilinear ((continuumTestSource θ hθs B T R hR hB hT hθ hτ hflat f).distorted (t:ℂ)) u=0) :
    u=0 := by
  let d := fun r : ℝ=>continuumComplexContourQP ((t:ℂ)*(θ r:ℂ)) ((t:ℂ)*(r*deriv θ r:ℝ))
  have hd : Measurable d := by
    unfold d continuumComplexContourQP
    have hm := (hθs.continuous_deriv (by simp)).measurable
    have hθm := hθs.continuous.measurable
    fun_prop
  have hdne (r : ℝ) : d r≠0 := by
    unfold d continuumComplexContourQP
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro h
    have hh := congrArg Complex.re h
    simp [Complex.mul_re] at hh
  have hdin : ∀ r≤R,d r=1 := by
    intro r hr
    unfold d continuumComplexContourQP
    rw [hflat r hr,continuumDeriv_flat_left θ hθs R 0 r hflat hr]
    simp
  let C := 1+|t| * T
  have hC : 0≤C := by unfold C;positivity
  have hbound (r : ℝ) : ‖d r‖≤C := by
    unfold d C
    rw [continuumComplexContourQP_norm]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero,neg_zero,Real.exp_zero,one_mul]
    have hh := norm_add_le (1:ℂ) (Complex.I*((t:ℂ)*(r*deriv θ r:ℝ)))
    rw [norm_one,norm_mul,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hτ r) (abs_nonneg t)) 1)
  apply continuumMomentPhysical_density (fun r=>t*θ r) (continuous_const.mul hθs.continuous)
    u R hR d hd C hC hbound (fun r _=>hdne r) hdin
  · intro m hm S hS
    let f := continuumAnalyticTailSource θ hθs B T R hR hB hT hθ hτ hflat m hm S hS
    have hz := hZero (.tail m hm S hS)
    change continuumMatrixBilinear (f.distorted (t:ℂ)) u=0 at hz
    rw [continuumMatrixBilinear_apply] at hz
    rw [←hz]
    apply integral_congr_ae
    filter_upwards [continuumAnalyticTailSource_contour θ hθs B T R hR hB hT hθ hτ hflat m hm S hS t] with x hx
    change (f.distorted (t:ℂ)) x=continuumDistortionQPFactor θ (fun r=>r*deriv θ r) (t:ℂ) x*
      continuumMomentPhysicalTail (fun r=>t*θ r) m R S x at hx
    rw [hx]
    unfold continuumDistortionQPFactor d
    ring
  · intro g hg hgs
    let f := hg.toLp g
    have hf : ∀ᵐ x ∂volume,R<‖x‖→f x=0 := by
      filter_upwards [hg.coeFn_toLp] with x hx hr
      rw [hx,hgs x hr]
    let F := continuumAnalyticInnerSource θ hθs B T R hR hB hT hθ hτ hflat f hf
    have hz := hZero (.inner f hf)
    change continuumMatrixBilinear (F.distorted (t:ℂ)) u=0 at hz
    rw [continuumMatrixBilinear_apply] at hz
    change (∫ x,f x*u x)=0 at hz
    rw [←hz]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change f x=g x at hx
    rw [hx]
    by_cases hr : ‖x‖≤R
    · rw [hdin _ hr,one_mul,mul_comm]
    · rw [hgs x (lt_of_not_ge hr),mul_zero,zero_mul]

end MolecularGround
