module

public import MolecularGround.Analysis.ContinuumRadialWeightProfile
public import MolecularGround.Analysis.ContinuumWeightedContourDensity

open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialWeight_scalar (μ φ : ℝ→ℝ) (t : ℝ) :
    star ((continuumRadialWeightCos μ φ t:ℂ)+Complex.I*(continuumRadialWeightSin μ φ t:ℂ)) =
      Complex.exp ((φ t:ℂ)*Complex.I)*(Real.exp (μ t):ℂ)^2 := by
  have h : Real.exp (2*μ t)=(Real.exp (μ t))^2 := by rw [two_mul,Real.exp_add,pow_two]
  unfold continuumRadialWeightCos continuumRadialWeightSin
  rw [h]
  apply Complex.ext <;> simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.exp_re,Complex.exp_im,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,pow_two,Complex.neg_re,Complex.neg_im,Real.exp_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,one_mul,mul_one,neg_zero,neg_neg] <;> ring

theorem continuumRadialWeight_derivative_scalar (μ φ : ℝ→ℝ)
    (hm : Differentiable ℝ μ) (hp : Differentiable ℝ φ) (t : ℝ) :
    star (((deriv (continuumRadialWeightCos μ φ) t:ℝ):ℂ)+
      Complex.I*((deriv (continuumRadialWeightSin μ φ) t:ℝ):ℂ)) =
      Complex.exp ((φ t:ℂ)*Complex.I)*(Real.exp (μ t):ℂ)^2*
        (((2*deriv μ t:ℝ):ℂ)+Complex.I*((deriv φ t:ℝ):ℂ)) := by
  rw [continuumRadialWeightCos_deriv μ φ hm hp,continuumRadialWeightSin_deriv μ φ hm hp]
  have h : Real.exp (2*μ t)=(Real.exp (μ t))^2 := by rw [two_mul,Real.exp_add,pow_two]
  rw [h]
  apply Complex.ext <;> simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.exp_re,Complex.exp_im,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,pow_two,Complex.neg_re,Complex.neg_im,Real.exp_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub,one_mul,mul_one,neg_zero,neg_neg] <;> ring

end MolecularGround
