module
public import MolecularGround.Analysis.ContinuumCutoffSourceIdentity
public import MolecularGround.Analysis.ContinuumFirstContourStretched
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumCutoffWeighted_radial_identity (r ν νp : ℝ) (d : R3)
    (w v : Option (Fin 3)→ℂ) :
    (∑ i : Fin 3,(d i:ℂ)*w (some i))*v none-w none*(∑ i : Fin 3,(d i:ℂ)*v (some i)) =
      (Real.exp (-ν):ℂ)*continuumWeightedReducedDerivative (Real.exp ν) r νp d w*v none-
        w none*continuumWeightedReducedDerivative 1 r 0 d v-(νp:ℂ)*w none*v none := by
  unfold continuumWeightedReducedDerivative
  have h : (Real.exp (-ν):ℂ)*(Real.exp ν:ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,one_mul,add_zero]
  rw [←mul_assoc,h,one_mul]
  ring

theorem continuumCutoffWeighted_radial_le (r ν νp : ℝ) (d : R3)
    (w v : Option (Fin 3)→ℂ) (A B C D : ℝ) (hA : 0≤A) (_hB : 0≤B) (hC : 0≤C) (_hD : 0≤D)
    (hw : ‖w none‖≤Real.exp (-ν)*A) (hv : ‖v none‖≤B)
    (hw' : ‖continuumWeightedReducedDerivative (Real.exp ν) r νp d w‖≤C)
    (hv' : ‖continuumWeightedReducedDerivative 1 r 0 d v‖≤D) :
    ‖(∑ i : Fin 3,(d i:ℂ)*w (some i))*v none-w none*(∑ i : Fin 3,(d i:ℂ)*v (some i))‖ ≤
      Real.exp (-ν)*(C*B+A*D+|νp| *A*B) := by
  rw [continuumCutoffWeighted_radial_identity r ν νp]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_sub_le ((Real.exp (-ν):ℂ)*continuumWeightedReducedDerivative (Real.exp ν) r νp d w*v none)
    (w none*continuumWeightedReducedDerivative 1 r 0 d v)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)] at h1 ⊢
  rw [Real.norm_eq_abs νp]
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hw' (Real.exp_nonneg (-ν))) hv (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul hw hv' (norm_nonneg _) (by positivity)
  have h4 := mul_le_mul (mul_le_mul_of_nonneg_left hw (abs_nonneg νp)) hv (norm_nonneg _) (by positivity)
  have h5 := add_le_add (h1.trans (add_le_add h2 h3)) h4
  exact h5.trans_eq (by ring)

end MolecularGround
