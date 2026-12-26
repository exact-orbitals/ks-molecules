module

public import MolecularGround.Analysis.ContinuumExactWeakForm

open MeasureTheory Filter Set
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- The source term of the basic estimate is at most the product of two weighted `L²` norms. It uses
only a pointwise bound of the contour coefficient. -/
theorem continuumWeightedSource_bound (g : R3→ℂ) (f s : R3→ℝ)
    (hf : MemLp f 2 volume) (hs : MemLp s 2 volume) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ x, ‖g x‖≤C*(f x*s x)) :
    ‖∫ x,g x‖≤C*(‖hf.toLp f‖*‖hs.toLp s‖) := by
  let F := hf.toLp f
  let S := hs.toLp s
  have hI : Integrable (fun x => f x*s x) := by
    apply (L2.integrable_inner (𝕜:=ℝ) F S).congr
    filter_upwards [hf.coeFn_toLp,hs.coeFn_toLp] with x hx hy
    rw [hx,hy]
    simp [RCLike.inner_apply,mul_comm]
  have hEq : (∫ x,f x*s x)=inner ℝ F S := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hs.coeFn_toLp] with x hx hy
    rw [hx,hy]
    simp [RCLike.inner_apply,mul_comm]
  calc
    _ ≤ ∫ x,C*(f x*s x) := norm_integral_le_of_norm_le (hI.const_mul C) h
    _ = C*inner ℝ F S := by rw [integral_const_mul,hEq]
    _ ≤ C*(‖F‖*‖S‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hC

end MolecularGround
