module

public import MolecularGround.Analysis.Modulus

/-! The square root of a finite nonnegative mixture is the norm of its weighted square roots. -/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- Finite nonnegative mixtures preserve the square-root Sobolev gradient. -/
theorem rootGradient_weighted_sum {ι : Type*} [Fintype ι] {d : ι → R3 → ℝ} {w : ι → ℝ}
    (hn : ∀ i x, 0 ≤ d i x) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, ∃ g, HasH1Gradient (fun x => √(d i x)) g) :
    ∃ g, HasH1Gradient (fun x => √(∑ i, w i * d i x)) g := by
  choose g hg using hg
  let u : R3 → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 fun i => √(w i) * √(d i x)
  let du : Fin 3 → R3 → EuclideanSpace ℝ ι :=
    fun j x => WithLp.toLp 2 fun i => √(w i) * g i j x
  have hpart (i : ι) := (hg i).const_smul √(w i)
  have hU : HasH1Gradient u du := by
    refine ⟨MemLp.of_eval_piLp fun i => (hpart i).memLp,
      fun j => MemLp.of_eval_piLp fun i => (hpart i).memLp_gradient j, ?_⟩
    intro η hη j
    ext i
    rw [PiLp.neg_apply, eval_integral_piLp, eval_integral_piLp]
    · exact (hpart i).weak η hη j
    · exact fun i => L2Limit.integrable_smul hη.memLp ((hpart i).memLp_gradient j)
    · exact fun i => L2Limit.integrable_smul (hη.partialDeriv j).memLp (hpart i).memLp
  have heu : (fun x => √(∑ i, w i * d i x)) = fun x => ‖u x‖ := by
    funext x
    have hsq : ‖u x‖ ^ 2 = ∑ i, w i * d i x := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖√(w i) * √(d i x)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hn i x)]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [heu]
  exact ⟨_, hU.norm⟩

end MolecularGround.Fractional
