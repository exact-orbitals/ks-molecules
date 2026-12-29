module

public import MolecularGround.Fractional.TrimerPlateauBound

/-! Extension of the plateau conjugation bound from compact tests to H¹. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R : ℝ}

def plateauCost (g : EquilateralTrimer D) (R : ℝ) (x : Config 3) :=
  1/2 * ‖∇ (plateauWeight g R) x‖ ^ 2

lemma plateauCost_le (g : EquilateralTrimer D) (hD : 2*R ≤ D) (x : Config 3) :
    |plateauCost g R x| ≤ 3 / 2 := by
  rw [abs_of_nonneg (show 0 ≤ plateauCost g R x by unfold plateauCost; positivity)]
  refine (plateauWeight_gradient g x).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (1/2:ℝ) := by
      refine Finset.sum_le_sum fun j _ => (plateau_gradient g hD j (pos x j)).trans ?_
      rw [Set.indicator]; split <;> norm_num
    _ = _ := by norm_num

lemma plateauCost_measurable (g : EquilateralTrimer D) (R : ℝ) :
    Measurable (plateauCost g R) := by
  unfold plateauCost
  simp only [gradient, LinearIsometryEquiv.norm_map]
  exact measurable_const.mul ((measurable_fderiv ℝ _).norm.pow_const _)

theorem eventually_plateau_H1 :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (E : ℝ),
      (E : EReal) ≤ groundEnergy g.molecule 3 →
      ∀ (f : Config 3 → ℂ) (df : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient f df →
        (∫ x, plateauCost g (2 * √D) x * ‖f x‖ ^ 2) ≤
        energyForm g.molecule f df - (E - 21/(2 * √D)) * ∫ x, ‖f x‖ ^ 2 := by
  filter_upwards [eventually_plateau_conjugation, eventually_ge_atTop (16:ℝ)]
    with D h hD g E hE f df hf
  have hd : 2 * (2 * √D) ≤ D := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), sq_nonneg (√D - 4)]
  obtain ⟨u, hu, hL, hG⟩ := exists_smoothCompact_H1_l2Limit hf
  have hq := tendsto_coulombEnergyForm (mol := g.molecule)
    (fun k => (hu k).hasH1Gradient) hf hL hG
  have hp := (hL.smul (plateauCost_measurable g (2*√D)).aestronglyMeasurable
    (fun x _ => plateauCost_le g hd x)).integral_inner hL
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hp
  exact le_of_tendsto_of_tendsto hp (hq.sub (hL.tendsto_integral_sq.const_mul _))
    (Eventually.of_forall fun k => h g E hE _ (hu k))

end MolecularGround.Fractional.Trimer
