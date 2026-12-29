module

public import MolecularGround.Fractional.TrimerTrialEnergy

/-! Nearest-site rescaling removes the leading exponential before taking
differences. This controls all partial derivatives, also at the nuclei. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

private def ratio (i j : Fin 3) (x : R3) :=
  Real.exp (dist x (g.position i) - dist x (g.position j))

private def scaled (i : Fin 3) (x : R3) :=
  ∑ j, ratio g i j x • bridgeTrialSite (49/100) j

private theorem scaled_eq (i : Fin 3) (x : R3) :
    scaled g i x = Real.exp (dist x (g.position i)) • bridgeTrialNumerator g x := by
  simp only [scaled,ratio,bridgeTrialNumerator,Finset.smul_sum,smul_smul,
    ← Real.exp_add,sub_eq_add_neg]

private theorem scaled_ge (i : Fin 3) (x : R3) : 1 ≤ ‖scaled g i x‖ := by
  rw [scaled_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (bridgeTrial_weight_le g x i)
    (Real.exp_pos (dist x (g.position i))).le
  rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h

private theorem scaled_unit (i : Fin 3) (x : R3) :
    ‖scaled g i x‖ • bridgeTrialUnit g x = scaled g i x := by
  rw [scaled_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_smul,
    bridgeTrialUnit,smul_inv_smul₀ (norm_ne_zero_iff.mpr (bridgeTrialNumerator_ne_zero g x))]

private theorem unit_scaled_sub (i : Fin 3) (x y : R3) :
    ‖bridgeTrialUnit g y - bridgeTrialUnit g x‖ ≤ 2 * ‖scaled g i y - scaled g i x‖ := by
  have h : ‖scaled g i x - ‖scaled g i y‖ • bridgeTrialUnit g x‖ ≤
      ‖scaled g i y - scaled g i x‖ := by
    conv_lhs => arg 1; lhs; rw [← scaled_unit g i x]
    rw [← sub_smul,norm_smul,norm_bridgeTrialUnit,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  refine (le_mul_of_one_le_left (norm_nonneg _) (scaled_ge g i y)).trans ?_
  rw [← Real.norm_of_nonneg (norm_nonneg (scaled g i y)),← norm_smul,smul_sub,scaled_unit]
  linarith [norm_sub_le_norm_sub_add_norm_sub (scaled g i y) (scaled g i x)
    (‖scaled g i y‖ • bridgeTrialUnit g x)]

private lemma ratio_sub (i j : Fin 3) (x y : R3) :
    ratio g i j x - ratio g i j y ≤ ratio g i j x * (2 * dist x y) := by
  let f (z : R3) := dist z (g.position i) - dist z (g.position j)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f y - f x)) (Real.exp_pos (f x)).le
  rw [← Real.exp_add,add_sub_cancel] at h
  have hd : f x - f y ≤ 2 * dist x y := by
    unfold f
    linarith [dist_triangle x y (g.position i),dist_triangle y x (g.position j),dist_comm y x]
  change Real.exp (f x) - Real.exp (f y) ≤ Real.exp (f x) * _
  linarith [mul_le_mul_of_nonneg_left hd (Real.exp_pos (f x)).le]

lemma bridgeTrial_suppression (i : Fin 3) (x : R3) {r : ℝ}
    (hr : ∀ j, j ≠ i → r ≤ dist x (g.position j)) :
    ‖fderiv ℝ (bridgeTrialUnit g) x‖ ≤ 24 * Real.exp (dist x (g.position i) - r) := by
  let A := Real.exp (dist x (g.position i) - r)
  have ha : 0 < A := Real.exp_pos _
  have hx (j : Fin 3) (h : j ≠ i) : ratio g i j x ≤ A :=
    Real.exp_le_exp.mpr (sub_le_sub le_rfl (hr j h))
  have hb : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → ratio g i j y ≤ 2*A := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hc : Continuous (ratio g i j) := by unfold ratio; fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show ratio g i j x < 2*A by linarith [hx j h]))] with y hy _
    exact hy.le
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [hb] with y hy
  rw [← dist_eq_norm y x]
  refine (unit_scaled_sub g i x y).trans ?_
  unfold scaled
  rw [← Finset.sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  calc
    _ ≤ 2 * ∑ _ : Fin 3, 4*A * dist y x := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
      by_cases hj : j = i
      · subst j; simp [ratio]; positivity
      have hu : ‖bridgeTrialSite (49/100) j‖ = 1 := by
        have h := inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num) j j
        rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (bridgeTrialSite (49/100) j)]
      rw [← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_le]
      have h1 := ratio_sub g i j x y
      rw [dist_comm x y] at h1
      have hd : 0 ≤ dist y x := dist_nonneg
      constructor
      · linarith [mul_le_mul_of_nonneg_right (hx j hj) hd,mul_nonneg ha.le hd]
      linarith [ratio_sub g i j y x,mul_le_mul_of_nonneg_right (hy j hj) hd]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];unfold A;ring

theorem bridgeTrial_density_suppression (i : Fin 3) (x : R3) {r ν C : ℝ}
    (hr : ∀ j, j ≠ i → r ≤ dist x (g.position j)) (hν : 0 ≤ ν)
    (hC : ν ≤ C * Real.exp (-2 * dist x (g.position i))) :
    ν * (∑ k, ‖partialDeriv k (bridgeTrialUnit g) x‖ ^ 2) ≤ 1728*C * Real.exp (-2*r) := by
  have h (k : Fin 3) : ‖partialDeriv k (bridgeTrialUnit g) x‖ ≤
      24 * Real.exp (dist x (g.position i) - r) := by
    unfold partialDeriv
    refine ((fderiv ℝ _ x).le_opNorm _).trans ?_
    simpa using bridgeTrial_suppression g i x hr
  calc
    _ ≤ C * Real.exp (-2 * dist x (g.position i)) *
        ∑ _ : Fin 3, (24 * Real.exp (dist x (g.position i) - r)) ^ 2 :=
      mul_le_mul hC (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) _)
        (by positivity) (hν.trans hC)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq (Real.exp _),
        ← Real.exp_add]
      have he : Real.exp (-2*r) = Real.exp (-2 * dist x (g.position i)) *
          Real.exp (dist x (g.position i) - r + (dist x (g.position i) - r)) := by
        rw [← Real.exp_add];congr 1;ring
      rw [he];ring

end MolecularGround.Fractional.Trimer
