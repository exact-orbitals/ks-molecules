module

public import MolecularGround.Fractional.TrimerBridgeTrialSites
public import MolecularGround.Fractional.TrimerBridgeFrame

/-! The normalized exponential frame is globally Lipschitz, including at
the nuclei and in the tail where its numerator tends to zero. -/

open MeasureTheory Filter
open scoped InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {D : ℝ}

private lemma site_unit (i : Fin 3) : ‖bridgeTrialSite (49/100) i‖ = 1 := by
  have h := inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num) i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (bridgeTrialSite (49/100) i)]

lemma bridgeTrial_weight_le (g : EquilateralTrimer D) (x : R3) (i : Fin 3) :
    Real.exp (-dist x (g.position i)) ≤ ‖bridgeTrialNumerator g x‖ := by
  have h := real_inner_le_norm (bridgeTrialNumerator g x) (bridgeTrialSite (49/100) i)
  rw [site_unit,mul_one] at h
  refine le_trans ?_ h
  unfold bridgeTrialNumerator
  rw [sum_inner]
  simp only [real_inner_smul_left,inner_bridgeTrialSite (c := 49/100) (by norm_num) (by norm_num)]
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
  · simp
  split <;> positivity

private lemma weight_sub (g : EquilateralTrimer D) (x y : R3) (i : Fin 3) :
    Real.exp (-dist x (g.position i)) - Real.exp (-dist y (g.position i)) ≤
      ‖bridgeTrialNumerator g x‖ * dist x y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bridgeTrial_weight_le g x i) dist_nonneg)
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (dist x (g.position i) - dist y (g.position i)))
    (Real.exp_pos (-dist x (g.position i))).le
  rw [← Real.exp_add,sub_eq_add_neg (dist x (g.position i)) (dist y (g.position i)),neg_add_cancel_left] at h
  have hd := dist_triangle y x (g.position i)
  rw [dist_comm y x] at hd
  linarith [mul_le_mul_of_nonneg_left
    (show dist y (g.position i) - dist x (g.position i) ≤ dist x y by linarith)
    (Real.exp_pos (-dist x (g.position i))).le]

private lemma numerator_sub (g : EquilateralTrimer D) (x y : R3)
    (h : ‖bridgeTrialNumerator g y‖ ≤ ‖bridgeTrialNumerator g x‖) :
    ‖bridgeTrialNumerator g x - bridgeTrialNumerator g y‖ ≤
      3 * (‖bridgeTrialNumerator g x‖ * dist x y) := by
  unfold bridgeTrialNumerator
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖bridgeTrialNumerator g x‖ * dist x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_smul,norm_smul,site_unit,mul_one,Real.norm_eq_abs,abs_le]
      have hh := weight_sub g y x i
      rw [dist_comm y x] at hh
      exact ⟨by linarith [mul_le_mul_of_nonneg_right h (dist_nonneg (x := x) (y := y))],
        weight_sub g x y i⟩
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num [bridgeTrialNumerator]

private lemma unit_sub (g : EquilateralTrimer D) (x y : R3)
    (h : ‖bridgeTrialNumerator g y‖ ≤ ‖bridgeTrialNumerator g x‖) :
    dist (bridgeTrialUnit g x) (bridgeTrialUnit g y) ≤ 6 * dist x y := by
  have he (z : R3) : ‖bridgeTrialNumerator g z‖ • bridgeTrialUnit g z = bridgeTrialNumerator g z :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (bridgeTrialNumerator_ne_zero g z)) _
  rw [dist_eq_norm]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (bridgeTrialNumerator_ne_zero g x))
  rw [← Real.norm_of_nonneg (norm_nonneg (bridgeTrialNumerator g x))]
  rw [← norm_smul,smul_sub,he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (bridgeTrialNumerator g y) _).trans ?_
  have hh : ‖bridgeTrialNumerator g y - ‖bridgeTrialNumerator g x‖ • bridgeTrialUnit g y‖ ≤
      ‖bridgeTrialNumerator g x - bridgeTrialNumerator g y‖ := by
    conv_lhs => arg 1; lhs; rw [← he y]
    rw [← sub_smul,norm_smul,norm_bridgeTrialUnit,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  linarith [numerator_sub g x y h]

theorem lipschitz_bridgeTrialUnit (g : EquilateralTrimer D) :
    LipschitzWith 6 (bridgeTrialUnit g) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  norm_num
  rcases le_total ‖bridgeTrialNumerator g y‖ ‖bridgeTrialNumerator g x‖ with h|h
  · exact unit_sub g x y h
  rw [dist_comm,dist_comm x y]
  exact unit_sub g y x h

variable (g : EquilateralTrimer D)

lemma bridgeTrial_deriv_bound (i : Fin 3) (x : R3) :
    ‖partialDeriv i (bridgeTrialUnit g) x‖ ≤ 6 := by
  unfold partialDeriv
  refine ((fderiv ℝ _ x).le_opNorm _).trans ?_
  simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitz_bridgeTrialUnit g) (x₀ := x)

lemma bridgeTrial_deriv_mem (i : Fin 3) :
    MemLp (partialDeriv i (bridgeTrialUnit g)) ∞ volume :=
  memLp_top_of_bound (measurable_fderiv_apply_const ℝ _ (EuclideanSpace.single i 1)).aestronglyMeasurable
    6 (ae_of_all _ (bridgeTrial_deriv_bound g i))

lemma bridgeTrial_mem : MemLp (bridgeTrialUnit g) ∞ volume :=
  memLp_top_of_bound (lipschitz_bridgeTrialUnit g).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_bridgeTrialUnit g x).le)

theorem bridgeTrial_local :
    IsLocalH1 Set.univ (bridgeTrialUnit g) (fun i => partialDeriv i (bridgeTrialUnit g)) := by
  have h0 : LocallyMemLp Set.univ (bridgeTrialUnit g) ∞ := .of_memLp (bridgeTrial_mem g)
  have h1 (i : Fin 3) : LocallyMemLp Set.univ (partialDeriv i (bridgeTrialUnit g)) ∞ :=
    .of_memLp (bridgeTrial_deriv_mem g i)
  refine ⟨h0,fun i => (h1 i).mono_exponent le_top,fun η hη hs i => ?_⟩
  refine ext_inner_left ℝ fun z => ?_
  let L := innerSL ℝ z
  change L _ = L _
  have hd := hη.partialDeriv i
  rw [map_neg,← L.integral_comp_comm (h0.integrable_smul le_top hd.smooth.continuous
    hd.compact (Set.subset_univ _)),← L.integral_comp_comm ((h1 i).integrable_smul le_top
      hη.smooth.continuous hη.compact hs)]
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hη.compact hη.smooth (by simp)
  have he := (L.lipschitzWith.comp (lipschitz_bridgeTrialUnit g)).integral_lineDeriv_mul_eq
    (μ := volume) hK hη.compact (EuclideanSpace.single i 1)
  simp_rw [(hη.smooth.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg,neg_mul,integral_neg] at he
  rw [← neg_inj, neg_neg]
  simp only [map_smul,smul_eq_mul,partialDeriv,Function.comp_apply] at he ⊢
  rw [← he]
  refine integral_congr_ae ?_
  filter_upwards [(lipschitz_bridgeTrialUnit g).ae_differentiableAt (μ := volume)] with x hx
  have hL := L.hasFDerivAt.comp x hx.hasFDerivAt
  rw [hL.differentiableAt.lineDeriv_eq_fderiv,hL.fderiv,ContinuousLinearMap.comp_apply,mul_comm]

theorem bridgeTrial_tangent (i : Fin 3) :
    ∀ᵐ x, ⟪bridgeTrialUnit g x, partialDeriv i (bridgeTrialUnit g) x⟫_ℝ = 0 := by
  have h := bridgeTrial_local g
  have he := (h.inner isOpen_univ h).gradient_ae_eq (IsLocalH1.const (1:ℝ))
    (ae_of_all _ fun x => by simp [norm_bridgeTrialUnit]) i
  filter_upwards [he] with x hx
  rw [real_inner_comm (bridgeTrialUnit g x)] at hx
  linarith

theorem bridgeTrial_root_gradient {ρ : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}
    (hs : HasH1Gradient (fun x => √(ρ x)) ds) :
    HasH1Gradient (fun x => √(ρ x) • bridgeTrialUnit g x) (fun i x =>
      √(ρ x) • partialDeriv i (bridgeTrialUnit g) x + ds i x • bridgeTrialUnit g x) := by
  have hw : HasWeakGradientOn Set.univ (fun x => √(ρ x)) ds :=
    fun η hη _ i => hs.weak η hη i
  have h := bridgeTrial_local g
  refine ⟨hs.memLp.smul (bridgeTrial_mem g),fun i =>
    (hs.memLp.smul (bridgeTrial_deriv_mem g i)).add ((hs.memLp_gradient i).smul (bridgeTrial_mem g)),
    fun η hη i => ?_⟩
  exact hw.bilin isOpen_univ (ContinuousLinearMap.lsmul ℝ ℝ) (.of_memLp hs.memLp)
    (fun i => .of_memLp (hs.memLp_gradient i)) h.weak h.memLp_two h.gradient η hη (Set.subset_univ _) i

end MolecularGround.Fractional
