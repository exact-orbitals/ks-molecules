module

public import MolecularGround.Fractional.TrimerPlateauBound

/-! A weak product rule for bounded Lipschitz multipliers. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal Gradient

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {a : Config 3 → ℝ} {K : ℝ≥0} {A : ℝ} {u : Config 3 → ℂ}
  {du : Fin 3 × Fin 3 → Config 3 → ℂ}

private theorem weak_lip (ha : LipschitzWith K a) :
    HasWeakGradient a (fun i => partialDeriv i a) := by
  intro η hη i
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hη.compact hη.smooth (by simp)
  have he := ha.integral_lineDeriv_mul_eq (μ := volume) hL hη.compact (EuclideanSpace.single i 1)
  simp_rw [(hη.smooth.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg, neg_mul, integral_neg] at he
  rw [← neg_inj, neg_neg]
  simp only [smul_eq_mul, partialDeriv]
  rw [← he]
  refine integral_congr_ae ?_
  filter_upwards [ha.ae_differentiableAt (μ := volume)] with x hx
  rw [hx.lineDeriv_eq_fderiv, mul_comm]

private lemma tendsto_left_smul {v : ℕ → Config 3 → ℝ} {S : Set (Config 3)}
    (h : L2Limit S v a) (hu : MemLp u 2 volume) :
    Tendsto (fun k => ∫ x, v k x • u x) atTop (𝓝 (∫ x, a x • u x)) := by
  have h₀ : L2Limit Set.univ v a :=
    ⟨h.memLp, h.memLp_limit, h.tendsto, by simp, by simp⟩
  have h₁ : L2Limit Set.univ (fun k x => ‖v k x - a x‖) fun _ => 0 := by
    refine L2Limit.of_integral_sq_sub (fun k => ((h.memLp k).sub h.memLp_limit).norm)
      MemLp.zero' ?_
    simpa using h₀.tendsto_integral_sq_sub
  have ht := h₁.tendsto_integral_smul hu.norm
  simp only [smul_eq_mul, mul_zero, integral_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
  rw [← integral_sub (L2Limit.integrable_smul (h.memLp k) hu)
    (L2Limit.integrable_smul h.memLp_limit hu)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  rw [← sub_smul, norm_smul, mul_comm]

private lemma partial_lip_bound (ha : LipschitzWith K a) (i : Fin 3 × Fin 3) (x : Config 3) :
    |partialDeriv i a x| ≤ K := by
  rw [← Real.norm_eq_abs, partialDeriv]
  refine ((fderiv ℝ a x).le_opNorm _).trans ?_
  simpa using norm_fderiv_le_of_lipschitz ℝ ha (x₀ := x)

private lemma partial_lip_measurable (a : Config 3 → ℝ) (i : Fin 3 × Fin 3) :
    AEStronglyMeasurable (partialDeriv i a) volume :=
  (measurable_fderiv_apply_const ℝ a (EuclideanSpace.single i 1)).aestronglyMeasurable

theorem mul_lip (ha : LipschitzWith K a) (hA : ∀ x, |a x| ≤ A)
    (hu : HasH1Gradient u du) :
    HasH1Gradient (fun x => a x • u x) (mulGradient a u du) := by
  have hm := ha.continuous.aestronglyMeasurable (μ := volume)
  have h₁ := memLp_smul_of_bounded hm hA hu.memLp
  have h₂ i := memLp_smul_of_bounded hm hA (hu.memLp_gradient i)
  have h₃ i := memLp_smul_of_bounded (partial_lip_measurable a i)
    (partial_lip_bound ha i) hu.memLp
  refine ⟨h₁, fun i => (h₂ i).add (h₃ i), ?_⟩
  intro η hη i
  have hloc (q) : LocallyIntegrable (partialDeriv q a) volume :=
    (memLp_top_of_bound (partial_lip_measurable a q) _ (ae_of_all _ (partial_lip_bound ha q)))
      |>.locallyIntegrable le_top
  have ht : HasH1Gradient (fun x => η x • a x) (mulGradient η a (fun q => partialDeriv q a)) := by
    refine ⟨?_, fun q => ?_, (weak_lip ha).smul ha.continuous.locallyIntegrable hloc hη.smooth⟩
    · simpa only [smul_eq_mul, mul_comm] using memLp_smul_of_bounded hm hA hη.memLp
    · have h₄ := memLp_smul_of_bounded hm hA (hη.partialDeriv q).memLp
      have h₅ := memLp_smul_of_bounded (partial_lip_measurable a q)
        (partial_lip_bound ha q) hη.memLp
      unfold mulGradient
      refine MemLp.add (f := fun x => η x • partialDeriv q a x) (g := fun x => partialDeriv q η x • a x) ?_ ?_
      · simpa only [smul_eq_mul,mul_comm] using h₅
      · simpa only [smul_eq_mul,mul_comm] using h₄
  obtain ⟨S,_,v,hv,hL,hd,_⟩ := ht.exists_smoothing_compact hη.compact.smul_right
  have he := tendsto_nhds_unique (tendsto_left_smul (hd i) hu.memLp)
    (((tendsto_left_smul hL (hu.memLp_gradient i)).neg).congr (fun k =>
      (hu.weak _ (hv k) i).symm))
  have h4 := L2Limit.integrable_smul hη.memLp (h₃ i)
  have h5 := L2Limit.integrable_smul hη.memLp (h₂ i)
  have h6 := L2Limit.integrable_smul (hη.partialDeriv i).memLp h₁
  simp only [mulGradient, add_smul, smul_assoc, integral_add h4 h6, smul_add,
    integral_add h5 h4] at he ⊢
  change _ = -(∫ x, (η x • a x) • du i x) at he
  simp only [smul_assoc] at he
  linear_combination he

variable {D : ℝ} (g : EquilateralTrimer D) (R : ℝ)

theorem plateauWeight_lip : LipschitzWith 3 (plateauWeight g R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [Real.dist_eq, plateauWeight, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, dist x y := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := (plateau_lipschitz (R := R) g j).dist_le_mul (pos x j) (pos y j)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
      refine h.trans ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_pos_le (x-y) j
    _ = _ := by simp

theorem exp_plateau_bound (x : Config 3) :
    |Real.exp (plateauWeight g R x)| ≤ Real.exp (3*(D-2*R)) := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show plateau g R i (pos x i) ≤ D-2*R from min_le_right _ _)).trans_eq (by simp [mul_sub])

theorem exp_plateau_lip : ∃ L, LipschitzWith L (fun x => Real.exp (plateauWeight g R x)) := by
  let M := Real.exp (3*(D-2*R))
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have he (x y : Config 3) : Real.exp (plateauWeight g R x) - Real.exp (plateauWeight g R y)
      ≤ M * (3 * dist x y) := by
    have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (plateauWeight g R y - plateauWeight g R x))
      (Real.exp_pos (plateauWeight g R x)).le
    rw [← Real.exp_add, sub_add_cancel] at h
    have h₁ := (plateauWeight_lip g R).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_ofNat] at h₁
    refine le_trans (b := Real.exp (plateauWeight g R x) *
      (plateauWeight g R x - plateauWeight g R y)) (by linarith) ?_
    exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h₁) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (exp_plateau_bound g R x)) (by positivity))
  refine ⟨⟨M * 3, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq]
  change _ ≤ M * 3 * dist x y
  rw [mul_assoc]
  exact abs_sub_le_iff.mpr ⟨he x y, by rw [dist_comm]; exact he y x⟩

end MolecularGround.Fractional.Trimer
