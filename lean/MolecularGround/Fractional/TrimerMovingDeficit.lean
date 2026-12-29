module

public import MolecularGround.Fractional.TrimerIonMovingProjection
public import MolecularGround.Fractional.TrimerLocalIonicMonopole

/-! Clipped monopole error on the entire moving vacancy span. -/

open Filter MeasureTheory Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

open AtomicProfile ReciprocalCrossing

variable {D A K d : ℝ} (g : EquilateralTrimer D) (T : AtomicTrial (D/8) K)

def movingDeficit (d : ℝ) (x : R3) (y : Config 2) :=
  max 0 ((∑ i, 1/‖x-g.position i‖) - 1/d - ∑ j, 1/max ‖x-pos y j‖ d)

lemma vacancy_identity (a : Fin 2 ↪ Fin 3) :
    ∃ i : Fin 3, ∀ d x y, movingDeficit g d x y =
      vacancyDeficit d x (fun j => g.position (a j)) (g.position i) (pos y) := by
  let J := Finset.univ.map a
  have hJ : J.card = 2 := by simp [J]
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ∉ J := by
    by_contra! hn
    have h : J = Finset.univ := Finset.eq_univ_of_forall hn
    simp [h] at hJ
  have he : insert i J = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem hi,hJ];simp)
  refine ⟨i,fun d x y => ?_⟩
  have hf : (∑ k, 1/‖x-g.position k‖) = 1/‖x-g.position i‖ + ∑ j, 1/‖x-g.position (a j)‖ := by
    rw [← he,Finset.sum_insert hi,Finset.sum_map]
  rw [movingDeficit,hf,vacancyDeficit,Finset.sum_sub_distrib]
  congr 1
  ring

lemma movingDeficit_measurable (d : ℝ) (x : R3) : Measurable (movingDeficit g d x) := by
  have hh (j : Fin 2) : Measurable fun y : Config 2 => pos y j := (continuous_pos j).measurable
  unfold movingDeficit
  exact measurable_const.max (measurable_const.sub (Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.div ((measurable_const.sub (hh i)).norm.max measurable_const)))

lemma movingDeficit_bounds {x : R3} (hd : 0 < d) (hr : ∀ i, d ≤ ‖x-g.position i‖)
    (a : Fin 2 ↪ Fin 3) (y : Config 2) :
    0 ≤ movingDeficit g d x y ∧ movingDeficit g d x y ≤ 2/d ∧
    movingDeficit g d x y ≤ (∑ j, ‖pos y j - g.position (a j)‖)/d^2 := by
  obtain ⟨i,he⟩ := vacancy_identity g a
  rw [he]
  exact vacancyDeficit_bounds hd x (pos y) _ _ (fun j => hr (a j)) (hr i)

private lemma site_moment {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (he : u ≤ exp (-r)) :
    u^2 ≤ exp (-r) ∧ r*u^2 ≤ exp (-r) := by
  refine ⟨by nlinarith [exp_le_one_iff.mpr (neg_nonpos.mpr hr)],?_⟩
  have hs : r*u ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left he hr).trans ?_
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp r]
  nlinarith [mul_le_mul_of_nonneg_right hs hu]

private lemma moment_bound (ht : Accurate T A) (a : Fin 2 ↪ Fin 3) (y : Config 2) :
    (∑ j, ‖pos y j - g.position (a j)‖) * ‖T.ionProduct g a y‖^2 ≤
      2 * ∏ j, exp (-‖pos y j - g.position (a j)‖) := by
  have hh (i : Fin 2) := ht.2.1 (pos y i - g.position (a i))
  have hm (i : Fin 2) := site_moment (norm_nonneg _) (hh i).1 (hh i).2
  have h₁ := mul_le_mul (hm 0).2 (hm 1).1 (sq_nonneg _) (exp_pos _).le
  have h₂ := mul_le_mul (hm 0).1 (hm 1).2 (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (exp_pos _).le
  simp only [Fin.sum_univ_two,AtomicTrial.ionProduct,cellProbe,Fin.prod_univ_two,norm_mul,
    AtomicTrial.site,AtomicTrial.translate,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith

lemma ordered_deficit_bound (ht : Accurate T A) {x : R3} (hd : 0 < d)
    (hr : ∀ i, d ≤ ‖x-g.position i‖) (a : Fin 2 ↪ Fin 3) :
    Integrable (fun y => movingDeficit g d x y * ‖T.ionProduct g a y‖^2) ∧
    (∫ y, movingDeficit g d x y * ‖T.ionProduct g a y‖^2) ≤ 2*(8*π)^2/d^2 := by
  let f (i : Fin 2) (w : R3) := exp (-‖w-g.position (a i)‖)
  have he := hydrogen_mass (k := 1) (by norm_num)
  norm_num at he
  have hi (i : Fin 2) : Integrable (f i) := by
    simpa only [f,Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-g.position (a i))).integrable_comp_of_integrable he.1
  have hh := (integrable_pos_prod hi).const_mul (2/d^2)
  have hl (y : Config 2) : movingDeficit g d x y * ‖T.ionProduct g a y‖^2 ≤
      2/d^2 * ∏ j, f j (pos y j) := by
    refine (mul_le_mul_of_nonneg_right (movingDeficit_bounds g hd hr a y).2.2
      (sq_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (moment_bound g T ht a y) (sq_nonneg _)
  have hm := (movingDeficit_measurable g d x).aestronglyMeasurable.mul
    ((T.ionProduct_mem g a).aestronglyMeasurable.norm.pow 2)
  have h := hh.mono_nonneg hm (ae_of_all _ fun y =>
    mul_nonneg (movingDeficit_bounds g hd hr a y).1 (sq_nonneg _)) (ae_of_all _ hl)
  refine ⟨h,(integral_mono h hh hl).trans_eq ?_⟩
  have hf (i) : (∫ y, f i y) = 8*π :=
    (integral_sub_right_eq_self (fun y => exp (-‖y‖)) (g.position (a i))).trans he.2
  rw [integral_const_mul,integral_pos_prod]
  simp [hf]
  ring

lemma ordered_disjoint (hdD : 0 < D) {a b : Fin 2 ↪ Fin 3} (hab : a ≠ b)
    (y : Config 2) (ha : T.ionProduct g a y ≠ 0) : T.ionProduct g b y = 0 := by
  have h : (a : Fin 2 → Fin 3) ≠ b := fun h => hab (Function.Embedding.ext (congrFun h))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  by_contra hb
  have he := dist_triangle_left (g.position (a i)) (g.position (b i)) (pos y i)
  rw [g.equilateral _ _ hi] at he
  linarith [T.ionProduct_support g a ha i,T.ionProduct_support g b hb i]

lemma ordered_sq_sum (hdD : 0 < D) (c : (Fin 2 ↪ Fin 3) → ℂ) (y : Config 2) :
    ‖∑ a, c a • T.ionProduct g a y‖^2 = ∑ a, ‖c a‖^2 * ‖T.ionProduct g a y‖^2 := by
  by_cases h : ∃ a : Fin 2 ↪ Fin 3, T.ionProduct g a y ≠ 0
  · obtain ⟨a,ha⟩ := h
    have hz b (hb : b ≠ a) := ordered_disjoint g T hdD hb.symm y ha
    rw [Finset.sum_eq_single a (fun b _ h => by simp [hz b h]) (by simp),
      Finset.sum_eq_single a (fun b _ h => by simp [hz b h]) (by simp),norm_smul,mul_pow]
  push Not at h
  simp [h]

theorem moving_deficit_bound (hdD : 0 < D) (ht : Accurate T A) {x : R3} (hd : 0 < d)
    (hr : ∀ i, d ≤ ‖x-g.position i‖) (c : (Fin 2 ↪ Fin 3) → ℂ) :
    let w := ∑ a, c a • movingWave g T a
    Integrable (fun y => movingDeficit g d x y * ‖w y‖^2) ∧
      (∫ y, movingDeficit g d x y * ‖w y‖^2) ≤ (2*(8*π)^2/d^2) * ‖w‖^2 := by
  intro w
  have hsq : ∀ᵐ y, ‖w y‖^2 = ∑ a, ‖c a‖^2 * ‖T.ionProduct g a y‖^2 := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun a => c a • movingWave g T a),
      ae_all_iff.mpr (fun a => Lp.coeFn_smul (c a) (movingWave g T a)),
      ae_all_iff.mpr (fun a : Fin 2 ↪ Fin 3 => (T.ionProduct_mem g a).coeFn_toLp)]
      with y hy hs hh
    unfold w
    rw [hy,Finset.sum_apply,← ordered_sq_sum g T hdD c y]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs a,Pi.smul_apply,movingWave,hh a]
  have hn : ‖w‖^2 = ∑ a, ‖c a‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hsq,integral_finsetSum _ (fun (a : Fin 2 ↪ Fin 3) _ =>
      (T.ionProduct_mem g a).norm.integrable_sq.const_mul (‖c a‖^2))]
    simp only [integral_const_mul,T.ionProduct_norm,mul_one]
  let f (a : Fin 2 ↪ Fin 3) (y : Config 2) :=
    ‖c a‖^2 * (movingDeficit g d x y * ‖T.ionProduct g a y‖^2)
  have hi (a) : Integrable (f a) :=
    (ordered_deficit_bound g T ht hd hr a).1.const_mul _
  have he : (fun y => movingDeficit g d x y * ‖w y‖^2) =ᵐ[volume] fun y => ∑ a, f a y := by
    filter_upwards [hsq] with y hy
    rw [hy,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  refine ⟨(integrable_finsetSum _ fun a _ => hi a).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun a _ => hi a),hn,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold f
  rw [integral_const_mul,mul_comm (2*(8*π)^2/d^2)]
  exact mul_le_mul_of_nonneg_left (ordered_deficit_bound g T ht hd hr a).2 (sq_nonneg _)

end MolecularGround.Fractional.Trimer.IonProductGap
