module

public import MolecularGround.Fractional.TrimerInnerTrial

/-! Control of the actual rate shift on the inner logarithmic shell. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen AtomicTrial ReciprocalCrossing

lemma log_boundary_weight {D r κ : ℝ} (hD : 0 < D) (hl : 1 ≤ log D)
    (hr : log D ≤ r) (hr' : r ≤ 13*D) (hk : 1/2 ≤ κ) (hk' : |κ-1| *D ≤ 1/39) :
    |radialSiteWeight κ (κ⁻¹-1) r - exp (-r)| ≤ 1/(D*log D) := by
  have hl₀ : 0 < log D := by linarith
  have hr₀ : 0 < r := by linarith
  have hrD : r * exp (-r) ≤ log D / D := by
    have hh : r ≤ log D * exp (r - log D) := by
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (r-log D)) hl₀.le]
    have he := mul_le_mul_of_nonneg_right hh (exp_pos (-r)).le
    rwa [mul_assoc,← exp_add,show r-log D + -r = -log D by ring,exp_neg (log D),exp_log hD,← div_eq_mul_inv] at he
  have hs : log D ^ 2 ≤ 4*D := by
    have hh := log_le_sub_one_of_pos (sqrt_pos.mpr hD)
    rw [log_sqrt hD.le] at hh
    nlinarith [sq_sqrt hD.le,sqrt_nonneg D]
  let q := -κ*r + log r * (κ⁻¹-1)
  have hq : |q+r| ≤ 3*|κ-1| *r := shifted_exponent_bound hk (hl.trans hr)
  have ht : |q+r| ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hr' (abs_nonneg (κ-1))]
  have hh := mul_le_mul_of_nonneg_right (abs_exp_sub_one_le ht) (exp_pos (-r)).le
  rw [← abs_of_pos (exp_pos (-r)),← abs_mul,sub_mul,← exp_add,add_neg_cancel_right,
    one_mul,abs_of_pos (exp_pos _)] at hh
  rw [radialSiteWeight,rpow_def_of_pos hr₀,← exp_add]
  refine hh.trans ?_
  calc
    _ ≤ 6*|κ-1| *(r * exp (-r)) := by
      linarith [mul_le_mul_of_nonneg_right hq (exp_pos (-r)).le]
    _ ≤ 6*|κ-1| *(log D / D) := mul_le_mul_of_nonneg_left hrD (by positivity)
    _ ≤ 1/(D*log D) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (κ-1))]

lemma eventually_log_correction_floor :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      (x : R3), (∀ i, log D ≤ dist x (g.position i)) →
      (∃ i, dist x (g.position i) ≤ log D + 1) →
      1/(D*log D) ≤ (2*exp 1) * taggedCorrection g P.neutralRate x := by
  filter_upwards [eventually_shifted_weights (ε := 1/2) (by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with D hw hl hd g P x hr hx
  obtain ⟨j,hj⟩ := hx
  have hp : 0 < D := by linarith
  have hl₀ : 0 < log D := by linarith
  have h (i : Fin 3) : 1/log D ≤
      nearestCorrection (2/log D) (1/D^2) (dist x (g.position i)) := by
    have hh := one_div_le_one_div_of_le hl₀ (hr i)
    have hi := (hl₀.trans_le (hr i))
    unfold nearestCorrection
    rw [show 2/log D = 2*(1/log D) by ring]
    linarith [show 0 ≤ 1/D^2 * dist x (g.position i) by positivity]
  have hs (i : Fin 3) : 0 < shiftedSite g P.neutralRate x i :=
    radialSiteWeight_pos (hl₀.trans_le (hr i))
  have h' : 1/log D * shiftedSite g P.neutralRate x j ≤ taggedCorrection g P.neutralRate x := by
    refine (mul_le_mul_of_nonneg_right (h j) (hs j).le).trans ?_
    exact Finset.single_le_sum (f := fun i =>
      nearestCorrection (2/log D) (1/D^2) (dist x (g.position i)) * shiftedSite g P.neutralRate x i)
      (fun i _ => mul_nonneg ((one_div_pos.mpr hl₀).le.trans (h i)) (hs i).le)
      (Finset.mem_univ j)
  have he : 1/(D * exp 1) ≤ exp (-dist x (g.position j)) := by
    have he := exp_le_exp.mpr (neg_le_neg hj)
    rwa [exp_neg, exp_add, exp_log hp,← one_div] at he
  have he' : |shiftedSite g P.neutralRate x j - exp (-dist x (g.position j))| ≤
      (1/2) * exp (-dist x (g.position j)) :=
    (hw g P _ (hl.trans (hr j)) (by linarith [log_le_sub_one_of_pos hp])).1
  have hw' : 1/(D * exp 1) ≤ 2 * shiftedSite g P.neutralRate x j :=
    by linarith [(abs_le.mp he').1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (by positivity))
  field_simp at hw' ⊢
  linarith

variable {D R K : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)
  (P : PhysicalPair g) (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

include hv in
lemma local_trial_shift (hD : 2*R ≤ D) (hd : 0 < D) (hl : 1 ≤ log D)
    (hk : 1/2 ≤ P.neutralRate) (hk' : |P.neutralRate-1| * D ≤ 1/39)
    {B : ℝ} (hu : ∀ y, |T.u y - exp (-‖y‖)/√π| ≤ B/D^2)
    {x : R3} (hr : ∀ i, log D ≤ dist x (g.position i))
    (hr' : ∀ i, dist x (g.position i) ≤ 13*D) :
    ‖T.localizedFiber g v hv x - ∑ i,
      (shiftedSite g P.neutralRate x i / √π) • T.vacancyFiber g v hv i‖ ≤
        3 * (B/D^2 + 1/(D*log D)) := by
  rw [localizedFiber,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he : ∑ _ : Fin 3, (B/D^2 + 1/(D*log D)) = 3 * (B/D^2 + 1/(D*log D)) := by simp [mul_add]
  refine (Finset.sum_le_sum ?_).trans_eq he
  intro i _
  rw [← sub_smul,norm_smul,(T.vacancyFiber_orthonormal g v hv hD).norm_eq_one,
    mul_one,Real.norm_eq_abs]
  rw [← Real.dist_eq]
  refine (dist_triangle _ (exp (-dist x (g.position i))/√π) _).trans (add_le_add ?_ ?_)
  all_goals rw [Real.dist_eq]
  · rw [dist_eq_norm]
    exact hu _
  · rw [← sub_div,abs_div,abs_of_pos (sqrt_pos.mpr pi_pos),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr (by linarith [pi_gt_three]))).trans
      (log_boundary_weight hd hl (hr i) (hr' i) hk hk')

theorem LocalizedTrialApproximation.log_boundary (h : LocalizedTrialApproximation) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∃ (R K : ℝ) (T : AtomicTrial R K) (v : Fin 3 × Bool → SpinAmplitude)
        (hv : ∀ a, ‖v a‖ = 1), 2*R ≤ D ∧ ∀ᵐ x,
          (∀ i, log D ≤ dist x (g.position i)) → (∃ i, dist x (g.position i) ≤ log D + 1) →
          ‖taggedFiber P.neutral x - ∑ i,
            (shiftedSite g P.neutralRate x i / √π) • T.vacancyFiber g v hv i‖ ≤
              C * taggedCorrection g P.neutralRate x := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨(4*B+3)*(2*exp 1),by positivity,?_⟩
  filter_upwards [h,eventually_log_correction_floor,eventually_rates (ε := 1/39) (by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with D ht hc hk hl hd g hg P
  obtain ⟨R,K,T,v,hD,hv,hu,he⟩ := ht g hg P
  obtain ⟨hk₀,_,hk',_⟩ := hk g P
  refine ⟨R,K,T,v,hv,hD,?_⟩
  filter_upwards [he,tagged_trial_error T g v hv P] with x hx hh hr hx'
  have hp : 0 < D := by linarith
  have hl₀ : 0 < log D := by linarith
  have hr' (i : Fin 3) : dist x (g.position i) ≤ 13*D := by
    obtain ⟨j,hj⟩ := hx'
    refine (dist_triangle x (g.position j) _).trans ?_
    rw [dist_eq_norm (g.position j)]
    linarith [norm_sub_le (g.position j) (g.position i),hg j,hg i,log_le_sub_one_of_pos hp]
  have h₁ : ‖taggedFiber P.neutral x - T.localizedFiber g v hv x‖ ≤ B/D^2 :=
    le_of_sq_le_sq (hh.trans_le (hx hx')) (by positivity)
  have h₂ := local_trial_shift T g P v hv hD hp hl hk₀ hk' hu hr hr'
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [mul_assoc (4*B+3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc g P x hr hx') (by positivity))
  have hb : B/D^2 ≤ B*(1/(D*log D)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hB]
  linarith

end MolecularGround.Fractional.Trimer
