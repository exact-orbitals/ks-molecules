module

public import MolecularGround.Fractional.TrimerHeatEvolution
public import MolecularGround.Fractional.TrimerSpectralCount

/-! Exact eigenstate evolution and exponential decay outside the low block. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.HeatResolvent

open HeatCalculus LowSpectrum

variable {mol : Molecule} (H : HeatResolvent mol) (E : ℝ) (v : HeatSpace) {t : ℝ}
private lemma real_map (A : HeatSpace →L[ℂ] HeatSpace) (a : ℝ) (v : HeatSpace) :
    A (a • v) = a • A v := (A.restrictScalars ℝ).map_smul a v


lemma evolution_deriv (ht : 0 < t) :
    ∃ F, H.B F = H.evolution E t v ∧ HasDerivAt (fun r => H.evolution E r v)
      ((H.c+E) • H.evolution E t v - F) t := by
  obtain ⟨W,hW,hd⟩ := heat_deriv H.B H.positive ht
  let F : HeatSpace := Real.exp ((H.c + E)*t) • W v
  refine ⟨F,?_,?_⟩
  · unfold F evolution
    rw [real_map,← hW,mul_apply_eq_comp]
  · let ev := (ContinuousLinearMap.apply ℂ HeatSpace v : (HeatSpace →L[ℂ] HeatSpace) →L[ℂ]
        HeatSpace).restrictScalars ℝ
    have h1 : HasDerivAt (fun r => heat H.B r v) (-(W v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hd
    have h2 := (((hasDerivAt_id' t).const_mul (H.c + E)).exp).smul h1
    refine h2.congr_deriv ?_
    unfold F evolution
    module

lemma evolution_commutes (t : ℝ) : H.B (H.evolution E t v) = H.evolution E t (H.B v) := by
  unfold evolution
  rw [real_map, ← mul_apply_eq_comp,heat_comm H.B H.positive,mul_apply_eq_comp]

lemma evolution_shift (L t : ℝ) :
    H.evolution E t v = Real.exp (-(t*(L-E))) • H.evolution L t v := by
  unfold evolution
  rw [smul_smul,← Real.exp_add,show -(t*(L-E))+(H.c+L)*t = (H.c+E)*t by ring]

lemma evolution_eigen (r : ℝ) (hr : r ≠ 0) (he : H.B v = (r : ℂ) • v) (ht : 0 ≤ t) :
    H.evolution E t v = Real.exp (-(t*((r⁻¹-H.c)-E))) • v := by
  let L := r⁻¹ - H.c
  let U := fun s => H.evolution L s v
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt U 0 s := by
    obtain ⟨F,hF,hd⟩ := H.evolution_deriv L v hs
    refine hd.congr_deriv ?_
    apply sub_eq_zero.mpr
    apply H.injective
    rw [real_map,H.evolution_commutes,hF,he,
      show (r : ℂ) • v = r • v from (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm]
    unfold evolution
    rw [real_map,smul_comm (Real.exp _) r,smul_smul,
      show H.c+L = r⁻¹ by unfold L; ring,inv_mul_cancel₀ hr,one_smul]
  obtain ⟨a,ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (isPreconnected_Ioi (a := 0))
    (f := U) (fun y hy => (hd _ hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd _ hy).deriv)
  have h : Set.EqOn U (fun _ => a) (Set.Ici 0) := by
    exact Set.EqOn.of_subset_closure (show Set.EqOn U (fun _ => a) (Set.Ioi 0) from ha)
      (H.evolution_continuous L v) continuousOn_const Set.Ioi_subset_Ici_self (by rw [closure_Ioi])
  have hu : H.evolution L t v = H.evolution L 0 v := (h ht).trans (h le_rfl).symm
  rw [H.evolution_shift E v L t,hu,H.evolution_zero]

lemma positive_commute {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (B U : X →L[ℂ] X) (a : ℝ) (h : Commute B U) :
    Commute (positivePart B a) U := by
  have h' : Commute (polynomial B a) U := by
    unfold polynomial Commute SemiconjBy
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,(h.mul_left h).eq,h.eq]
  exact h'.cfcₙ_real _

lemma evolution_kernel (a : ℝ) (hv : positivePart H.B a v = 0) (t : ℝ) :
    positivePart H.B a (H.evolution E t v) = 0 := by
  unfold evolution
  rw [real_map,← mul_apply_eq_comp,
    (positive_commute H.B _ a (heat_comm H.B H.positive t)).eq,mul_apply_eq_comp,hv,map_zero,smul_zero]

lemma evolution_decay (L : ℝ) (hv : positivePart H.B (H.c+L) v = 0) (ht : 0 ≤ t) :
    ‖H.evolution E t v‖ ≤ Real.exp (-(t*(L-E))) * ‖v‖ := by
  let U := fun s => H.evolution L s v
  have hd (s : ℝ) (hs : 0 < s) : ∃ d, HasDerivAt (fun r => ‖U r‖^2) d s ∧ d ≤ 0 := by
    obtain ⟨F,hF,hd⟩ := H.evolution_deriv L v hs
    have hf : positivePart H.B (H.c+L) F = 0 := by
      apply H.injective
      rw [← mul_apply_eq_comp,← (positive_commute H.B H.B (H.c+L) (Commute.refl _)).eq,
        mul_apply_eq_comp,hF,H.evolution_kernel _ _ _ hv,map_zero]
    have hp := polynomial_nonpos H.B _ H.positive hf
    rw [polynomial_value _ _ H.positive,hF] at hp
    refine ⟨_,hd.norm_sq,?_⟩
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm]
    rw [L2.inner_def]
    rw [re_pair (F := F) (U := H.evolution L s v) .rfl .rfl] at hp
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp
  have ha : AntitoneOn (fun s => ‖U s‖^2) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) ((H.evolution_continuous L v).norm.pow 2)
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hd s hs).choose_spec.1.deriv.trans_le (hd s hs).choose_spec.2
  have he := ha (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  dsimp only [U] at he
  rw [H.evolution_zero] at he
  rw [H.evolution_shift E v L t,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he)
    (Real.exp_pos _).le

end MolecularGround.Fractional.Trimer.HeatResolvent
