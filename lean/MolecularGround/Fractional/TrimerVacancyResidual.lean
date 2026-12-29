module

public import MolecularGround.Fractional.TrimerAtomicMonopole
public import MolecularGround.Fractional.TrimerVacancyFiber
public import MolecularGround.Analysis.Multipoles

/-! Uncut spectator interactions on the spin-resolved vacancy fibers. -/

open MeasureTheory Filter Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open AtomicProfile Hydrogen

namespace AtomicTrial

variable {D R K d : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)
  (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
  (hu : ∀ y, 0 ≤ T.u y ∧ T.u y ≤ exp (-‖y‖))
  (x : R3) (hd : 0 < d) (hr : ∀ i, d ≤ dist x (g.position i))

def slotDefect (a : Fin 3 × Bool) (j : Fin 2) (y : Config 2) :=
  (1/dist x (pos y j) - 1/dist x (g.position (occupiedSites a j))) • T.orderedSpin g v a y

include hv hu hd hr in
lemma slotDefect_integral (a : Fin 3 × Bool) (j : Fin 2) :
    Integrable (fun y => ‖T.slotDefect g v x a j y‖^2) ∧
    (∫ y, ‖T.slotDefect g v x a j y‖^2) ≤ errorMass / d^4 := by
  let z := fun i => g.position (occupiedSites a i)
  let f := fun (i : Fin 2) (w : R3) =>
    if i = j then repulsionError T x (z i) w else (T.translate (z i) w)^2
  have he : (fun y => ‖T.slotDefect g v x a j y‖^2) =
      fun y : Config 2 => ∏ i, f i (pos y i) := by
    funext y
    fin_cases j <;> simp [slotDefect,orderedSpin,norm_smul,hv,ionProduct,cellProbe,site,
      Fin.prod_univ_two,Real.norm_eq_abs,f,z,repulsionError,mul_pow] <;> ring
  have hi (i : Fin 2) := repulsionError_bound T hu x (z i) (hd.trans_le (hr _))
  have hf (i : Fin 2) : Integrable (f i) := by
    by_cases h : i = j
    · simpa only [f,ite_eq_left h] using (hi i).1
    simpa only [f,ite_eq_right h] using (T.translated_test (z i)).memLp.integrable_sq
  rw [he,integral_pos_prod]
  refine ⟨integrable_pos_prod hf,?_⟩
  have hm : 0 ≤ errorMass := by
    unfold errorMass
    have h : 0 ≤ ∫ w, kernel w := integral_nonneg fun w => by unfold kernel; positivity
    positivity
  have hh := (hi j).2.trans (div_le_div_of_nonneg_left hm (by positivity)
    (pow_le_pow_left₀ hd.le (hr (occupiedSites a j)) 4))
  fin_cases j <;> simpa [Fin.prod_univ_two,f,T.translated_norm] using hh

include hv hu hd hr in
lemma slotDefect_vector (a : Fin 3 × Bool) (j : Fin 2) :
    ∃ e : TaggedSpace 2, (∀ᵐ y, e y = T.slotDefect g v x a j y) ∧
      ‖e‖ ≤ √errorMass/d^2 := by
  obtain ⟨hi,he⟩ := T.slotDefect_integral g v hv hu x hd hr a j
  have hm₀ : Measurable (fun y : Config 2 => 1/dist x (pos y j) - 1/dist x (g.position (occupiedSites a j))) := by
    have hh : Measurable (fun y : Config 2 => pos y j) := (continuous_pos j).measurable
    fun_prop
  have hm : AEStronglyMeasurable (T.slotDefect g v x a j) volume :=
    AEStronglyMeasurable.smul hm₀.aestronglyMeasurable
      (T.orderedSpin_mem g v hv a).aestronglyMeasurable
  have hl := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  refine ⟨hl.toLp _,hl.coeFn_toLp,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lp.norm_toLp,toReal_eLpNorm_sq hl,div_pow,← pow_mul,show 2*2 = (4:ℕ) by rfl]
  have hm₀ : 0 ≤ errorMass := by
    unfold errorMass
    have h : 0 ≤ ∫ w, kernel w := integral_nonneg fun w => by unfold kernel; positivity
    positivity
  rw [sq_sqrt hm₀]
  exact he

def vacancyPotential (i : Fin 3) (y : Config 2) :=
  g.molecule.tagEnergy (oneAt x) y + 1/dist x (g.position i)

lemma vacancyPotential_eq (a : Fin 3 × Bool) (y : Config 2) :
    vacancyPotential g x a.1 y =
      ∑ j, (1/dist x (pos y j) - 1/dist x (g.position (occupiedSites a j))) := by
  have hf (f : Fin 3 → ℝ) : ∑ i, f i = f a.1 + ∑ j, f (occupiedSites a j) := by
    rw [Fin.sum_univ_succAbove _ a.1]
    cases a with
    | mk i b =>
      cases b <;> simp [occupiedSites,Fin.sum_univ_two, add_comm]
  simp only [vacancyPotential,Molecule.tagEnergy,Finset.univ_unique,Fin.default_eq_zero,
    Finset.sum_singleton,lt_self_iff_false,ite_false,add_zero,EquilateralTrimer.molecule,
    one_mul,Finset.sum_sub_distrib,dist_eq_norm]
  change (∑ j, 1/‖x-pos y j‖) - (∑ i, 1/‖x-g.position i‖) + _ = _
  rw [hf (fun i => 1/‖x-g.position i‖)]
  ring

include hv hu hd hr in
lemma ordered_residual (a : Fin 3 × Bool) :
    ∃ e : TaggedSpace 2, (∀ᵐ y, e y = vacancyPotential g x a.1 y • T.orderedSpin g v a y) ∧
      ‖e‖ ≤ 2*√errorMass/d^2 := by
  obtain ⟨e₀,h₀,hb₀⟩ := T.slotDefect_vector g v hv hu x hd hr a 0
  obtain ⟨e₁,h₁,hb₁⟩ := T.slotDefect_vector g v hv hu x hd hr a 1
  refine ⟨e₀+e₁,?_,(norm_add_le _ _).trans ((add_le_add hb₀ hb₁).trans_eq (by ring))⟩
  filter_upwards [h₀,h₁,Lp.coeFn_add e₀ e₁] with y hy hz he
  rw [he,Pi.add_apply,hy,hz,vacancyPotential_eq,Fin.sum_univ_two,add_smul]
  rfl

include hv hu hd hr in
theorem vacancy_residual (i : Fin 3) :
    ∃ e : TaggedSpace 2, (∀ᵐ y, e y = vacancyPotential g x i y • T.vacancyFiber g v hv i y) ∧
      ‖e‖ ≤ 4*√errorMass/d^2 := by
  obtain ⟨e₀,h₀,hb₀⟩ := T.ordered_residual g v hv hu x hd hr (i,false)
  obtain ⟨e₁,h₁,hb₁⟩ := T.ordered_residual g v hv hu x hd hr (i,true)
  refine ⟨(1/√2 : ℝ) • (e₀-e₁),?_,?_⟩
  · filter_upwards [h₀,h₁,Lp.coeFn_sub e₀ e₁,Lp.coeFn_smul (1/√2 : ℝ) (e₀-e₁),
      T.vacancyFiber_coe g v hv i] with y hy hz hs he hf
    rw [he,Pi.smul_apply,hs,Pi.sub_apply,hy,hz,hf,← smul_sub,smul_comm]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((norm_sub_le _ _).trans
    ((add_le_add hb₀ hb₁).trans_eq (by ring)))
  rw [one_div]
  exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by norm_num))

include hv hu hd hr in
theorem weighted_vacancy_residual (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ e : TaggedSpace 2, (∀ᵐ y, e y =
      ∑ i, (w i / √π) • (vacancyPotential g x i y • T.vacancyFiber g v hv i y)) ∧
      ‖e‖ ≤ (4*√errorMass/d^2) * ∑ i, w i := by
  choose e he hb using T.vacancy_residual g v hv hu x hd hr
  refine ⟨∑ i, (w i/√π) • e i,?_,?_⟩
  · filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (w i/√π) • e i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (w i/√π) (e i)),ae_all_iff.mpr he] with y hy hs hh
    rw [hy,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs i, Pi.smul_apply,hh i]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hw i) (sqrt_nonneg _)),mul_comm]
  exact mul_le_mul (hb i) (div_le_self (hw i) (one_le_sqrt.mpr (by linarith [pi_gt_three])))
    (div_nonneg (hw i) (sqrt_nonneg _)) (by positivity)

end AtomicTrial

end MolecularGround.Fractional.Trimer
