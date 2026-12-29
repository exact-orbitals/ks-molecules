module

public import MolecularGround.Fractional.TrimerTrialSuppression
public import MolecularGround.Fractional.TrimerPhysicalTailMass
public import MolecularGround.Fractional.TrimerCylinderLower

/-! Physical excess kinetic cost outside the intermediate region. -/

open MeasureTheory Filter

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

def nearRegion := ⋃ i, Metric.closedBall (g.position i) (D/4)

def bridgeRegion := (nearRegion g)ᶜ ∩ (farRegion g)ᶜ

def trialSpeed (x : R3) := ∑ k, ‖partialDeriv k (bridgeTrialUnit g) x‖ ^ 2

lemma trialSpeed_global (x : R3) : trialSpeed g x ≤ 108 := by
  calc
    _ ≤ ∑ _ : Fin 3, (6:ℝ) ^ 2 := Finset.sum_le_sum fun k _ =>
      pow_le_pow_left₀ (norm_nonneg _) (bridgeTrial_deriv_bound g k x) _
    _ = _ := by norm_num

lemma trialSpeed_near {x : R3} (hx : x ∈ nearRegion g) :
    trialSpeed g x ≤ 1728 * Real.exp (-D) := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  have hd := Metric.mem_closedBall.mp hi
  have hρ : ∀ j, j ≠ i → 3*D/4 ≤ dist x (g.position j) := by
    intro j hj
    have h := dist_triangle (g.position i) x (g.position j)
    rw [g.equilateral _ _ hj.symm,dist_comm (g.position i)] at h
    linarith
  have hf := bridgeTrial_suppression g i x hρ
  have hf' : ‖fderiv ℝ (bridgeTrialUnit g) x‖ ≤ 24*Real.exp (-D/2) :=
    hf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  calc
    _ ≤ ∑ _ : Fin 3, (24*Real.exp (-D/2)) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      unfold partialDeriv
      refine ((fderiv ℝ _ x).le_opNorm _).trans ?_
      simpa using hf'
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,
        sq (Real.exp _),← Real.exp_add,add_halves]
      ring

lemma trialSpeed_integrable {ρ : R3 → ℝ} (hρ : Integrable ρ) :
    Integrable (fun x => ρ x * trialSpeed g x) := by
  have hm : Measurable (trialSpeed g) := Finset.measurable_fun_sum _ fun k _ =>
    (measurable_fderiv_apply_const ℝ (bridgeTrialUnit g) (EuclideanSpace.single k 1)).norm.pow_const _
  simp_rw [mul_comm (ρ _)]
  exact hρ.bdd_mul (c := 108) hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ trialSpeed g x by unfold trialSpeed;positivity)]
    exact trialSpeed_global g x)

lemma trialCost_restrict {ρ : R3 → ℝ} (hρ : Integrable ρ) (hp : ∀ x, 0 ≤ ρ x)
    (hM : ∫ x, ρ x ≤ 3) (hD : 0 ≤ D)
    (hf : (∫ x in farRegion g, ρ x) ≤ 14000 * Real.exp (-2*D)) :
    bridgeTrialCost g ρ ≤ (∫ x in bridgeRegion g, ρ x * trialSpeed g x) +
      1517184 * Real.exp (-D) := by
  have hi := trialSpeed_integrable g hρ
  have hA := farRegion_measurable g
  have hB : MeasurableSet (nearRegion g) := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hfar : (∫ x in farRegion g, ρ x * trialSpeed g x) ≤
      14000 * Real.exp (-D) * 108 := by
    calc
      _ ≤ ∫ x in farRegion g, ρ x * 108 := integral_mono hi.integrableOn
        (hρ.integrableOn.mul_const _) fun x => mul_le_mul_of_nonneg_left (trialSpeed_global g x) (hp x)
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) (by norm_num))) (by norm_num)
  let B := nearRegion g ∩ (farRegion g)ᶜ
  have hnear : (∫ x in B, ρ x * trialSpeed g x) ≤ 3 * (1728 * Real.exp (-D)) := by
    calc
      _ ≤ ∫ x in B, ρ x * (1728 * Real.exp (-D)) :=
        integral_mono_ae hi.integrableOn (hρ.integrableOn.mul_const _)
          ((ae_restrict_mem (hB.inter hA.compl)).mono fun x hx =>
            mul_le_mul_of_nonneg_left (trialSpeed_near g hx.1) (hp x))
      _ ≤ _ := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral hρ (ae_of_all _ hp)).trans hM)
          (by positivity)
  change (∫ x, ρ x * trialSpeed g x) ≤ _
  rw [← integral_add_compl hA hi,← integral_add_compl hB (hi.integrableOn (s := (farRegion g)ᶜ)),
    Measure.restrict_restrict hB,Measure.restrict_restrict hB.compl]
  unfold bridgeRegion
  dsimp only [B] at hnear
  linarith

theorem PhysicalPair.eventually_trial_tails {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      (t : ℝ), 0 ≤ t → t ≤ 1 → bridgeTrialCost g (P.density t) ≤
      (∫ x in bridgeRegion g, P.density t x * trialSpeed g x) + ε * bridgeScale D := by
  filter_upwards [PhysicalPair.eventually_tail_mass,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (3034368/ε)] with D hf hD h g P t ht ht'
  refine (trialCost_restrict g (P.integrable t) (P.nonneg ht ht')
    (by rw [P.mass];linarith) hD (hf g P t ht ht')).trans (add_le_add le_rfl ?_)
  unfold bridgeScale
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h) (Real.exp_pos (-D)).le]

end MolecularGround.Fractional.Trimer
