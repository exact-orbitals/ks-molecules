module

public import MolecularGround.Fractional.TrimerPlateauH1
public import MolecularGround.Fractional.TrimerGroundWitness

/-! Uniform neutral site concentration from exterior and repulsion costs. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R : ℝ} {g : EquilateralTrimer D}

private def countIn (A : Set R3) (x : Config 3) : ℝ :=
  ∑ j, A.indicator (fun _ => (1:ℝ)) (pos x j)

private def cost (g : EquilateralTrimer D) (R : ℝ) (x : Config 3) : ℝ :=
  (∑ j, (exterior g R).indicator (fun _ => (1/2:ℝ)) (pos x j)) +
  ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0

private lemma count_bound (A : Set R3) (x : Config 3) : |countIn A x| ≤ 3 := by
  have hn : 0 ≤ countIn A x := Finset.sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [abs_of_nonneg hn]
  calc
    _ ≤ ∑ _ : Fin 3, (1:ℝ) := Finset.sum_le_sum fun j _ => by
      rw [Set.indicator]; split <;> norm_num
    _ = _ := by norm_num

private lemma count_meas {A : Set R3} (h : MeasurableSet A) : Measurable (countIn A) :=
  Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.indicator h).comp (continuous_pos j).measurable

private lemma test_cost (g : EquilateralTrimer D)
    (hs : ValidFormShift ℂ (penalizedPotential g R (1/2)) (1/2+7/R))
    {W : Config 3 → ℝ} (hW : Measurable W) {C : ℝ} (hb : ∀ x, |W x| ≤ C)
    (hle : W ≤ᵐ[volume] cost g R)
    {f : Config 3 → ℂ} (hf : IsTest f) :
    (∫ x, W x * ‖f x‖ ^ 2) ≤ energyForm g.molecule f (fun q => partialDeriv q f) +
      (3/2+21/R) * ∫ x, ‖f x‖ ^ 2 := by
  let s := 1/2+7/R
  let v := penalizedPotential g R (1/2)
  have hv := penalized_locallyIntegrable g R (1/2)
  have hj (j : Fin 3) : Integrable (sectorSlotDensity v s f j) ∧
      0 ≤ ∫ x, sectorSlotDensity v s f j x := by
    have hp : Integrable (fun x => (v (pos x j) + s) * ‖f x‖ ^ 2) :=
      integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) hf j
    have hk : Integrable (fun x => 1/2 * ∑ a, ‖partialDeriv (j,a) f x‖ ^ 2) :=
      (integrable_finsetSum _ fun a _ =>
        (hf.partialDeriv (j,a)).memLp.integrable_norm_pow two_ne_zero).const_mul _
    refine ⟨hk.add hp, ?_⟩
    rw [integral_sectorSlotDensity_eq_shiftedForms hf j hp]
    exact integral_nonneg fun z => hs _ (isTest_sectorSlotSlice hf j z)
  have hi : Integrable (fun x => ∑ j, sectorSlotDensity v s f j x) :=
    integrable_finsetSum _ fun j _ => (hj j).1
  have hn : 0 ≤ ∫ x, ∑ j, sectorSlotDensity v s f j x := by
    rw [integral_finsetSum _ fun j _ => (hj j).1]
    exact Finset.sum_nonneg fun j _ => (hj j).2
  have h := hf.hasH1Gradient
  have he : Integrable (fun x => 1/2 * ∑ q, ‖partialDeriv q f x‖ ^ 2 +
      g.molecule.coulombEnergy x * ‖f x‖ ^ 2) :=
    h.integrable_kinetic.add (h.integrable_coulomb _)
  have hm := h.integrable_sq.const_mul (3*s)
  rw [show 3/2 + 21/R = 3*s by unfold s; ring, energyForm, ← integral_const_mul,
    ← integral_add he hm]
  refine le_trans ?_ (sub_le_self _ hn)
  refine le_trans ?_ (integral_sub (show Integrable (fun x : Config 3 => (1/2 * ∑ q, ‖partialDeriv q f x‖ ^ 2 +
    g.molecule.coulombEnergy x * ‖f x‖ ^ 2) + 3*s * ‖f x‖ ^ 2) from he.add hm) hi).le
  refine integral_mono_ae (h.integrable_sq.bdd_mul (c := C) hW.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hb x)) ((he.add hm).sub hi) ?_
  filter_upwards [hle] with x hx
  refine (mul_le_mul_of_nonneg_right hx (sq_nonneg ‖f x‖)).trans_eq ?_
  dsimp only [v,cost,sectorSlotDensity,penalizedPotential,Molecule.coulombEnergy]
  rw [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma state_cost (u : State g.molecule 3) (hn : u.IsNormalized)
    (hs : ValidFormShift ℂ (penalizedPotential g R (1/2)) (1/2+7/R))
    {A : Set R3} (hA : MeasurableSet A) (a b : ℝ)
    (hle : (fun x => a * (countIn A x - b)) ≤ᵐ[volume] cost g R) :
    a * (u.electronsIn A - b) ≤ u.energy + (3/2+21/R) := by
  let W (x : Config 3) := a * (countIn A x - b)
  have hm : Measurable W := measurable_const.mul ((count_meas hA).sub measurable_const)
  have hb (x) : |W x| ≤ |a| * (3+|b|) := by
    rw [show W x = _ from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (count_bound A x) _))
      (abs_nonneg _)
  have hu (σ : Spins 3) : (∫ x, W x * ‖u.ψ σ x‖ ^ 2) ≤
      energyForm g.molecule (u.ψ σ) (u.grad σ) + (3/2+21/R) * ∫ x, ‖u.ψ σ x‖ ^ 2 := by
    obtain ⟨v,hv,hL,hG⟩ := exists_smoothCompact_H1_l2Limit (u.hasH1Gradient σ)
    have hq := tendsto_coulombEnergyForm (mol := g.molecule)
      (fun k => (hv k).hasH1Gradient) (u.hasH1Gradient σ) hL hG
    have hp := (hL.smul hm.aestronglyMeasurable (fun x _ => hb x)).integral_inner hL
    simp only [real_inner_smul_left,real_inner_self_eq_norm_sq] at hp
    exact le_of_tendsto_of_tendsto hp (hq.add (hL.tendsto_integral_sq.const_mul _))
      (Eventually.of_forall fun k => test_cost g hs hm hb hle (hv k))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hu σ
  rw [Finset.sum_add_distrib,← Finset.mul_sum,show (∑ σ, ∫ x, ‖u.ψ σ x‖ ^ 2) = 1 from hn,
    mul_one] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← mul_one b,← show (∑ σ, ∫ x, ‖u.ψ σ x‖ ^ 2) = 1 from hn,State.electronsIn,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi : Integrable (fun x => countIn A x * ‖u.ψ σ x‖ ^ 2) := by
    simp_rw [countIn,Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => u.integrable_electronsIn hA σ j
  change a * ((∫ x, countIn A x * ‖u.ψ σ x‖ ^ 2) - b * ∫ x, ‖u.ψ σ x‖ ^ 2) = _
  rw [← integral_const_mul,← integral_sub hi ((u.integrable_sq σ).const_mul b),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp [W];ring)

private lemma exterior_cost (g : EquilateralTrimer D) (R : ℝ) :
    (fun x => 1/2 * (countIn (⋃ i, Metric.closedBall (g.position i) R)ᶜ x - 0))
      ≤ᵐ[volume] cost g R := by
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [sub_zero,countIn,Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity)
  by_cases h : pos x j ∈ (⋃ i, Metric.closedBall (g.position i) R)ᶜ
  · have hx : pos x j ∈ exterior g R := by
      simp only [Set.mem_compl_iff,Set.mem_iUnion,Metric.mem_closedBall,not_exists,not_le] at h
      exact fun i => (h i).le
    rw [Set.indicator_of_mem h,Set.indicator_of_mem hx,mul_one]
  rw [Set.indicator_of_notMem h,mul_zero]
  exact Set.indicator_nonneg (fun _ _ => by norm_num) _

private lemma site_cost (g : EquilateralTrimer D) (S : ℝ) (hR : 0 < R) (i : Fin 3) :
    (fun x => 1/(4*R) * (countIn (Metric.closedBall (g.position i) R) x - 1))
      ≤ᵐ[volume] cost g S := by
  have hdist : ∀ᵐ x : Config 3, ∀ j k, j ≠ k → pos x j ≠ pos x k := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases h : j = k
    · exact ae_of_all _ fun _ h' => (h' h).elim
    filter_upwards [(isRelative_sub h).ae_ne 0] with x hx _
    rw [sub_zero] at hx
    exact sub_ne_zero.mp hx
  filter_upwards [hdist] with x hx
  let A := Metric.closedBall (g.position i) R
  have hp (j k : Fin 3) : 0 ≤ if j < k then 1 / dist (pos x j) (pos x k) else 0 :=
    by split <;> positivity
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ =>
    Set.indicator_nonneg (fun _ _ => by norm_num) _) ?_
  by_cases h : countIn A x ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _)
  have he : ∃ j k : Fin 3, j < k ∧ pos x j ∈ A ∧ pos x k ∈ A := by
    by_contra! ht
    apply h
    by_cases hh : ∃ j, pos x j ∈ A
    · obtain ⟨j,hj⟩ := hh
      rw [countIn,Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem hj]
      · intro k _ hk
        exact Set.indicator_of_notMem (show pos x k ∉ A from fun h' =>
          (lt_or_gt_of_ne hk).elim (fun e => ht k j e h' hj) (fun e => ht j k e hj h')) _
      simp
    push Not at hh
    simp [countIn,Set.indicator_of_notMem,hh]
  obtain ⟨j,k,hjk,hj,hk⟩ := he
  have hle : dist (pos x j) (pos x k) ≤ 2*R := by
    have h₁ := Metric.mem_closedBall.mp hj
    have h₂ := Metric.mem_closedBall.mp hk
    linarith [dist_triangle_right (pos x j) (pos x k) (g.position i)]
  calc
    _ ≤ 1/(4*R) * (3-1) := mul_le_mul_of_nonneg_left
      (sub_le_sub (le_of_abs_le (count_bound A x)) le_rfl) (by positivity)
    _ = 1/(2*R) := by ring
    _ ≤ 1/dist (pos x j) (pos x k) :=
      one_div_le_one_div_of_le (dist_pos.mpr (hx j k hjk.ne)) hle
    _ = (if j < k then 1/dist (pos x j) (pos x k) else 0) := (ite_eq_left hjk).symm
    _ ≤ _ := (Finset.single_le_sum (fun l _ => hp j l) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => hp l m) (Finset.mem_univ j))


/-- At every sufficiently large fixed radius, the neutral has arbitrarily
little exterior mass and at most one electron per site up to the same
tolerance. The second localization radius is chosen only after the first. -/
theorem eventually_neutral_sites {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D)
      (u : State g.molecule 3), u.IsGround →
      u.electronsIn (⋃ i, Metric.closedBall (g.position i) R)ᶜ ≤ ε ∧
      ∀ i, u.electronsIn (Metric.closedBall (g.position i) R) ≤ 1+ε := by
  obtain ⟨_,_,D₀,_,hb⟩ := energyBounds_for_ground
  filter_upwards [eventually_half_shift,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (42/ε)] with R hR hR₀ hr
  obtain ⟨S,hS,hS₀,hs⟩ := (eventually_half_shift.and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop (84*R/ε)))).exists
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop (2*R),eventually_ge_atTop (2*S)]
    with D hD₀ hD hD' g u hu
  obtain ⟨v,hv,_⟩ := g.exists_real_ionSinglet
  have h := hb D hD₀ g u v hu hv.1
  have he : u.energy ≤ -3/2 := by linarith [h.error_small,h.error_nonneg,(abs_le.mp h.three).2]
  constructor
  · have hx := state_cost u hu.1 (hR D hD g)
      (MeasurableSet.iUnion (fun _ => measurableSet_closedBall)).compl _ _ (exterior_cost g R)
    have hle : 21/R ≤ ε/2 := (div_le_iff₀ hR₀).mpr (by linarith [(div_le_iff₀ hε).mp hr])
    linarith
  intro i
  have hx := state_cost u hu.1 (hS D hD' g) measurableSet_closedBall _ _ (site_cost g S hR₀ i)
  have hle : 21/S ≤ 1/(4*R)*ε := by
    field_simp
    linarith [(div_le_iff₀ hε).mp hs]
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left (by linarith : 1/(4*R) *
    (u.electronsIn (Metric.closedBall (g.position i) R) - 1) ≤ 1/(4*R)*ε) (by positivity))

end MolecularGround.Fractional.Trimer
