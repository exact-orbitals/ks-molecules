module

public import MolecularGround.Fractional.TrimerSectorExposure
public import MolecularGround.Fractional.NoninteractingSectorLower
public import MolecularGround.Analysis.CompactVariations
public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.Analysis.Interaction
public import MolecularGround.Analysis.Threshold

/-!
# Quantitative comparison above the neutral trimer

Averaging the energy after removing one electron counts each one-body
term n times in a sector with n+1 electrons, and each nonnegative
repulsion only n−1 times. Consequently a lower bound per electron
in the four-electron sector controls every higher sector as well.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {mol : Molecule} {n : ℕ}

lemma sum_after_removal (f : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    (∑ k : Fin n, f (oneLeaves j (.inr k))) = (∑ k, f k) - f j := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (by simpa [Fintype.sum_sum_type, oneLeaves_inl] using (oneLeaves j).sum_comp f)

lemma sum_kinetic_after_removal (f : Fin (n+1) × Fin 3 → ℝ) :
    (∑ j : Fin (n+1), ∑ p : Fin n × Fin 3, f (oneLeaves j (.inr p.1),p.2)) =
      n * ∑ p, f p := by
  simp_rw [Fintype.sum_prod_type, sum_after_removal (fun k => ∑ a, f (k,a))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma coulomb_after_removal (mol : Molecule) (x : Config (n+1)) (j : Fin (n+1)) :
    mol.coulombEnergy x - mol.coulombEnergy ((oneLeaves j).staying x) =
      -mol.potential (pos x j) + ∑ k, 1 / dist (pos x j) (pos x k) := by
  rw [coulombEnergy_sub_staying]
  simp only [Fintype.sum_unique, ite_true, Division.pos_leaving, oneLeaves_inl, zero_add]
  simp_rw [fun k => dist_comm (pos x (oneLeaves j (.inr k))) (pos x j)]
  rw [sum_after_removal (fun k => 1 / dist (pos x j) (pos x k)), dist_self, div_zero]
  ring

lemma sum_coulomb_after_removal (mol : Molecule) (x : Config (n+1)) :
    (∑ j : Fin (n+1), mol.coulombEnergy ((oneLeaves j).staying x)) ≤ n * mol.coulombEnergy x := by
  have h (j : Fin (n+1)) : mol.coulombEnergy ((oneLeaves j).staying x) =
      mol.coulombEnergy x - (-mol.potential (pos x j) + ∑ k, 1 / dist (pos x j) (pos x k)) := by
    rw [← coulomb_after_removal, sub_sub_cancel]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hle : (∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0) ≤
      ∑ j, ∑ k, 1 / dist (pos x j) (pos x k) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    split <;> [exact le_rfl; positivity]
  push_cast
  unfold Molecule.coulombEnergy
  linarith

lemma sum_stayingDensity_le (s : State mol (n+1)) (b : ℝ) (σ : Spins (n+1)) (x : Config (n+1)) :
    (∑ j : Fin (n+1), s.stayingDensity (oneLeaves j) (n * b) σ x) ≤
      n * (1 / 2 * ∑ p, ⟪s.grad σ p x, s.grad σ p x⟫_ℝ +
        (mol.coulombEnergy x - ((n+1 : ℕ) : ℝ) * b) * ⟪s.ψ σ x, s.ψ σ x⟫_ℝ) := by
  simp only [State.stayingDensity, real_inner_self_eq_norm_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_kinetic_after_removal (fun p => ‖s.grad σ p x‖ ^ 2), ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (sum_coulomb_after_removal mol x) (sq_nonneg ‖s.ψ σ x‖)]

lemma excess_nonneg_of_previous (s : State mol (n+1)) (hn : 0 < n) {b : ℝ}
    (hb : ((n * b : ℝ) : EReal) ≤ groundEnergy mol n) :
    0 ≤ s.excess (((n+1 : ℕ) : ℝ) * b) := by
  have h (j : Fin (n+1)) :
      0 ≤ ∑ σ, ∫ x, s.stayingDensity (oneLeaves j) (n * b) σ x := by
    simpa using s.staying_nonneg (oneLeaves j) hb (b := fun _ => 1) continuous_const
      (fun _ => zero_le_one) (C := 1) (fun _ => le_rfl)
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  rw [s.excess_eq_pairing, State.pairing, Finset.mul_sum]
  refine le_trans (Finset.sum_nonneg (s := Finset.univ) fun j _ => h j) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hi (j : Fin (n+1)) := s.integrable_stayingDensity (oneLeaves j) (n * b) σ
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun j _ => hi j))
    ((s.integrable_pairing s _ σ).const_mul _) (sum_stayingDensity_le s b σ)

/-- A lower bound on the energy per electron propagates to every higher count. -/
theorem groundEnergy_per_particle_lower {m : ℕ} (hm : 0 < m) {b : ℝ}
    (hb : ((m * b : ℝ) : EReal) ≤ groundEnergy mol m) (hn : m ≤ n) :
    ((n * b : ℝ) : EReal) ≤ groundEnergy mol n := by
  induction n, hn using Nat.le_induction with
  | base => exact hb
  | succ n hn ih =>
    refine le_iInf fun s => EReal.coe_le_coe_iff.mpr ?_
    have he := excess_nonneg_of_previous s.1 (hm.trans_le hn) ih
    rw [State.excess, show s.1.normSq = 1 from s.2, mul_one] at he
    exact sub_nonneg.mp he

/-- Lift a one-body comparison on compact tests and an a.e. configuration
potential comparison to the actual Coulomb infimum. -/
theorem groundEnergy_lower_of_oneBody {v : R3 → ℝ} {s B : ℝ}
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s)
    (hc : ∀ᵐ x : Config (n+1), (∑ j, (v (pos x j) + s)) + B ≤ mol.coulombEnergy x) :
    (B : EReal) ≤ groundEnergy mol (n+1) := by
  refine le_iInf fun u => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨ψ,hψ,ha,hn,ht⟩ := State.exists_normalized_smoothCompact_energyApproximants u.1 u.2
  have hl : Tendsto (fun k => ∑ σ, energyForm mol (ψ k σ) (fun p => partialDeriv p (ψ k σ)))
      atTop (𝓝 u.1.energy) := by simpa only [zero_mul, add_zero] using ht 0
  refine ge_of_tendsto hl (Eventually.of_forall fun k => ?_)
  have hq := noninteractingSectorCore_nonneg hv hs (ψ := ψ k) ⟨hψ k,ha k⟩
  have hB : B ≤ noninteractingSectorCore v s (ψ k) + B * ∑ σ, ∫ x, ‖ψ k σ x‖ ^ 2 := by
    rw [show (∑ σ, ∫ x, ‖ψ k σ x‖ ^ 2) = 1 from hn k, mul_one]
    exact le_add_of_nonneg_left hq
  refine hB.trans ?_
  rw [noninteractingSectorCore, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hf := (hψ k σ).hasH1Gradient
  have hp : Integrable (fun x => (∑ j, (v (pos x j) + s)) * ‖ψ k σ x‖ ^ 2) := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ =>
      integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) (hψ k σ) j
  rw [hf.energyForm_eq, add_assoc, integral_finsetSum _ (fun p _ => hf.integrable_gradient_sq p)]
  refine add_le_add le_rfl ?_
  rw [← integral_const_mul, ← integral_add hp (hf.integrable_sq.const_mul B)]
  refine integral_mono_ae (hp.add (hf.integrable_sq.const_mul B)) (hf.integrable_coulomb mol) ?_
  filter_upwards [hc] with x hx
  exact (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hx (sq_nonneg _))


variable {D R η : ℝ} {g : EquilateralTrimer D}

def exterior (g : EquilateralTrimer D) (R : ℝ) :=
  {y : R3 | ∀ a, R ≤ dist y (g.position a)}

lemma exterior_measurable (g : EquilateralTrimer D) (R : ℝ) :
    MeasurableSet (exterior g R) := by
  simp only [exterior, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)

def penalizedPotential (g : EquilateralTrimer D) (R η : ℝ) (y : R3) :=
  -g.molecule.potential y - (exterior g R).indicator (fun _ => η) y

lemma potential_locallyIntegrable (mol : Molecule) : LocallyIntegrable mol.potential volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have h := ((mol.memLp_indicator_potential hK).locallyIntegrable one_le_two).integrableOn_isCompact hK
  exact (integrableOn_congr_fun (fun _ hy => Set.indicator_of_mem hy _) hK.measurableSet).mp h

lemma penalized_locallyIntegrable (g : EquilateralTrimer D) (R η : ℝ) :
    LocallyIntegrable (penalizedPotential g R η) volume :=
  (potential_locallyIntegrable g.molecule).neg.sub
    ((locallyIntegrable_const η).indicator (exterior_measurable g R))

lemma four_site_cost (g : EquilateralTrimer D) (_hR : 0 < R) (hη : 0 ≤ η)
    (hsmall : η ≤ 1 / (2 * R)) :
    ∀ᵐ x : Config 4, η ≤
      (∑ j, (exterior g R).indicator (fun _ => η) (pos x j)) +
      ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 := by
  have hdist : ∀ᵐ x : Config 4, ∀ j k, j ≠ k → pos x j ≠ pos x k := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases h : j = k
    · exact ae_of_all _ fun _ h' => (h' h).elim
    filter_upwards [(isRelative_sub h).ae_ne 0] with x hx _
    rw [sub_zero] at hx
    exact sub_ne_zero.mp hx
  filter_upwards [hdist] with x hx
  have hp (j : Fin 4) : 0 ≤ (exterior g R).indicator (fun _ => η) (pos x j) :=
    Set.indicator_nonneg (fun _ _ => hη) _
  have hrep (j k : Fin 4) :
      0 ≤ if j < k then 1 / dist (pos x j) (pos x k) else 0 := by split <;> positivity
  have hr (j : Fin 4) := Finset.sum_nonneg (s := Finset.univ) fun k _ => hrep j k
  by_cases he : ∃ j, pos x j ∈ exterior g R
  · obtain ⟨j,hj⟩ := he
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun k _ => hr k)
    exact (Set.indicator_of_mem hj (fun _ => η)).symm.trans_le
      (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j))
  push Not at he
  have hnear : ∀ j, ∃ a, dist (pos x j) (g.position a) < R := by
    intro j
    simpa [exterior] using he j
  choose a ha using hnear
  obtain ⟨j,k,hjk,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by decide)
  have hle (i l : Fin 4) (hil : i < l) (heq : a i = a l) :
      η ≤ ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hrep i j) (Finset.mem_univ l))
    rw [ite_eq_left hil]
    refine hsmall.trans (one_div_le_one_div_of_le (dist_pos.mpr (hx i l hil.ne)) ?_)
    have h1 := ha i
    rw [heq] at h1
    linarith [ha l, dist_triangle_right (pos x i) (pos x l) (g.position (a l))]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => hp j)
  rcases hjk.lt_or_gt with h | h
  · exact hle j k h heq
  · exact hle k j h heq.symm

/-- A fixed spatial radius suffices. With η at most 1/(2R), at least one
copy of η is supplied by exterior mass or by a repeated-site pair. -/
theorem high_sectors_of_penalized_shift (hR : 0 < R) (hη : 0 ≤ η)
    (hsmall : η ≤ 1 / (2 * R)) {s c : ℝ}
    (hs : ValidFormShift ℂ (penalizedPotential g R η) s)
    (hc : 4 * (s - 1/2 + c) ≤ η) (n : ℕ) (hn : 4 ≤ n) :
    ((-(n : ℝ)/2 + c * n : ℝ) : EReal) ≤ groundEnergy g.molecule n := by
  have h4 : (((4 : ℕ) * (-1/2+c) : ℝ) : EReal) ≤ groundEnergy g.molecule 4 := by
    refine groundEnergy_lower_of_oneBody (n := 3) (penalized_locallyIntegrable g R η) hs ?_
    filter_upwards [four_site_cost g hR hη hsmall] with x hx
    simp only [Molecule.coulombEnergy, penalizedPotential, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  rw [show -(n : ℝ)/2 + c * n = n * (-1/2+c) by ring]
  exact groundEnergy_per_particle_lower (by decide) h4 hn

/-- In particular η = 1/(2R) and a loss ≤ 1/(16R) give a uniform
gain per electron of 1/(16R) for all counts from four onwards. -/
theorem high_sectors (hR : 0 < R)
    (hs : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    (n : ℕ) (hn : 4 ≤ n) :
    ((-(n : ℝ)/2 + 1/(16*R) * n : ℝ) : EReal) ≤ groundEnergy g.molecule n := by
  refine high_sectors_of_penalized_shift hR (by positivity) le_rfl hs ?_ n hn
  field_simp
  norm_num

theorem energyBounds_of_penalized_shift (hR : 0 < R)
    (hs : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {δ : ℝ} {neutral : State g.molecule 3} {ion : State g.molecule 2}
    (hd : 0 ≤ δ) (herr : 4 * δ < D⁻¹) (hgap : 2 * δ ≤ 1/(16*R))
    (h1 : ((-1/2 - 2 * D⁻¹ - δ : ℝ) : EReal) ≤ groundEnergy g.molecule 1)
    (h2 : |ion.energy + 1 + 3 * D⁻¹| ≤ δ)
    (h3 : |neutral.energy + 3/2 + 3 * D⁻¹| ≤ δ) :
    TrimerEnergyBounds g neutral ion δ (1/(16*R)) :=
  ⟨hd,herr,hgap,h1,h2,h3,high_sectors hR hs⟩

end MolecularGround.Fractional.Trimer
