module

public import MolecularGround.Analysis.MinimizerEquation
public import MolecularGround.Statements.Density

/-!
# Ground states below the ionization threshold

This file proves `Binding` from local compactness. Normalized states whose energy tends to the
ground-state energy have a subsequence that converges to a ground state (`exists_limit_state`). An
infinite orthonormal family of ground states has no such subsequence, so there are finitely many.
The bound of the tails with `L → ∞` gives one exponential weight for all ground states.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

public section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ}

/-- The ground-state energy is finite, and there is a level between it and the threshold. -/
private lemma exists_levels (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ E E' : ℝ, E < E' ∧ (E : EReal) = groundEnergy mol (n + 1) ∧
      (E' : EReal) ≤ groundEnergy mol n := by
  obtain ⟨C, -, hC⟩ := State.exists_gradSq_le mol (n + 1) 0
  have h1 : ((-(C / 4) : ℝ) : EReal) ≤ groundEnergy mol (n + 1) := by
    refine le_iInf fun s => ?_
    have h2 := hC s.1
    have h3 : s.1.normSq = 1 := s.2
    have h4 : 0 ≤ s.1.gradSq := by
      unfold State.gradSq
      positivity
    rw [State.excess, h3] at h2
    exact_mod_cast (by linarith : -(C / 4) ≤ s.1.energy)
  have h2 : ((groundEnergy mol (n + 1)).toReal : EReal) = groundEnergy mol (n + 1) :=
    EReal.coe_toReal h.ne_top ((EReal.bot_lt_coe _).trans_le h1).ne'
  obtain ⟨E', h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 h
  rw [← h2] at h3
  exact ⟨_, E', by exact_mod_cast h3, h2, h4.le⟩

/-- A ground state is a normalized state without excess energy. -/
private lemma isGround_iff {E : ℝ} (hE : (E : EReal) = groundEnergy mol n) (s : State mol n) :
    s.IsGround ↔ s.normSq = 1 ∧ s.excess E = 0 := by
  rw [State.IsGround, ← hE, EReal.coe_eq_coe_iff]
  refine and_congr_right fun h => ?_
  rw [State.excess, show s.normSq = 1 from h, mul_one, sub_eq_zero]

/-- Existence. -/
private lemma exists_isGround (hLC : LocalCompactness)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) : ∃ s : State mol (n + 1), s.IsGround := by
  obtain ⟨E, E', hlt, hE, hE'⟩ := exists_levels h
  have h1 : ∀ k : ℕ, ∃ s : State mol (n + 1), s.normSq = 1 ∧ s.excess E ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have h2 : groundEnergy mol (n + 1) < ((E + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hE]
      exact_mod_cast lt_add_of_pos_right E (by positivity)
    obtain ⟨⟨s, hs⟩, h3⟩ := iInf_lt_iff.1 h2
    have h4 : s.energy < E + 1 / ((k : ℝ) + 1) := by exact_mod_cast h3
    refine ⟨s, hs, ?_⟩
    rw [State.excess, show s.normSq = 1 from hs]
    linarith
  choose s hs hs' using h1
  obtain ⟨-, t, -, ht, ht', -⟩ := exists_limit_state hLC hlt hE.le hE' s hs
    (squeeze_zero (fun k => (s k).excess_nonneg hE.le) hs' tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨t, (isGround_iff hE t).2 ⟨ht, ht'⟩⟩

/-- Orthonormal states have the distance `√2`. -/
private lemma normSq_sub_of_orthonormal {s t : State mol n} (hs : s.normSq = 1) (ht : t.normSq = 1)
    (h : ∑ σ, ∫ x, inner ℂ (s.ψ σ x) (t.ψ σ x) = 0) : (s.sub t).normSq = 2 := by
  have hm := fun (s : State mol n) σ => (s.hasH1Gradient σ).memLp
  have i1 : ∀ σ, Integrable fun x => inner ℂ (s.ψ σ x) (t.ψ σ x) := fun σ => by
    refine (L2.integrable_inner (𝕜 := ℂ) ((hm s σ).toLp _) ((hm t σ).toLp _)).congr ?_
    filter_upwards [(hm s σ).coeFn_toLp, (hm t σ).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 : ∀ σ, ∫ x, ‖s.ψ σ x - t.ψ σ x‖ ^ 2 = (∫ x, ‖s.ψ σ x‖ ^ 2) -
      2 * (∫ x, inner ℂ (s.ψ σ x) (t.ψ σ x)).re + ∫ x, ‖t.ψ σ x‖ ^ 2 := by
    intro σ
    have i2 := (s.hasH1Gradient σ).integrable_sq
    have i3 := (t.hasH1Gradient σ).integrable_sq
    have i4 : Integrable fun x => 2 * (inner ℂ (s.ψ σ x) (t.ψ σ x)).re := (i1 σ).re.const_mul 2
    have h2 : (∫ x, inner ℂ (s.ψ σ x) (t.ψ σ x)).re = ∫ x, (inner ℂ (s.ψ σ x) (t.ψ σ x)).re :=
      (integral_re (i1 σ)).symm
    rw [h2, ← integral_const_mul, ← integral_sub i2 i4]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (integral_add (i2.sub i4) i3)
    exact norm_sub_sq (𝕜 := ℂ) _ _
  rw [State.normSq_sub]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    h]
  rw [show ∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2 = 1 from hs, show ∑ σ, ∫ x, ‖t.ψ σ x‖ ^ 2 = 1 from ht]
  norm_num

/-- Finitely many ground states are orthonormal. -/
private lemma exists_bound (hLC : LocalCompactness)
    (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ d : ℕ, ∀ s : Fin d → State mol (n + 1), (∀ i, (s i).IsGround) →
      ¬ ∀ i j, ∑ σ, ∫ x, inner ℂ ((s i).ψ σ x) ((s j).ψ σ x) = if i = j then 1 else 0 := by
  classical
  obtain ⟨E, E', hlt, hE, hE'⟩ := exists_levels h
  by_contra! hc
  -- a sequence of ground states with large mutual distances
  obtain ⟨s, hs, hs'⟩ := exists_seq_of_forall_finset_exists
    (fun s : State mol (n + 1) => s.IsGround) (fun s t => 1 / 2 ≤ (t.sub s).normSq) fun F _ => by
      obtain ⟨f, hf, hf'⟩ := hc (F.card + 1)
      by_contra! hc'
      choose! g hg hg' using fun i => hc' (f i) (hf i)
      obtain ⟨i, -, j, -, hij, h1⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.univ) (t := F) (f := g) (by simp) fun i _ => hg i
      have h2 := (f i).normSq_sub_le (f j) fun σ => ((g i).hasH1Gradient σ).memLp
      rw [← State.normSq_sub, ← State.normSq_sub, normSq_sub_of_orthonormal (hf i).1 (hf j).1
        (by rw [hf', ite_eq_right hij])] at h2
      have h3 := hg' j
      rw [← h1] at h3
      linarith [hg' i]
  obtain ⟨φ, t, hφ, -, -, hlim⟩ := exists_limit_state hLC hlt hE.le hE' s
    (fun k => ((isGround_iff hE _).1 (hs k)).1)
    (by simp only [((isGround_iff hE _).1 (hs _)).2, tendsto_const_nhds])
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const
    (show (0 : ℝ) < 1 / 8 by norm_num)).exists_forall_of_atTop
  have h1 := hs' _ _ (hφ (Nat.lt_succ_self N))
  have h2 := (s (φ (N + 1))).normSq_sub_le (s (φ N)) fun σ => (t.hasH1Gradient σ).memLp
  rw [← State.normSq_sub, ← State.normSq_sub] at h2
  linarith [hN N le_rfl, hN (N + 1) (Nat.le_succ N)]

/-- One exponential weight for all ground states. -/
private lemma exists_decay (h : groundEnergy mol (n + 1) < groundEnergy mol n) :
    ∃ b > 0, ∀ s : State mol (n + 1), s.IsGround →
      ∀ σ, MemLp (fun x => Real.exp (b * ‖x‖) • s.ψ σ x) 2 volume := by
  obtain ⟨E, E', hlt, hE, hE'⟩ := exists_levels h
  obtain ⟨r, hr, C, hC⟩ := exists_tail_bound mol hlt hE.le hE'
  refine ⟨r / (n + 1), by positivity, fun s hs σ => ?_⟩
  obtain ⟨h1, h2⟩ := (isGround_iff hE s).1 hs
  have h3 : ∀ j, MemLp (fun x => Real.exp (r * powerAt j (1 / 2) x) • s.ψ σ x) 2 volume := by
    intro j
    have hL : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
    refine (memLp_of_tendsto (u := fun (k : ℕ) x => tailWeight r (k + 1) j x • s.ψ σ x)
      (B := C) (fun k => ?_) (ae_of_all _ fun x => ?_) fun k => ?_).1
    · simpa only [one_mul] using
        (isBoundedSmooth_tailWeight hr.le (hL k) j 1).memLp (s.hasH1Gradient σ).memLp
    · refine Tendsto.smul_const ((Real.continuous_exp.tendsto _).comp
        (Tendsto.const_mul r ?_)) _
      have h4 := powerAt_pos j (1 / 2) x
      set t := powerAt j (1 / 2) x
      have h5 : Tendsto (fun k : ℕ => t - t ^ 2 * ((k + 1 : ℝ) + t)⁻¹) atTop
          (𝓝 (t - t ^ 2 * 0)) := by
        refine tendsto_const_nhds.sub (Tendsto.const_mul _ (tendsto_inv_atTop_zero.comp ?_))
        exact tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      rw [mul_zero, sub_zero] at h5
      refine h5.congr fun k => ?_
      have := hL k
      field_simp
      ring
    · obtain ⟨K, hK⟩ := hC (k + 1) (hL k)
      have h4 := hK s
      rw [h1, h2, mul_one, mul_zero, add_zero] at h4
      exact ((Finset.single_le_sum (f := fun σ => ∫ x, ‖tailWeight r (k + 1) j x • s.ψ σ x‖ ^ 2)
        (fun σ _ => by positivity) (Finset.mem_univ σ)).trans (Finset.single_le_sum
          (f := fun j => ∑ σ, ∫ x, ‖tailWeight r (k + 1) j x • s.ψ σ x‖ ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ j))).trans h4
  refine (memLp_finsetSum Finset.univ fun j _ => (h3 j).norm).mono
    ((by fun_prop : Continuous fun x : Config (n + 1) => Real.exp (r / (n + 1) * ‖x‖)
      ).aestronglyMeasurable.smul (s.hasH1Gradient σ).memLp.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  obtain ⟨j, hj⟩ : ∃ j, ‖x‖ ≤ (n + 1) * ‖pos x j‖ := by
    by_cases hx : x = 0
    · exact ⟨0, by simp only [hx, norm_zero]; positivity⟩
    · obtain ⟨j, -, hj⟩ := exists_norm_le_mul_norm_pos hx
      exact ⟨j, by exact_mod_cast hj⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ‖Real.exp (r * powerAt j (1 / 2) x) • s.ψ σ x‖) (fun j _ => norm_nonneg _)
    (Finset.mem_univ j))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hj.trans ?_) hr.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_pos_le_half x j) (by positivity)

/-- **Ground states below the ionization threshold.** -/
theorem binding (hLC : LocalCompactness) : Binding := by
  intro mol n h
  obtain ⟨b, hb, hdec⟩ := exists_decay h
  obtain ⟨E, -, -, hE, -⟩ := exists_levels h
  refine ⟨exists_isGround hLC h, exists_bound hLC h, fun s hs => ?_, b, hb, hdec⟩
  obtain ⟨h1, h2⟩ := (isGround_iff hE s).1 hs
  have h3 : s.energy = E := by
    rw [State.excess, h1, mul_one, sub_eq_zero] at h2
    exact h2
  refine ⟨?_, s.antisymmetric, fun σ =>
    ⟨⟨_, s.hasH1Gradient σ⟩, fun η hη => ?_, b, hb, hdec s hs σ⟩⟩
  · by_contra! hc
    have h4 : s.normSq = 0 := Finset.sum_eq_zero fun σ _ => by
      rw [integral_congr_ae ((hc σ).mono fun x hx => by simp only [hx]; rfl)]
      simp
    exact one_ne_zero (h1.symm.trans h4)
  · rw [h3]
    exact s.equation hE.le h2 σ hη

end MolecularGround
