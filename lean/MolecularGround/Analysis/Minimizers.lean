module

public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.Tails

/-!
# Nearly optimal states converge

Let the ground-state energy of `n + 1` electrons lie below that of `n` electrons. Then normalized
states whose energy tends to the ground-state energy have a subsequence that converges in `L²` to a
normalized state with this energy (`exists_limit_state`). Local compactness gives convergence on
balls, the bound of the tails gives convergence in `L²`, and the quadratic form of the energy gives
convergence of the gradients.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ}

namespace State

variable (s t : State mol n) {E : ℝ}

/-- The square of the norm of the gradient. -/
def gradSq : ℝ := ∑ σ, ∑ q, ∫ x, ‖s.grad σ q x‖ ^ 2

/-- The difference of two states. -/
def sub : State mol n := s.comb t 1 (-1)

lemma normSq_sub : (s.sub t).normSq = ∑ σ, ∫ x, ‖s.ψ σ x - t.ψ σ x‖ ^ 2 := by
  simp only [normSq, sub, comb, of, one_smul, neg_one_smul, sub_eq_add_neg]

/-- The distance of two states and the distances from other functions `u`. -/
lemma normSq_sub_le {u : Spins n → Config n → ℂ} (hu : ∀ σ, MemLp (u σ) 2 volume) :
    (s.sub t).normSq ≤ 2 * (∑ σ, ∫ x, ‖s.ψ σ x - u σ x‖ ^ 2) +
      2 * ∑ σ, ∫ x, ‖t.ψ σ x - u σ x‖ ^ 2 := by
  rw [normSq_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using integral_sq_norm_sub_le
    ((s.hasH1Gradient σ).memLp.sub (hu σ)) ((t.hasH1Gradient σ).memLp.sub (hu σ))

lemma gradSq_sub : (s.sub t).gradSq = ∑ σ, ∑ q, ∫ x, ‖s.grad σ q x - t.grad σ q x‖ ^ 2 := by
  simp only [gradSq, sub, comb, of, one_smul, neg_one_smul, sub_eq_add_neg]

lemma excess_sub_le (hE : (E : EReal) ≤ groundEnergy mol n) :
    (s.sub t).excess E ≤ 2 * s.excess E + 2 * t.excess E := by
  have h1 := (s.comb t 1 1).excess_nonneg hE
  rw [excess_comb] at h1
  rw [sub, excess_comb]
  linarith

lemma excess_le_sub (hE : (E : EReal) ≤ groundEnergy mol n) :
    s.excess E ≤ 2 * (s.sub t).excess E + 2 * t.excess E := by
  have h1 := (s.comb t 1 (-2)).excess_nonneg hE
  rw [excess_comb] at h1
  rw [sub, excess_comb]
  linarith

variable (mol n)

lemma exists_gradSq_le (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : State mol n, s.gradSq ≤ 4 * s.excess E + C * s.normSq := by
  obtain ⟨C, hC, h⟩ := exists_gradient_le_energyForm mol n
  refine ⟨4 * (C + |E|), by positivity, fun s => ?_⟩
  have h1 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h _ _ (s.hasH1Gradient σ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← energy_eq] at h1
  change 1 / 4 * s.gradSq ≤ s.energy + C * s.normSq at h1
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le E) s.normSq_nonneg
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self E) s.normSq_nonneg
  rw [excess]
  linarith

lemma exists_excess_le (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : State mol n, s.excess E ≤ C * (s.gradSq + s.normSq) := by
  obtain ⟨C, hC, h⟩ := exists_energyForm_le mol n
  refine ⟨C + 1 + |E|, by positivity, fun s => ?_⟩
  have h1 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h _ _ (s.hasH1Gradient σ)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← energy_eq] at h1
  change s.energy ≤ C * s.gradSq + s.normSq at h1
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le E) s.normSq_nonneg
  have h3 := mul_nonneg hC s.normSq_nonneg
  have h4 : 0 ≤ s.gradSq := by
    unfold gradSq
    positivity
  have h5 := mul_nonneg (abs_nonneg E) h4
  rw [excess]
  linarith

end State

/-- Far away the weight of one electron is large. -/
lemma sum_tailWeight_ge {r L : ℝ} (hr : 0 ≤ r) (hL : 0 < L) {x : Config (n + 1)}
    (hx : (n + 1) * L ≤ ‖x‖) : Real.exp (r * L) ≤ ∑ j, tailWeight r L j x ^ 2 := by
  obtain ⟨j, -, hj'⟩ := exists_norm_le_mul_norm_pos (x := x)
    (norm_pos_iff.1 (hx.trans_lt' (by positivity)))
  have hj : L ≤ ‖pos x j‖ := by
    push_cast at hj'
    exact le_of_mul_le_mul_left (hx.trans hj') (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => tailWeight r L j x ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : L ≤ powerAt j (1 / 2) x := hj.trans (norm_pos_le_half x j)
  rw [tailWeight, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h2 : L / 2 ≤ L * powerAt j (1 / 2) x / (L + powerAt j (1 / 2) x) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hr
  push_cast
  linarith

/-- **Nearly optimal states converge.** -/
theorem exists_limit_state (hLC : LocalCompactness) {E E' : ℝ} (h : E < E')
    (hE : (E : EReal) ≤ groundEnergy mol (n + 1)) (hE' : (E' : EReal) ≤ groundEnergy mol n)
    (s : ℕ → State mol (n + 1)) (h1 : ∀ k, (s k).normSq = 1)
    (h0 : Tendsto (fun k => (s k).excess E) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (t : State mol (n + 1)), StrictMono φ ∧ t.normSq = 1 ∧ t.excess E = 0 ∧
      Tendsto (fun k => ((s (φ k)).sub t).normSq) atTop (𝓝 0) := by
  obtain ⟨C, hC, hgrad⟩ := State.exists_gradSq_le mol (n + 1) E
  obtain ⟨M, hM⟩ := h0.bddAbove_range
  have hM' : ∀ k, (s k).excess E ≤ M := fun k => hM ⟨k, rfl⟩
  have hM0 : 0 ≤ M := ((s 0).excess_nonneg hE).trans (hM' 0)
  -- a subsequence converges on balls
  obtain ⟨φ, u, hφ, hu⟩ := hLC.config_finset (f := fun σ k => (s k).ψ σ)
    (g := fun σ k => (s k).grad σ) (fun σ k => (s k).hasH1Gradient σ) (B := 1 + 4 * M + C)
    (fun σ k => by
      have h2 : ∫ x, ‖(s k).ψ σ x‖ ^ 2 ≤ (s k).normSq :=
        Finset.single_le_sum (f := fun σ => ∫ x, ‖(s k).ψ σ x‖ ^ 2) (fun σ _ => by positivity)
          (Finset.mem_univ σ)
      refine ⟨by linarith [h1 k], fun p => ?_⟩
      have h3 : ∫ x, ‖(s k).grad σ p x‖ ^ 2 ≤ (s k).gradSq :=
        (Finset.single_le_sum (f := fun p => ∫ x, ‖(s k).grad σ p x‖ ^ 2)
          (fun p _ => by positivity) (Finset.mem_univ p)).trans
          (Finset.single_le_sum (f := fun σ => ∑ p, ∫ x, ‖(s k).grad σ p x‖ ^ 2)
            (fun σ _ => by positivity) (Finset.mem_univ σ))
      have h4 := hgrad (s k)
      rw [h1 k] at h4
      linarith [hM' k]) Finset.univ
  -- the tails are small
  obtain ⟨r, hr, C', htail⟩ := exists_tail_bound mol h hE hE'
  have hsmall : ∀ σ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ᶠ k in atTop,
      ∫ x in (Metric.ball 0 (N : ℝ))ᶜ, ‖(s k).ψ σ x‖ ^ 2 ≤ ε := by
    intro σ ε hε
    have h2 : Tendsto (fun L : ℝ => C' * Real.exp (-(r * L))) atTop (𝓝 (C' * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul C'
    rw [mul_zero] at h2
    obtain ⟨L, hL, hL0⟩ := ((h2.eventually_le_const (show 0 < ε / 2 by positivity)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨K, hK⟩ := htail L hL0
    have h3 : Tendsto (fun k => Real.exp (-(r * L)) * (K * (s k).excess E)) atTop (𝓝 0) := by
      simpa using (h0.const_mul K).const_mul (Real.exp (-(r * L)))
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((n + 1) * L)
    refine ⟨N₀, fun N hN => ?_⟩
    filter_upwards [h3.eventually_le_const (show 0 < ε / 2 by positivity)] with k hk
    have h4 := hK (s k)
    rw [h1 k, mul_one, Finset.sum_comm] at h4
    have i1 := fun j => (((isBoundedSmooth_tailWeight hr.le hL0 j 1).memLp
      ((s k).hasH1Gradient σ).memLp).integrable_norm_pow two_ne_zero)
    simp only [one_mul] at i1
    have h5 := (Finset.single_le_sum
      (f := fun σ => ∑ j, ∫ x, ‖tailWeight r L j x • (s k).ψ σ x‖ ^ 2)
      (fun σ _ => by positivity) (Finset.mem_univ σ)).trans h4
    rw [← integral_finsetSum _ fun j _ => i1 j] at h5
    have i2 := (integrable_finsetSum Finset.univ fun j _ => i1 j).const_mul
      (Real.exp (-(r * L)))
    calc _ ≤ ∫ x in (Metric.ball 0 (N : ℝ))ᶜ,
          Real.exp (-(r * L)) * ∑ j, ‖tailWeight r L j x • (s k).ψ σ x‖ ^ 2 := by
          refine setIntegral_mono_on ((s k).hasH1Gradient σ).integrable_sq.integrableOn
            i2.integrableOn measurableSet_ball.compl fun x hx => ?_
          have hx' : (N : ℝ) ≤ ‖x‖ := by simpa using hx
          have h6 := sum_tailWeight_ge (x := x) hr.le hL0
            ((hN₀.trans (by exact_mod_cast hN)).trans hx')
          simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
          rw [← mul_assoc]
          refine le_mul_of_one_le_left (sq_nonneg _) ?_
          rw [Real.exp_neg, ← div_eq_inv_mul, one_le_div (Real.exp_pos _)]
          exact h6
      _ ≤ ∫ x, Real.exp (-(r * L)) * ∑ j, ‖tailWeight r L j x • (s k).ψ σ x‖ ^ 2 :=
          setIntegral_le_integral i2 (ae_of_all _ fun x => by positivity)
      _ ≤ Real.exp (-(r * L)) * (C' + K * (s k).excess E) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      _ ≤ ε := by linarith
  have hlim : ∀ σ, L2Limit Set.univ (fun k => (s (φ k)).ψ σ) (u σ) := fun σ =>
    l2Limit_of_tight (fun k => ((s (φ k)).hasH1Gradient σ).memLp) (hu σ (Finset.mem_univ σ)).1
      (hu σ (Finset.mem_univ σ)).2 fun ε hε => by
        obtain ⟨N₀, hN₀⟩ := hsmall σ ε hε
        exact ⟨N₀, fun N hN => hφ.tendsto_atTop.eventually (hN₀ N hN)⟩
  -- the gradients converge
  have hd := tendsto_finsetSum Finset.univ fun σ _ => (hlim σ).tendsto_integral_sq_sub
  rw [Finset.sum_const_zero] at hd
  have hG : ∀ σ p, ∃ G, L2Limit Set.univ (fun k => (s (φ k)).grad σ p) G := by
    intro σ p
    refine exists_l2Limit (fun k => ((s (φ k)).hasH1Gradient σ).memLp_gradient p)
      (b := fun k => 8 * (s (φ k)).excess E + C * (2 * ∑ σ, ∫ x, ‖(s (φ k)).ψ σ x - u σ x‖ ^ 2))
      ?_ fun j k => ?_
    · simpa using ((h0.comp hφ.tendsto_atTop).const_mul 8).add ((hd.const_mul 2).const_mul C)
    · have h2 := hgrad ((s (φ j)).sub (s (φ k)))
      have h3 := (s (φ j)).excess_sub_le (s (φ k)) hE
      have h4 := (s (φ j)).normSq_sub_le (s (φ k)) fun σ => (hlim σ).memLp_limit
      have h5 : ∫ x, ‖(s (φ j)).grad σ p x - (s (φ k)).grad σ p x‖ ^ 2 ≤
          ((s (φ j)).sub (s (φ k))).gradSq := by
        rw [State.gradSq_sub]
        exact (Finset.single_le_sum
          (f := fun p => ∫ x, ‖(s (φ j)).grad σ p x - (s (φ k)).grad σ p x‖ ^ 2)
          (fun p _ => by positivity) (Finset.mem_univ p)).trans (Finset.single_le_sum
            (f := fun σ => ∑ p, ∫ x, ‖(s (φ j)).grad σ p x - (s (φ k)).grad σ p x‖ ^ 2)
            (fun σ _ => by positivity) (Finset.mem_univ σ))
      have h6 := mul_le_mul_of_nonneg_left h4 hC
      linarith
  choose G hG using hG
  let t : State mol (n + 1) := State.of u G (fun σ => HasH1Gradient.of_limit
    (fun k => (s (φ k)).hasH1Gradient σ) (hlim σ) (hG σ))
      (.of_limit (fun k => (s (φ k)).antisymmetric) hlim)
  have ht : t.normSq = 1 := by
    have h2 := tendsto_finsetSum Finset.univ fun σ _ => (hlim σ).tendsto_integral_sq
    simp only [show ∀ k, ∑ σ, ∫ y, ‖(s (φ k)).ψ σ y‖ ^ 2 = 1 from fun k => h1 (φ k)] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  have hd' : Tendsto (fun k => (t.sub (s (φ k))).normSq) atTop (𝓝 0) := by
    refine hd.congr fun k => ?_
    rw [State.normSq_sub]
    exact Finset.sum_congr rfl fun σ _ => integral_congr_ae
      (ae_of_all _ fun x => congrArg (· ^ 2) (norm_sub_rev _ _))
  have hdg : Tendsto (fun k => (t.sub (s (φ k))).gradSq) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum Finset.univ fun σ _ => tendsto_finsetSum Finset.univ
      fun p _ => (hG σ p).tendsto_integral_sq_sub
    simp only [Finset.sum_const_zero] at h2
    refine h2.congr fun k => ?_
    rw [State.gradSq_sub]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ =>
      integral_congr_ae (ae_of_all _ fun x => congrArg (· ^ 2) (norm_sub_rev _ _))
  obtain ⟨C₁, hC₁, hform⟩ := State.exists_excess_le mol (n + 1) E
  refine ⟨φ, t, hφ, ht, le_antisymm ?_ (t.excess_nonneg hE), hd.congr fun k => ?_⟩
  · have h2 := (((hdg.add hd').const_mul C₁).const_mul 2).add
      ((h0.comp hφ.tendsto_atTop).const_mul 2)
    simp only [add_zero, mul_zero] at h2
    refine ge_of_tendsto' h2 fun k => (t.excess_le_sub (s (φ k)) hE).trans ?_
    have h3 := hform (t.sub (s (φ k)))
    simp only [Function.comp_apply]
    linarith
  · rw [State.normSq_sub]
    rfl

end MolecularGround
