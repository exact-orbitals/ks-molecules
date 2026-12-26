module

public import MolecularGround.Analysis.OnePoint
public import MolecularGround.Analysis.Minimizers
public import MolecularGround.Analysis.StateLength
public import MolecularGround.ZeroOfDensity

/-!
# A mixture of ground states as one solution

The ground states of a mixture, with the roots of their weights and with all their spins, are the
components of one function `u` with values in a Hilbert space. It is in `H²`, it solves the same
equation, and the density of the mixture is the integral of `|u|²` over the other electrons
(`IsGroundDensity.exists_solution`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- Square-summable sequences in `S`. -/
abbrev Sequences (S : Type*) [NormedAddCommGroup S] := lp (fun _ : ℕ => S) 2

section Sequences

variable {α S : Type*} [MeasureSpace α] [NormedAddCommGroup S] [InnerProductSpace ℝ S]

omit [InnerProductSpace ℝ S] in
lemma Sequences.hasSum_norm_sq (a : Sequences S) : HasSum (fun k => ‖a k‖ ^ 2) (‖a‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) a

lemma Sequences.integral_apply [CompleteSpace S] {U : α → Sequences S} (hU : Integrable U) (k : ℕ) :
    (∫ x, U x) k = ∫ x, U x k :=
  ((lp.evalCLM ℝ (fun _ : ℕ => S) 2 k).integral_comp_comm hU).symm

/-- Functions in `L²` with a finite sum of the squares of the norms are the components of one
function. -/
lemma exists_sequence [CompleteSpace S] {f : ℕ → α → S} (hf : ∀ k, MemLp (f k) 2 volume)
    {a : ℕ → ℝ} (ha : Summable a) (h : ∀ k, ∫ x, ‖f k x‖ ^ 2 ≤ a k) :
    ∃ U : α → Sequences S, MemLp U 2 volume ∧ ∀ᵐ x, ∀ k, U x k = f k x := by
  classical
  have ha0 : ∀ k, 0 ≤ a k := fun k => (integral_nonneg fun x => sq_nonneg _).trans (h k)
  let V : ℕ → α → Sequences S := fun K x => ∑ k ∈ Finset.range K, lp.single 2 k (f k x)
  have hV : ∀ K, MemLp (V K) 2 volume := fun K => memLp_finsetSum _ fun k _ =>
    (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => S) 2 k).comp_memLp' (hf k)
  have hVk : ∀ K x k, V K x k = if k < K then f k x else 0 := fun K x k => by
    simp only [V, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single,
      Finset.mem_range]
  let b : ℕ → ℝ := fun K => ∑' k, a (k + K)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_sum_nat_add a
  have hb0 : ∀ K, 0 ≤ b K := fun K => tsum_nonneg fun k => ha0 _
  have h1 : ∀ j k, j ≤ k → ∫ x, ‖V j x - V k x‖ ^ 2 ≤ b j := fun j k hjk => by
    have e1 : ∀ x, ‖V j x - V k x‖ ^ 2 = ∑ i ∈ Finset.Ico j k, ‖f i x‖ ^ 2 := fun x => by
      have h2 := lp.norm_sum_single (p := 2) (by norm_num) (fun i => f i x) (Finset.Ico j k)
      rw [norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hjk]
      simpa using h2
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => (hf i).integrable_norm_pow two_ne_zero,
      Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_le_sum fun i _ => h (j + i)).trans ?_
    simp only [add_comm j]
    exact ((summable_nat_add_iff j).2 ha).sum_le_tsum _ fun i _ => ha0 _
  obtain ⟨U, hU⟩ := exists_l2Limit hV hb fun j k => by
    rcases le_total j k with hjk | hjk
    · exact (h1 j k hjk).trans (le_add_of_nonneg_right (hb0 k))
    · simp only [norm_sub_rev (V j _)]
      exact (h1 k j hjk).trans (le_add_of_nonneg_left (hb0 j))
  refine ⟨U, hU.memLp_limit, ae_all_iff.2 fun k => ?_⟩
  have hUk : MemLp (fun x => U x k) 2 volume :=
    (lp.evalCLM ℝ (fun _ : ℕ => S) 2 k).comp_memLp' hU.memLp_limit
  have h2 : ∫ x, ‖U x k - f k x‖ ^ 2 = 0 := by
    refine le_antisymm (ge_of_tendsto hU.tendsto_integral_sq_sub ?_)
      (integral_nonneg fun x => sq_nonneg _)
    filter_upwards [eventually_gt_atTop k] with K hK
    refine integral_mono ((hUk.sub (hf k)).integrable_norm_pow two_ne_zero)
      (((hV K).sub hU.memLp_limit).integrable_norm_pow two_ne_zero) fun x => ?_
    have h3 := lp.norm_apply_le_norm (p := 2) (by norm_num) (V K x - U x) k
    rw [lp.coeFn_sub, Pi.sub_apply, hVk, ite_eq_left hK, norm_sub_rev] at h3
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((hUk.sub (hf k)).integrable_norm_pow two_ne_zero)).1 h2] with x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))

end Sequences

section Components

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [CompleteSpace S]

/-- Functions in `H¹` as the components of one function. -/
lemma exists_sequence_hasH1Gradient {f : ℕ → EuclideanSpace ℝ ι → S}
    {g : ℕ → ι → EuclideanSpace ℝ ι → S} (hf : ∀ k, HasH1Gradient (f k) (g k)) {a : ℕ → ℝ}
    (ha : Summable a) (h : ∀ k, ∫ x, ‖f k x‖ ^ 2 ≤ a k)
    (h' : ∀ k i, ∫ x, ‖g k i x‖ ^ 2 ≤ a k) :
    ∃ (U : EuclideanSpace ℝ ι → Sequences S) (G : ι → EuclideanSpace ℝ ι → Sequences S),
      HasH1Gradient U G ∧ ∀ᵐ x, ∀ k, U x k = f k x := by
  obtain ⟨U, hU, hU'⟩ := exists_sequence (fun k => (hf k).memLp) ha h
  choose G hG hG' using fun i => exists_sequence (fun k => (hf k).memLp_gradient i) ha
    fun k => h' k i
  refine ⟨U, G, ⟨hU, hG, fun η hη i => ?_⟩, hU'⟩
  ext k
  have i1 := L2Limit.integrable_smul (hη.partialDeriv i).memLp hU
  have i2 := L2Limit.integrable_smul hη.memLp (hG i)
  rw [lp.coeFn_neg, Pi.neg_apply, Sequences.integral_apply i1, Sequences.integral_apply i2]
  refine (integral_congr_ae ?_).trans (((hf k).weak η hη i).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hU'] with x hx
    rw [lp.coeFn_smul, Pi.smul_apply, hx]
  · filter_upwards [hG' i] with x hx
    rw [lp.coeFn_smul, Pi.smul_apply, hx]

end Components

variable {mol : Molecule} {n : ℕ}

/-- **The equation in `H²`.** -/
lemma HasH1Gradient.hasH2Laplacian_of_equation {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : Config n → F} {g : Fin n × Fin 3 → Config n → F}
    (h : HasH1Gradient u g) {E : ℝ} (hE : ∀ η : Config n → ℝ, IsTest η →
      ∫ x, (mol.hamiltonian η x - E * η x) • u x = 0) :
    HasH2Laplacian u g fun x => (2 * (mol.coulombEnergy x - E)) • u x := by
  have hl : MemLp (fun x => (2 * (mol.coulombEnergy x - E)) • u x) 2 volume := by
    refine (((h.memLp_coulombEnergy_smul (mol := mol)).const_smul (2 : ℝ)).sub
      (h.memLp.const_smul (2 * E))).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply]
    module
  refine ⟨h, hl, fun η hη => sub_eq_zero.1 ?_⟩
  rw [← integral_sub (L2Limit.integrable_smul hη.laplacian.memLp h.memLp)
    (L2Limit.integrable_smul hη.memLp hl)]
  have h1 := congrArg (fun a => (-2 : ℝ) • a) (hE η hη)
  simp only [smul_zero] at h1
  rw [← h1, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Molecule.hamiltonian]
  module

lemma State.IsGround.excess_eq_zero {s : State mol n} (hs : s.IsGround) :
    s.excess s.energy = 0 := by
  have h1 : s.normSq = 1 := hs.1
  rw [State.excess, h1, mul_one, sub_self]

/-- **A ground density comes from one solution.** -/
theorem IsGroundDensity.exists_solution {ρ : R3 → ℝ} (h : IsGroundDensity mol (n + 1) ρ) :
    ∃ (E : ℝ) (u : Config (n + 1) → Sequences (EuclideanSpace ℂ (Spins (n + 1))))
      (g : Fin (n + 1) × Fin 3 → Config (n + 1) → Sequences (EuclideanSpace ℂ (Spins (n + 1)))),
      HasH2Laplacian u g (fun x => (2 * (mol.coulombEnergy x - E)) • u x) ∧
        (ρ =ᵐ[volume] onePoint fun _ x => ‖u x‖ ^ 2) ∧ ∫ y, ρ y = (n + 1 : ℕ) := by
  obtain ⟨w, s, hw, hw1, hs, hρ, hA⟩ := h
  set E := (s 0).energy
  have hE : ∀ k, (s k).energy = E := fun k =>
    EReal.coe_injective ((hs k).2.trans (hs 0).2.symm)
  have hE' : (E : EReal) ≤ groundEnergy mol (n + 1) := (hs 0).2.le
  have h0 : ∀ k, (s k).excess E = 0 := fun k => hE k ▸ (hs k).excess_eq_zero
  have h1 : ∀ k, (s k).normSq = 1 := fun k => (hs k).1
  obtain ⟨C, hC, hgrad⟩ := State.exists_gradSq_le mol (n + 1) E
  have hsq : ∀ k (v : EuclideanSpace ℂ (Spins (n + 1))), ‖√(w k) • v‖ ^ 2 = w k * ‖v‖ ^ 2 :=
    fun k v => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw k)]
  have hn : ∀ k, ∫ x, ‖(s k).spinor x‖ ^ 2 = 1 := fun k => by
    rw [← h1 k, State.normSq_eq]
    exact integral_congr_ae (ae_of_all _ fun x => (s k).length_sq x)
  obtain ⟨u, g, hug, hu⟩ := exists_sequence_hasH1Gradient
    (fun k => (s k).hasH1Gradient_spinor.const_smul √(w k)) (a := fun k => w k * (1 + C))
    (hw1.summable.mul_right _) (fun k => by
      simp only [hsq, integral_const_mul, hn]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw k)) fun k q => by
      simp only [hsq, integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hw k)
      have h2 : (s k).gradSq ≤ C := by simpa [h0, h1] using hgrad (s k)
      have h3 : ∫ x, ‖(s k).spinorGradient q x‖ ^ 2 ≤ (s k).gradSq := by
        have e1 : ∀ x, ‖(s k).spinorGradient q x‖ ^ 2 = ∑ σ, ‖(s k).grad σ q x‖ ^ 2 := fun x =>
          EuclideanSpace.norm_sq_eq _
        simp only [e1]
        rw [integral_finsetSum _ fun σ _ =>
          (((s k).hasH1Gradient σ).memLp_gradient q).integrable_norm_pow two_ne_zero, State.gradSq]
        exact Finset.sum_le_sum fun σ _ => Finset.single_le_sum
          (f := fun q => ∫ x, ‖(s k).grad σ q x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ q)
      linarith
  refine ⟨E, u, g, hug.hasH2Laplacian_of_equation fun η hη => ?_, ?_⟩
  · -- the equation for every component
    have i1 : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
        {v : Config (n + 1) → F} {dv : Fin (n + 1) × Fin 3 → Config (n + 1) → F},
        HasH1Gradient v dv → Integrable fun x => (mol.hamiltonian η x - E * η x) • v x := by
      intro F _ _ _ v dv hv
      refine (((L2Limit.integrable_smul hη.laplacian.memLp hv.memLp).smul (-(1 / 2) : ℝ)).add
        ((L2Limit.integrable_smul hη.memLp (hv.memLp_coulombEnergy_smul (mol := mol))).sub
          ((L2Limit.integrable_smul hη.memLp hv.memLp).smul E))).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Molecule.hamiltonian]
      module
    ext k σ
    rw [Sequences.integral_apply (i1 hug)]
    have h2 : ∫ x, ((mol.hamiltonian η x - E * η x) • u x) k =
        √(w k) • ∫ x, (mol.hamiltonian η x - E * η x) • (s k).spinor x := by
      rw [← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [hu] with x hx
      rw [lp.coeFn_smul, Pi.smul_apply, hx, smul_comm]
    rw [h2, PiLp.smul_apply, eval_integral_piLp
      fun σ => (i1 ((s k).hasH1Gradient σ) :)]
    exact (congrArg _ ((s k).equation hE' (h0 k) σ hη)).trans (smul_zero _)
  · -- the density
    have hu2 : Integrable fun x => ‖u x‖ ^ 2 := hug.memLp.integrable_norm_pow two_ne_zero
    have h2 : ∀ᵐ x, HasSum (fun k => w k * (s k).totalDensity x) (‖u x‖ ^ 2) := by
      filter_upwards [hu] with x hx
      have h3 := Sequences.hasSum_norm_sq (u x)
      simp only [hx, hsq] at h3
      exact h3.congr_fun fun k => by rw [← State.length_sq]; rfl
    have h3 : ∀ A, MeasurableSet A →
        ∫ y in A, ρ y = ∫ y in A, onePoint (fun _ x => ‖u x‖ ^ 2) y := fun A hA' => by
      let m : Config (n + 1) → ℝ := fun x => ∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)
      have hm0 : ∀ x, 0 ≤ m x := fun x =>
        Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hm1 : ∀ x, m x ≤ (n + 1 : ℕ) := fun x => by
        have e1 : ∑ _j : Fin (n + 1), (1 : ℝ) = (n + 1 : ℕ) := by simp
        rw [← e1]
        exact Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      have hmm : Measurable m := Finset.measurable_sum _ fun j _ =>
        (measurable_const.indicator hA').comp (continuous_pos j).measurable
      have i1 : ∀ k, Integrable fun x => m x * (w k * (s k).totalDensity x) := fun k =>
        ((s k).integrable_totalDensity.const_mul _).bdd_mul (c := (n + 1 : ℕ))
          hmm.aestronglyMeasurable (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hm0 x)]
            exact hm1 x)
      have h4 : ∀ k, ∫ x, m x * (w k * (s k).totalDensity x) = w k * (s k).electronsIn A :=
        fun k => by
        have e1 : ∀ x, m x * (w k * (s k).totalDensity x) =
            w k * ∑ σ, m x * ‖(s k).ψ σ x‖ ^ 2 := fun x => by
          rw [State.totalDensity, ← Finset.mul_sum]
          ring
        simp only [e1]
        rw [integral_const_mul, integral_finsetSum _ fun σ _ => ?_]
        · rfl
        · simp only [m, Finset.sum_mul]
          exact integrable_finsetSum _ fun j _ => (s k).integrable_electronsIn hA' σ j
      have h5 : ∀ k x, 0 ≤ m x * (w k * (s k).totalDensity x) := fun k x =>
        mul_nonneg (hm0 x) (mul_nonneg (hw k) ((s k).totalDensity_nonneg x))
      have h6 := hasSum_integral_of_summable_integral_norm i1 (by
        simp only [Real.norm_eq_abs, abs_of_nonneg (h5 _ _), h4]
        exact (hA A hA').summable)
      simp only [h4] at h6
      rw [(hA A hA').unique h6, ← integral_indicator hA']
      have e2 : A.indicator (onePoint fun _ x => ‖u x‖ ^ 2) =
          fun y => A.indicator (fun _ => (1 : ℝ)) y * onePoint (fun _ x => ‖u x‖ ^ 2) y :=
        funext fun y => by by_cases hy : y ∈ A <;> simp [hy]
      have i2 : ∀ j : Fin (n + 1), Integrable fun x =>
          A.indicator (fun _ => (1 : ℝ)) (pos x j) * ‖u x‖ ^ 2 := fun j =>
        integrable_pos_mul (C := 1) (measurable_const.indicator hA') (fun y => by
          by_cases hy : y ∈ A <;> simp [hy]) hu2
      rw [e2, (integral_mul_onePoint i2).2, ← integral_finsetSum _ fun j _ => i2 j]
      refine integral_congr_ae ?_
      filter_upwards [h2] with x hx
      rw [(hx.mul_left (m x)).tsum_eq, Finset.sum_mul]
    have h7 : Integrable (onePoint fun (_ : Fin (n + 1)) x => ‖u x‖ ^ 2) :=
      integrable_onePoint fun _ => hu2
    refine ⟨hρ.ae_eq_of_forall_setIntegral_eq _ _ h7 fun A hA' _ => h3 A hA', ?_⟩
    have h8 := hA Set.univ .univ
    rw [setIntegral_univ] at h8
    have h9 : ∀ k, (s k).electronsIn Set.univ = (n + 1 : ℕ) := fun k => by
      simp only [State.electronsIn, Set.indicator_univ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, integral_const_mul, ← Finset.mul_sum]
      rw [(hs k).1, mul_one]
    simp only [h9] at h8
    simpa using h8.unique (hw1.mul_right _)

end MolecularGround
