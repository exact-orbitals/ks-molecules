module

public import MolecularGround.Analysis.StateLength
public import MolecularGround.Analysis.StateSlices
public import MolecularGround.Analysis.Threshold
public import MolecularGround.Analysis.ZeroSpreads

/-!
# No zero for one or two electrons

Let `s` be a state of least energy, and let there be an antisymmetric function of the spins. If `s`
vanishes when an electron is at `p`, then `s = 0` (`State.not_vanishesAt_of_spin`).

The length `w` of `s` solves the equation. At almost every point `z` one electron `j` is closer to
`p` than all others. The Coulomb energy is bounded from above on a tube that contains `z` and in
which only electron `j` reaches `p`, so `w` is zero near `z`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {p : R3}

lemma norm_sub_oneAt (X : Config 1) (p : R3) : ‖X - oneAt p‖ = ‖pos X 0 - p‖ :=
  norm_of_single fun i hi => absurd (Subsingleton.elim i 0) hi

lemma norm_leaving_sub_oneAt (j : Fin (n + 1)) (x : Config (n + 1)) :
    ‖(oneLeaves j).leaving x - oneAt p‖ = ‖pos x j - p‖ := by
  rw [norm_sub_oneAt, Division.pos_leaving, oneLeaves_inl]

/-- Almost surely no two electrons have the same distance from `p`. -/
lemma ae_norm_sub_ne (p : R3) :
    ∀ᵐ x : Config (n + 1), ∀ j k, k ≠ j → ‖pos x j - p‖ ≠ ‖pos x k - p‖ := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun hk => ?_
  obtain ⟨i, rfl⟩ := exists_oneLeaves_inr hk
  refine (oneLeaves j).ae_of_join ?_ fun y => ?_
  · exact (isOpen_ne_fun ((continuous_pos _).sub continuous_const).norm
      ((continuous_pos _).sub continuous_const).norm).measurableSet
  · have h1 := Measure.addHaar_sphere (volume : Measure (Config 1)) (oneAt p) ‖pos y i - p‖
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with X hX h2
    refine hX (mem_sphere_iff_norm.2 ?_)
    rw [Division.pos_join_inr, ← norm_leaving_sub_oneAt, Division.leaving_join] at h2
    exact h2

/-- A tube that contains `z`, on which the Coulomb energy is bounded from above. -/
lemma exists_tube (mol : Molecule) {z : Config (n + 1)} {j : Fin (n + 1)}
    (hz : ∀ k, k ≠ j → ‖pos z j - p‖ < ‖pos z k - p‖)
    (hz' : ∀ k l, k ≠ l → pos z k ≠ pos z l) :
    ∃ R ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      z ∈ tube (oneLeaves j) (oneAt p) ((oneLeaves j).staying z) R ρ ∧
      ∀ x ∈ tube (oneLeaves j) (oneAt p) ((oneLeaves j).staying z) R ρ,
        mol.coulombEnergy x ≤ C := by
  obtain ⟨R, hR, hR'⟩ : ∃ R, ‖pos z j - p‖ < R ∧ ∀ k, k ≠ j → R < ‖pos z k - p‖ := by
    have h1 : ∀ᶠ R in 𝓝[>] ‖pos z j - p‖, ∀ k, k ≠ j → R < ‖pos z k - p‖ :=
      eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk =>
        (eventually_lt_nhds (hz k hk)).filter_mono nhdsWithin_le_nhds
    obtain ⟨R, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨R, h3, h2⟩
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ k, k ≠ j → 2 * δ < ‖pos z k - p‖ - R) ∧
        ∀ k l, k ≠ l → 3 * δ < ‖pos z k - pos z l‖ := by
    have h0 : ∀ (a b : ℝ), 0 < b → ∀ᶠ δ in 𝓝[>] (0 : ℝ), a * δ < b := fun a b hb => by
      refine (Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const ?_
        |>.filter_mono nhdsWithin_le_nhds
      simpa using hb
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, k ≠ j → 2 * δ < ‖pos z k - p‖ - R :=
      eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk =>
        h0 _ _ (sub_pos.2 (hR' k hk))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k l, k ≠ l → 3 * δ < ‖pos z k - pos z l‖ :=
      eventually_all.2 fun k => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hk =>
        h0 _ _ (norm_pos_iff.2 (sub_ne_zero.2 (hz' k l hk)))
    obtain ⟨δ, ⟨h3, h4⟩, h5, h6⟩ :=
      ((h1.and h2).and ((h0 1 (1 / 2) (by norm_num)).and self_mem_nhdsWithin)).exists
    exact ⟨δ, h6, by linarith, h3, h4⟩
  refine ⟨R, δ ^ 2, ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), 1 / δ, pow_pos hδ 2, by nlinarith,
    ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rwa [norm_leaving_sub_oneAt]
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]
    exact pow_pos hδ 2
  have h1 : ‖pos x j - p‖ < R := by
    rw [← norm_leaving_sub_oneAt]
    exact hx.1
  have h2 : ∀ k, k ≠ j → ‖pos x k - pos z k‖ < δ := fun k hk => by
    obtain ⟨i, rfl⟩ := exists_oneLeaves_inr hk
    refine (norm_pos_le ((oneLeaves j).staying x - (oneLeaves j).staying z) i).trans_lt ?_
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hx.2
  have h3 : ∀ k, k ≠ j → δ < ‖pos x j - pos x k‖ := fun k hk => by
    have h4 := norm_sub_norm_le (pos z k - p) (pos z k - pos x k)
    have h5 := norm_sub_norm_le (pos x k - p) (pos x k - pos x j)
    rw [sub_sub_sub_cancel_left] at h4 h5
    rw [norm_sub_rev (pos z k) (pos x k)] at h4
    rw [norm_sub_rev (pos x k) (pos x j)] at h5
    linarith [h2 k hk, hδ2 k hk]
  have h4 : ∀ k l, k ≠ l → δ < ‖pos x k - pos x l‖ := fun k l hkl => by
    rcases eq_or_ne k j with rfl | hk
    · exact h3 l hkl.symm
    rcases eq_or_ne l j with rfl | hl
    · rw [norm_sub_rev]
      exact h3 k hk
    have h5 : ‖pos z k - pos z l‖ ≤ ‖pos x k - pos z k‖ + ‖pos x k - pos x l‖ +
        ‖pos x l - pos z l‖ := by
      have e1 : pos z k - pos z l = -(pos x k - pos z k) + (pos x k - pos x l) +
        (pos x l - pos z l) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    linarith [h2 k hk, h2 l hl, hδ3 k l hkl]
  have h5 : 0 ≤ ∑ j, mol.potential (pos x j) := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun a _ => div_nonneg (mol.charge_pos a).le dist_nonneg
  have h6 : ∑ k, ∑ l, (if k < l then 1 / dist (pos x k) (pos x l) else 0) ≤
      ∑ _k : Fin (n + 1), ∑ _l : Fin (n + 1), 1 / δ := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    split_ifs with h
    · rw [dist_eq_norm]
      exact one_div_le_one_div_of_le hδ (h4 k l h.ne).le
    · positivity
  rw [Molecule.coulombEnergy]
  linarith

/-- **No zero with an antisymmetric function of the spins.** -/
theorem State.not_vanishesAt_of_spin (s : State mol (n + 1)) {E : ℝ}
    (hE : (E : EReal) ≤ groundEnergy mol (n + 1)) (hs : s.excess E = 0) (h1 : s.normSq ≠ 0)
    {χ : Spins (n + 1) → ℝ} (hχ : ∀ (π : Equiv.Perm (Fin (n + 1))) τ,
      χ (τ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * χ τ) (hχ0 : ∃ τ, χ τ ≠ 0) :
    ¬ VanishesAt p s.ψ := by
  intro h
  obtain ⟨τ₀, hτ₀⟩ := hχ0
  let N : Set (Config (n + 1)) := {z | s.length z ≠ 0 ∧
    ∀ j k, k ≠ j → ‖pos z j - p‖ ≠ ‖pos z k - p‖}
  have h2 : volume N = 0 := by
    refine measure_null_of_locally_null N fun z hz => ?_
    obtain ⟨j, hj⟩ := Finite.exists_min fun j => ‖pos z j - p‖
    obtain ⟨R, ρ, C, hρ, hρ', hzS, hC⟩ := exists_tube mol (p := p) (z := z) (j := j)
      (fun k hk => (hj k).lt_of_ne (hz.2 j k hk)) fun k l hkl h3 => hz.2 l k hkl (by rw [h3])
    have h3 : Tendsto (fun r => (∫ x in {x | ‖(oneLeaves j).leaving x - oneAt p‖ < r},
        s.length x ^ 2) / r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [norm_leaving_sub_oneAt, s.length_sq] using s.tendsto_totalDensity h j
    obtain ⟨U, hU, h4⟩ := exists_nhds_ae_eq_zero (oneLeaves j) (E := E) (C₁ := C - E)
      s.length_nonneg s.hasH1Gradient_length.memLp
      (fun η hη => s.length_equation hE hs hχ hτ₀ hη) hρ hρ'
      (fun x hx => sub_le_sub_right (hC x hx) E) h3 hzS
    refine ⟨U ∩ N, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, ?_⟩
    exact measure_mono_null (fun x hx => fun h5 => hx.2.1 (h5 hx.1)) (ae_iff.1 h4)
  refine h1 (s.normSq_eq.trans (integral_eq_zero_of_ae ?_))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, ae_norm_sub_ne p] with x hx hx'
  rw [← s.length_sq]
  by_contra h3
  exact hx ⟨fun h4 => h3 (by simp [h4]), hx'⟩

/-- For at most two electrons there is an antisymmetric function of the spins. -/
lemma exists_spin (hn : n + 1 ≤ 2) : ∃ χ : Spins (n + 1) → ℝ,
    (∀ (π : Equiv.Perm (Fin (n + 1))) τ, χ (τ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * χ τ) ∧
      ∃ τ, χ τ ≠ 0 := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · refine ⟨fun _ => 1, fun π τ => ?_, 0, one_ne_zero⟩
    have h : ∀ π : Equiv.Perm (Fin 1), (Equiv.Perm.sign π : ℤ) = 1 := by decide
    rw [h, Int.cast_one, one_mul]
  · refine ⟨fun τ => (((τ 0 : ℕ) - (τ 1 : ℕ) : ℤ) : ℝ), fun π τ => ?_, ![1, 0], by simp⟩
    have h : ∀ (π : Equiv.Perm (Fin 2)) (τ : Fin 2 → Fin 2),
        ((τ (π 0) : ℕ) - (τ (π 1) : ℕ) : ℤ) = Equiv.Perm.sign π * ((τ 0 : ℕ) - (τ 1 : ℕ)) := by
      decide
    simp only [Function.comp_apply]
    exact_mod_cast h π τ

end MolecularGround
