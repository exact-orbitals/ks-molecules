module

public import MolecularGround.Analysis.FarRegion

/-!
# The energy of interaction with distant electrons

Where the electrons that leave are at distances of order `|X|` from the nuclei and from all other
electrons, the Coulomb energy differs from the one of the electrons that stay by at most `C / |X|`.
-/

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The sum over pairs, written over ordered pairs. -/
lemma sum_lt_eq {ι : Type*} [Fintype ι] [LinearOrder ι] {s : ι → ι → ℝ}
    (hs : ∀ j k, s j k = s k j) :
    ∑ j, ∑ k, (if j < k then s j k else 0) = 1 / 2 * ∑ j, ∑ k, if j = k then 0 else s j k := by
  have h1 : ∑ j, ∑ k, (if j = k then 0 else s j k) =
      ∑ j, ∑ k, (if j < k then s j k else 0) + ∑ j, ∑ k, (if k < j then s k j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt, hs j k]
  rw [h1, Finset.sum_comm (f := fun j k => if k < j then s k j else 0)]
  ring

/-- The interaction of the electrons that leave with the nuclei, with each other and with the
electrons that stay. -/
lemma coulombEnergy_sub_staying (mol : Molecule) (e : Division n m q) (x : Config n) :
    mol.coulombEnergy x - mol.coulombEnergy (e.staying x) =
      -(∑ i : Fin m, mol.potential (pos (e.leaving x) i)) + 1 / 2 *
        ((∑ j : Fin m, ∑ k : Fin m,
          if j = k then 0 else 1 / dist (pos x (e (.inl j))) (pos x (e (.inl k)))) +
          ((∑ j : Fin m, ∑ k : Fin q, 1 / dist (pos x (e (.inl j))) (pos x (e (.inr k)))) +
            ∑ j : Fin q, ∑ k : Fin m, 1 / dist (pos x (e (.inr j))) (pos x (e (.inl k))))) := by
  let s : Fin n → Fin n → ℝ := fun j k => 1 / dist (pos x j) (pos x k)
  let s' : Fin q → Fin q → ℝ := fun j k => 1 / dist (pos (e.staying x) j) (pos (e.staying x) k)
  have e1 : ∑ j, ∑ k, (if j < k then s j k else 0) - ∑ j, ∑ k, (if j < k then s' j k else 0) =
      1 / 2 * ((∑ j : Fin m, ∑ k : Fin m, if j = k then 0 else s (e (.inl j)) (e (.inl k))) +
        ((∑ j : Fin m, ∑ k : Fin q, s (e (.inl j)) (e (.inr k))) +
          ∑ j : Fin q, ∑ k : Fin m, s (e (.inr j)) (e (.inl k)))) := by
    rw [sum_lt_eq (s := s) fun j k => by simp only [s, dist_comm],
      sum_lt_eq (s := s') fun j k => by simp only [s', dist_comm], ← e.sum_comp]
    simp only [← e.sum_comp (fun k => if e _ = k then (0 : ℝ) else s _ k), Fintype.sum_sum_type,
      e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
      Finset.sum_add_distrib]
    simp only [s, s', e.pos_staying]
    ring
  have e2 : ∑ j, mol.potential (pos x j) = (∑ i : Fin m, mol.potential (pos (e.leaving x) i)) +
      ∑ i : Fin q, mol.potential (pos (e.staying x) i) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    rfl
  have e4 : mol.coulombEnergy x - mol.coulombEnergy (e.staying x) =
      -(∑ i : Fin m, mol.potential (pos (e.leaving x) i)) +
        (∑ j, ∑ k, (if j < k then s j k else 0) - ∑ j, ∑ k, (if j < k then s' j k else 0)) := by
    simp only [Molecule.coulombEnergy, e2, s, s']
    ring
  rw [e4, e1]

/-- **The interaction with distant electrons.** -/
lemma exists_interaction_le (mol : Molecule) (e : Division n m q) {c a : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) : ∃ R₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Config n, R₀ ≤ ‖e.leaving x‖ →
      ‖e.staying x‖ ≤ a * ‖e.leaving x‖ →
      (∀ j, c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j‖) →
      (∀ j k, j ≠ k → c * ‖e.leaving x‖ ≤ ‖pos (e.leaving x) j - pos (e.leaving x) k‖) →
      |mol.coulombEnergy x - mol.coulombEnergy (e.staying x)| ≤ C / ‖e.leaving x‖ := by
  obtain ⟨P, hP0, hP⟩ : ∃ P > 0, ∀ b, ‖mol.position b‖ ≤ P := by
    refine ⟨∑ b, ‖mol.position b‖ + 1, by positivity, fun b => ?_⟩
    have := Finset.single_le_sum (f := fun b => ‖mol.position b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    linarith
  have hZ : 0 ≤ ∑ b, mol.charge b := Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
  refine ⟨2 * P / c, by positivity, 2 / c * (m * ∑ b, mol.charge b + (m * m + m * q + q * m)),
    by positivity, fun x h1 h2 h3 h4 => ?_⟩
  set r := ‖e.leaving x‖ with hr
  have hr0 : 0 < r := (by positivity : 0 < 2 * P / c).trans_le h1
  have hcr : P ≤ c * r / 2 := by
    rw [div_le_iff₀ hc] at h1
    linarith
  have hd : 0 < c * r / 2 := by positivity
  have hstay' : ∀ i, ‖pos (e.staying x) i‖ ≤ c * r / 2 := fun i => by
    refine (norm_pos_le _ i).trans (h2.trans ?_)
    nlinarith
  have hinv : ∀ {p : R3}, c * r / 2 ≤ ‖p‖ → |1 / ‖p‖| ≤ 2 / c / r := fun {p} hp => by
    rw [abs_of_nonneg (by positivity)]
    refine (one_div_le_one_div_of_le hd hp).trans (le_of_eq ?_)
    field_simp
  let s : Fin n → Fin n → ℝ := fun j k => 1 / dist (pos x j) (pos x k)
  -- The nuclei.
  have b1 : |∑ i : Fin m, mol.potential (pos (e.leaving x) i)| ≤
      m * ((∑ b, mol.charge b) * (2 / c / r)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      (∑ b, mol.charge b) * (2 / c / r)) fun i _ => ?_).trans (le_of_eq (by simp)))
    rw [Molecule.potential, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos (mol.charge_pos b), dist_eq_norm]
    refine mul_le_mul_of_nonneg_left (hinv ?_) (mol.charge_pos b).le
    have h5 := h3 i
    have h6 := norm_sub_norm_le (pos (e.leaving x) i) (mol.position b)
    have h7 := hP b
    linarith
  -- The other electrons.
  have b2 : |∑ j : Fin m, ∑ k : Fin m, if j = k then 0 else s (e (.inl j)) (e (.inl k))| ≤
      m * (m * (2 / c / r)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      m * (2 / c / r)) fun i _ => ?_).trans (le_of_eq (by simp)))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      2 / c / r) fun k _ => ?_).trans (le_of_eq (by simp)))
    split_ifs with h
    · rw [abs_zero]
      positivity
    · simp only [s, dist_eq_norm]
      refine hinv ((by linarith [mul_pos hc hr0] : c * r / 2 ≤ c * r).trans (h4 i k h))
  have b3 : ∀ (j : Fin m) (k : Fin q), |s (e (.inl j)) (e (.inr k))| ≤ 2 / c / r := by
    intro j k
    simp only [s, dist_eq_norm]
    refine hinv ?_
    have h6 := h3 j
    have h7 := hstay' k
    have h8 := norm_sub_norm_le (pos x (e (.inl j))) (pos x (e (.inr k)))
    rw [e.pos_leaving] at h6
    rw [e.pos_staying] at h7
    linarith
  have b4 : |∑ j : Fin m, ∑ k : Fin q, s (e (.inl j)) (e (.inr k))| ≤
      m * (q * (2 / c / r)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      q * (2 / c / r)) fun i _ => ?_).trans (le_of_eq (by simp)))
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
      2 / c / r) fun k _ => b3 i k).trans (le_of_eq (by simp)))
  have e3 : ∑ j : Fin q, ∑ k : Fin m, s (e (.inr j)) (e (.inl k)) =
      ∑ j : Fin m, ∑ k : Fin q, s (e (.inl j)) (e (.inr k)) := by
    rw [Finset.sum_comm]
    simp only [s, dist_comm]
  rw [coulombEnergy_sub_staying]
  change |-(∑ i : Fin m, mol.potential (pos (e.leaving x) i)) + 1 / 2 *
    ((∑ j : Fin m, ∑ k : Fin m, if j = k then 0 else s (e (.inl j)) (e (.inl k))) +
      ((∑ j : Fin m, ∑ k : Fin q, s (e (.inl j)) (e (.inr k))) +
        ∑ j : Fin q, ∑ k : Fin m, s (e (.inr j)) (e (.inl k))))| ≤ _
  rw [e3]
  have e5 : 2 / c * (m * ∑ b, mol.charge b + (m * m + m * q + q * m)) / r =
      m * ((∑ b, mol.charge b) * (2 / c / r)) + (m * (m * (2 / c / r)) +
        2 * (m * (q * (2 / c / r)))) := by ring
  rw [e5]
  have := abs_nonneg (∑ j : Fin m, ∑ k : Fin m, if j = k then 0 else s (e (.inl j)) (e (.inl k)))
  have := abs_nonneg (∑ j : Fin m, ∑ k : Fin q, s (e (.inl j)) (e (.inr k)))
  rw [abs_le] at b1 b2 b4 ⊢
  constructor <;> linarith

end MolecularGround
