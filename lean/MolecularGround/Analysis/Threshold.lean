module

public import MolecularGround.Analysis.StateSlices

/-!
# One electron far away

Multiply a state of `n + 1` electrons by a function of the position of one electron. The energy of
the product is at least the ground-state energy of `n` electrons, up to a small constant and a
term near the nuclei (`exists_threshold_bound`): the energy of the other electrons is at least this
large, the repulsion is nonnegative, and the kinetic energy of the electron bounds its attraction.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The division in which only electron `j` leaves. -/
def oneLeaves {n : ℕ} (j : Fin (n + 1)) : Division (n + 1) 1 n :=
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (add_comm 1 n))
  e.trans (Equiv.swap (e (.inl 0)) j)

lemma oneLeaves_inl {n : ℕ} (j : Fin (n + 1)) (i : Fin 1) : oneLeaves j (.inl i) = j := by
  rw [Subsingleton.elim i 0]
  simp [oneLeaves]

lemma exists_oneLeaves_inr {n : ℕ} {j k : Fin (n + 1)} (h : k ≠ j) :
    ∃ i, oneLeaves j (.inr i) = k := by
  obtain ⟨i | i, hi⟩ := (oneLeaves j).surjective k
  · exact absurd (hi.symm.trans (oneLeaves_inl j i)) h
  · exact ⟨i, hi⟩

/-- The position `p` as a configuration of one electron. -/
def oneAt (p : R3) : Config 1 := WithLp.toLp 2 fun q => p q.2

/-- The electrons repel each other, so only the attraction of the electrons that leave lowers the
energy. -/
lemma le_coulombEnergy {n m q : ℕ} (mol : Molecule) (e : Division n m q) (x : Config n) :
    mol.coulombEnergy (e.staying x) - ∑ i : Fin m, mol.potential (pos x (e (.inl i))) ≤
      mol.coulombEnergy x := by
  have h := coulombEnergy_sub_staying mol e x
  have h1 : 0 ≤ (∑ j : Fin m, ∑ k : Fin m,
      if j = k then 0 else 1 / dist (pos x (e (.inl j))) (pos x (e (.inl k)))) +
      ((∑ j : Fin m, ∑ k : Fin q, 1 / dist (pos x (e (.inl j))) (pos x (e (.inr k)))) +
        ∑ j : Fin q, ∑ k : Fin m, 1 / dist (pos x (e (.inr j))) (pos x (e (.inl k)))) := by
    refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
      (by positivity)
    split_ifs <;> positivity
  simp only [e.pos_leaving] at h
  linarith

/-- **One electron far away.** -/
theorem exists_threshold_bound (mol : Molecule) {n : ℕ} {E η : ℝ} (hη : 0 < η)
    (hE : (E : EReal) ≤ groundEnergy mol n) : ∃ C R : ℝ, 0 ≤ C ∧
    ∀ (s : State mol (n + 1)) (j : Fin (n + 1)) (b : Config 1 → ℝ), ContDiff ℝ ∞ b →
      ∀ a : Config (n + 1) → ℝ, IsBoundedSmooth a → (∀ x, a x = b ((oneLeaves j).leaving x)) →
      (E - η) * ∑ σ, ∫ x, ‖a x • s.ψ σ x‖ ^ 2 ≤
        ∑ σ, energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ)) +
          C * ∑ σ, ∫ x, if ‖pos x j‖ < R then ‖a x • s.ψ σ x‖ ^ 2 else 0 := by
  obtain ⟨C, R, hC, hV⟩ := exists_integral_potential_le mol (ε := 1 / 2) (by norm_num) hη
  refine ⟨C, R, hC, fun s j b hb a ha hab => ?_⟩
  set e := oneLeaves j
  have he : ∀ i : Fin 1, e (.inl i) = j := oneLeaves_inl j
  have hs := fun σ => (s.hasH1Gradient σ).mul ha
  obtain ⟨A, hA⟩ := ha.bounded
  have hA' : ∀ X, b X ^ 2 ≤ A ^ 2 := fun X => by
    have h1 := hab (e.join X 0)
    rw [e.leaving_join] at h1
    rw [← h1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA _) 2
  have h1 : 0 ≤ ∑ σ, ∫ x, a x ^ 2 * s.stayingDensity e E σ x := by
    simp only [hab]
    exact s.staying_nonneg e hE (hb.continuous.pow 2) (fun X => sq_nonneg _) hA'
  -- one spin configuration
  have h2 : ∀ σ, (∫ x, a x ^ 2 * s.stayingDensity e E σ x) + E * (∫ x, ‖a x • s.ψ σ x‖ ^ 2) +
      1 / 2 * (∑ i, ∫ x, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2) -
        (∫ x, mol.potential (pos x j) * ‖a x • s.ψ σ x‖ ^ 2) ≤
      energyForm mol (fun x => a x • s.ψ σ x) (mulGradient a (s.ψ σ) (s.grad σ)) := by
    intro σ
    have i1 : Integrable fun x => a x ^ 2 * s.stayingDensity e E σ x :=
      (s.integrable_stayingDensity e E σ).bdd_mul (c := A ^ 2)
        (ha.smooth.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _), hab]
          exact hA' _)
    have i2 := (hs σ).integrable_sq.const_mul E
    have i3 := (integrable_finsetSum Finset.univ fun i _ =>
      (hs σ).integrable_gradient_sq (j, i)).const_mul (1 / 2)
    have i4 := (hs σ).integrable_potential mol j
    rw [← integral_const_mul, ← integral_finsetSum _ fun i _ =>
      (hs σ).integrable_gradient_sq (j, i), ← integral_const_mul]
    refine le_trans (le_of_eq ?_) (integral_mono (((i1.add i2).add i3).sub i4)
      ((hs σ).integrable_kinetic.add ((hs σ).integrable_coulomb mol)) fun x => ?_)
    · refine ((integral_sub ((i1.add i2).add i3) i4).trans ?_).symm
      refine congrArg (· - _) ((integral_add (i1.add i2) i3).trans ?_)
      exact congrArg (· + _) (integral_add i1 i2)
    · have h3 := le_coulombEnergy mol e x
      simp only [he, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h3
      have h4 : ∀ p : Fin n × Fin 3, ‖mulGradient a (s.ψ σ) (s.grad σ) (e (.inr p.1), p.2) x‖ ^ 2 =
          a x ^ 2 * ‖s.grad σ (e (.inr p.1), p.2) x‖ ^ 2 := fun p => by
        have h5 : partialDeriv (e (.inr p.1), p.2) a x = 0 := by
          rw [show a = fun x => b (e.leaving x) from funext hab]
          exact e.partialDeriv_leaving_inr hb p x
        rw [mulGradient, h5, zero_smul, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h5 : ∑ q, ‖mulGradient a (s.ψ σ) (s.grad σ) q x‖ ^ 2 =
          (∑ i, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2) +
            a x ^ 2 * ∑ p : Fin n × Fin 3, ‖s.grad σ (e (.inr p.1), p.2) x‖ ^ 2 := by
        rw [e.sum_coordinates]
        simp only [h4, he, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton]
      have h6 : ‖a x • s.ψ σ x‖ ^ 2 = a x ^ 2 * ‖s.ψ σ x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h7 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖a x • s.ψ σ x‖)
      change a x ^ 2 * s.stayingDensity e E σ x + E * ‖a x • s.ψ σ x‖ ^ 2 +
        1 / 2 * ∑ i, ‖mulGradient a (s.ψ σ) (s.grad σ) (j, i) x‖ ^ 2 -
          mol.potential (pos x j) * ‖a x • s.ψ σ x‖ ^ 2 ≤
        1 / 2 * ∑ q, ‖mulGradient a (s.ψ σ) (s.grad σ) q x‖ ^ 2 +
          mol.coulombEnergy x * ‖a x • s.ψ σ x‖ ^ 2
      rw [h5, State.stayingDensity]
      rw [h6] at h7 ⊢
      linarith
  have h3 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => (h2 σ).trans' <|
    sub_le_sub_left (hV j _ _ (hs σ)) _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

end MolecularGround
