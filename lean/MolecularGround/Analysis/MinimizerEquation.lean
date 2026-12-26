module

public import MolecularGround.Analysis.Interaction
public import MolecularGround.Analysis.Minimizers

/-!
# Minimizers solve the equation

A state of least energy is orthogonal, in the form of `H_n - E`, to all states
(`State.pairing_eq_zero`). A test function at one spin configuration, summed over all permutations
of the electrons with their signs, is a state. `H_n` commutes with permutations, so each component
of a minimizer solves `H_n w = E w` in the sense of distributions (`State.equation`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ}

section Permutations

/-- A permutation as a division in which no electron leaves. -/
def permDivision (π : Equiv.Perm (Fin n)) : Division n 0 n :=
  (Equiv.emptySum (Fin 0) (Fin n)).trans π

variable {η : Config n → ℝ} (π : Equiv.Perm (Fin n))

lemma isTest_permute (hη : IsTest η) : IsTest fun x => η (permute π x) := by
  have h1 : (fun x => η (permute π x)) = fun x => η (permuteL π x) := by simp only [permuteL_apply]
  rw [h1]
  exact ⟨hη.smooth.comp (permuteL π).contDiff, hη.compact.comp_homeomorph (permuteL π).toHomeomorph⟩

/-- `H_n` commutes with permutations of the electrons. -/
lemma hamiltonian_permute (hη : ContDiff ℝ ∞ η) (x : Config n) :
    mol.hamiltonian (fun x => η (permute π x)) x = mol.hamiltonian η (permute π x) := by
  have h1 := (permDivision π).laplacian_staying hη x
  have h2 := coulombEnergy_sub_staying mol (permDivision π) x
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, neg_zero, add_zero,
    mul_zero, sub_eq_zero] at h2
  rw [Molecule.hamiltonian, Molecule.hamiltonian, h2]
  exact congrArg (-(1 / 2) * · + _) h1

/-- `H_n` is linear. -/
lemma isTest_sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) {f : κ → Config n → ℝ}
    (hf : ∀ k, IsTest (f k)) : IsTest (fun x => ∑ k ∈ s, a k * f k x) ∧
      ∀ x, mol.hamiltonian (fun x => ∑ k ∈ s, a k * f k x) x =
        ∑ k ∈ s, a k * mol.hamiltonian (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun x => by simp [Molecule.hamiltonian]⟩
  | insert k s hk ih =>
    have h1 : IsTest fun x => a k * f k x := .smul contDiff_const (hf k)
    simp only [Finset.sum_insert hk]
    refine ⟨⟨h1.smooth.add ih.1.smooth, h1.compact.add ih.1.compact⟩, fun x => ?_⟩
    rw [← ih.2, Molecule.hamiltonian, laplacian_add_fun h1.smooth ih.1.smooth,
      laplacian_const_mul_fun (hf k).smooth, Molecule.hamiltonian, Molecule.hamiltonian]
    ring

end Permutations

/-- The equation in the sense of distributions and the quadratic form. -/
lemma HasH1Gradient.integral_hamiltonian {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u g) (mol : Molecule) (E : ℝ) {η : Config n → ℝ} (hη : IsTest η) :
    Integrable (fun x => (mol.hamiltonian η x - E * η x) • u x) ∧
      Integrable (fun x => (1 / 2 : ℝ) • ∑ q, partialDeriv q η x • g q x +
        ((mol.coulombEnergy x - E) * η x) • u x) ∧
      ∫ x, (mol.hamiltonian η x - E * η x) • u x = ∫ x, ((1 / 2 : ℝ) •
        ∑ q, partialDeriv q η x • g q x + ((mol.coulombEnergy x - E) * η x) • u x) := by
  have i1 : Integrable fun x => (-(1 / 2) : ℝ) • Δ η x • u x :=
    (L2Limit.integrable_smul hη.laplacian.memLp h.memLp).smul (-(1 / 2) : ℝ)
  have i2 : Integrable fun x => ((mol.coulombEnergy x - E) * η x) • u x := by
    refine ((L2Limit.integrable_smul hη.memLp (h.memLp_coulombEnergy_smul (mol := mol))).sub
      ((L2Limit.integrable_smul hη.memLp h.memLp).smul E)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply]
    module
  have i3 := fun q => L2Limit.integrable_smul (hη.partialDeriv q).memLp (h.memLp_gradient q)
  have i4 := fun q => L2Limit.integrable_smul ((hη.partialDeriv q).partialDeriv q).memLp h.memLp
  have e1 : ∀ x, (mol.hamiltonian η x - E * η x) • u x = (-(1 / 2) : ℝ) • Δ η x • u x +
      ((mol.coulombEnergy x - E) * η x) • u x := fun x => by
    rw [Molecule.hamiltonian]
    module
  have i5 : Integrable fun x => (1 / 2 : ℝ) • ∑ q, partialDeriv q η x • g q x :=
    (integrable_finsetSum Finset.univ fun q _ => i3 q).smul (1 / 2 : ℝ)
  simp only [e1]
  refine ⟨i1.add i2, i5.add i2, ?_⟩
  refine (integral_add i1 i2).trans (Eq.trans ?_ (integral_add i5 i2).symm)
  congr 1
  rw [integral_smul, integral_smul, integral_finsetSum _ fun q _ => i3 q]
  have h2 : ∫ x, Δ η x • u x = -∑ q, ∫ x, partialDeriv q η x • g q x := by
    simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul]
    rw [integral_finsetSum _ fun q _ => i4 q, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => h.weak _ (hη.partialDeriv q) q
  rw [h2]
  module

namespace State

variable (s : State mol n) {E : ℝ}

/-- A state of least energy is orthogonal to all states in the form of `H_n - E`. -/
lemma pairing_eq_zero (hE : (E : EReal) ≤ groundEnergy mol n) (hs : s.excess E = 0)
    (t : State mol n) : s.pairing t E = 0 := by
  have h1 : ∀ b : ℝ, 0 ≤ 2 * b * s.pairing t E + b ^ 2 * t.excess E := fun b => by
    have h2 := (s.comb t 1 b).excess_nonneg hE
    rw [excess_comb, hs] at h2
    linarith
  set P := s.pairing t E
  set Q := t.excess E
  have hQ : 0 ≤ Q := t.excess_nonneg hE
  have h2 := h1 (-P / (Q + 1))
  have h3 : 2 * (-P / (Q + 1)) * P + (-P / (Q + 1)) ^ 2 * Q = -(P ^ 2 * (Q + 2) / (Q + 1) ^ 2) := by
    field_simp
    ring
  rw [h3, Left.nonneg_neg_iff] at h2
  have h4 : 0 < (Q + 2) / (Q + 1) ^ 2 := by positivity
  rw [mul_div_assoc] at h2
  exact pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm (nonpos_of_mul_nonpos_left h2 h4) (sq_nonneg P))

/-- **Minimizers solve the equation.** -/
theorem equation (hE : (E : EReal) ≤ groundEnergy mol n) (hs : s.excess E = 0) (σ₀ : Spins n)
    {η : Config n → ℝ} (hη : IsTest η) :
    ∫ x, (mol.hamiltonian η x - E * η x) • s.ψ σ₀ x = 0 := by
  let K : Spins n → ℂ := fun σ => ∫ x, (mol.hamiltonian η x - E * η x) • s.ψ σ x
  let sgn : Equiv.Perm (Fin n) → ℝ := fun π => ((Equiv.Perm.sign π : ℤ) : ℝ)
  have hsgn : ∀ π, sgn π * sgn π = 1 := fun π => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [sgn, h]
  let a : Spins n → Equiv.Perm (Fin n) → ℝ := fun τ π => sgn π * if τ ∘ π = σ₀ then 1 else 0
  let f : Spins n → Config n → ℝ := fun τ x => ∑ π, a τ π * η (permute π x)
  have hf := fun τ => isTest_sum (mol := mol) Finset.univ (a τ) fun π => isTest_permute π hη
  have hfK : ∀ τ, IsTest fun x => f τ x • K σ₀ := fun τ =>
    ⟨(hf τ).1.smooth.smul contDiff_const, (hf τ).1.compact.smul_right⟩
  -- the antisymmetric test function
  let t : State mol n := of (fun τ x => f τ x • K σ₀)
    (fun τ q => partialDeriv q fun x => f τ x • K σ₀) (fun τ => (hfK τ).hasH1Gradient)
      fun ρ τ => ae_of_all _ fun x => by
        have h1 : f (τ ∘ ρ) (permute ρ x) = sgn ρ * f τ x := by
          simp only [f]
          rw [Finset.mul_sum]
          refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) (Equiv.sum_comp (Equiv.mulLeft ρ)
            fun π => sgn ρ * (a τ π * η (permute π x)))
          have h2 : sgn (ρ * π) = sgn ρ * sgn π := by simp [sgn]
          have h3 : a (τ ∘ ρ) π = sgn ρ * a τ (ρ * π) := by
            simp only [a, h2, ← mul_assoc, hsgn, one_mul]
            rfl
          rw [h3, mul_assoc]
          rfl
        simp only [h1, Complex.real_smul, sgn]
        push_cast
        ring
  have h1 := s.pairing_eq_zero hE hs t
  have h2 : ∀ τ, ∫ x, (mol.hamiltonian (f τ) x - E * f τ x) • s.ψ τ x =
      ∑ π : Equiv.Perm (Fin n), (if τ ∘ π = σ₀ then (1 : ℝ) else 0) • K (τ ∘ π) := by
    intro τ
    have h3 : ∀ x, (mol.hamiltonian (f τ) x - E * f τ x) • s.ψ τ x = ∑ π, a τ π •
        (mol.hamiltonian (fun x => η (permute π x)) x - E * η (permute π x)) • s.ψ τ x := by
      intro x
      rw [(hf τ).2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
      refine Finset.sum_congr rfl fun π _ => ?_
      module
    have i1 : ∀ π, Integrable fun x => a τ π •
        (mol.hamiltonian (fun x => η (permute π x)) x - E * η (permute π x)) • s.ψ τ x := fun π =>
      ((s.hasH1Gradient τ).integral_hamiltonian mol E (isTest_permute π hη)).1.smul (a τ π)
    refine (integral_congr_ae (ae_of_all _ h3)).trans
      ((integral_finsetSum _ fun π _ => i1 π).trans (Finset.sum_congr rfl fun π _ => ?_))
    rw [integral_smul]
    have h4 : ∫ x, (mol.hamiltonian (fun x => η (permute π x)) x - E * η (permute π x)) • s.ψ τ x =
        sgn π • K (τ ∘ π) := by
      have hπ := measurePreserving_permute (n := n) π
      have h5 := integral_map hπ.aemeasurable
        (f := fun x => (mol.hamiltonian η x - E * η x) • s.ψ (τ ∘ π) x) (by
          rw [hπ.map_eq]
          exact ((s.hasH1Gradient _).integral_hamiltonian mol E hη).1.aestronglyMeasurable)
      rw [hπ.map_eq] at h5
      change _ = sgn π • ∫ x, (mol.hamiltonian η x - E * η x) • s.ψ (τ ∘ π) x
      rw [h5, ← integral_smul]
      refine integral_congr_ae ((s.antisymmetric π τ).mono fun x hx => ?_)
      have h6 : s.ψ τ x = sgn π • s.ψ (τ ∘ π) (permute π x) := by
        rw [hx, ← Complex.ofReal_intCast, ← Complex.real_smul, smul_smul, hsgn, one_smul]
      simp only [hamiltonian_permute π hη.smooth]
      rw [h6, smul_comm]
    rw [h4, smul_smul]
    congr 1
    simp only [a]
    rw [mul_right_comm, hsgn, one_mul]
  have h3 : s.pairing t E =
      ⟪∑ τ, ∫ x, (mol.hamiltonian (f τ) x - E * f τ x) • s.ψ τ x, K σ₀⟫_ℝ := by
    rw [sum_inner, pairing]
    refine Finset.sum_congr rfl fun τ _ => ?_
    obtain ⟨-, i1, h4⟩ := (s.hasH1Gradient τ).integral_hamiltonian mol E (hf τ).1
    rw [h4, real_inner_comm, ← integral_inner i1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h5 : ∀ q, partialDeriv q (fun x => f τ x • K σ₀) x = partialDeriv q (f τ) x • K σ₀ := by
      intro q
      rw [partialDeriv, fderiv_smul_const ((hf τ).1.smooth.differentiable (by simp) x)]
      rfl
    simp only [t, of, h5, inner_add_right, inner_smul_right, inner_sum,
      real_inner_comm (K σ₀)]
    ring
  have h4 : ∑ τ, ∑ π : Equiv.Perm (Fin n), (if τ ∘ π = σ₀ then (1 : ℝ) else 0) • K (τ ∘ π) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) • K σ₀ := by
    rw [Finset.sum_comm]
    have h5 : ∀ π : Equiv.Perm (Fin n),
        ∑ τ : Spins n, (if τ ∘ π = σ₀ then (1 : ℝ) else 0) • K (τ ∘ π) = K σ₀ := fun π => by
      refine ((Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))).sum_comp fun τ : Spins n =>
        (if τ = σ₀ then (1 : ℝ) else 0) • K τ).trans ?_
      simp
    simp only [h5, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  simp only [h2] at h3
  rw [h4, h1, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
  have h5 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h6 : ‖K σ₀‖ ^ 2 = 0 := (mul_eq_zero.1 h3.symm).resolve_left h5
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)

end State

end MolecularGround
