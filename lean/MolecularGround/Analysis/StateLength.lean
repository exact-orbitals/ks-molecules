module

public import MolecularGround.Analysis.Modulus
public import MolecularGround.Analysis.MinimizerEquation

/-!
# The length of a state

Let `s` be a state of least energy and let `w = (∑_σ |ψ_σ|²)^(1/2)` be its length. If there is an
antisymmetric function of the spins, which is the case for one and for two electrons, then `w`
solves the same equation `H_n w = E w` as `s` (`State.length_equation`). For the product of `w` with
the function of the spins is a state, and its energy is not larger.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ}

/-- Real functions in `H¹` as complex functions. -/
lemma HasH1Gradient.ofReal {w : Config n → ℝ} {g : Fin n × Fin 3 → Config n → ℝ}
    (h : HasH1Gradient w g) :
    HasH1Gradient (fun x => (w x : ℂ)) fun q x => (g q x : ℂ) := by
  refine ⟨h.memLp.ofReal, fun q => (h.memLp_gradient q).ofReal, fun η hη q => ?_⟩
  have h1 := congrArg (fun r : ℝ => (r : ℂ)) (h.weak η hη q)
  simp only [Complex.ofReal_neg, ← integral_complex_ofReal, smul_eq_mul, Complex.ofReal_mul] at h1
  simpa only [Complex.real_smul] using h1

namespace State

variable (s : State mol n) {E : ℝ}

/-- The values for all spins as one vector. -/
def spinor (x : Config n) : EuclideanSpace ℂ (Spins n) := WithLp.toLp 2 fun σ => s.ψ σ x

/-- The gradient of the vector of the values. -/
def spinorGradient (q : Fin n × Fin 3) (x : Config n) : EuclideanSpace ℂ (Spins n) :=
  WithLp.toLp 2 fun σ => s.grad σ q x

/-- The length `(∑_σ |ψ_σ|²)^(1/2)`. -/
def length (x : Config n) : ℝ := ‖s.spinor x‖

lemma length_nonneg (x : Config n) : 0 ≤ s.length x := norm_nonneg _

lemma length_sq (x : Config n) : s.length x ^ 2 = s.totalDensity x :=
  EuclideanSpace.norm_sq_eq _

/-- The gradient of the length. -/
def lengthGradient (q : Fin n × Fin 3) (x : Config n) : ℝ :=
  ‖s.spinor x‖⁻¹ * ⟪s.spinor x, s.spinorGradient q x⟫_ℝ

lemma hasH1Gradient_spinor : HasH1Gradient s.spinor s.spinorGradient := by
  refine ⟨MemLp.of_eval_piLp fun σ => (s.hasH1Gradient σ).memLp,
    fun q => MemLp.of_eval_piLp fun σ => (s.hasH1Gradient σ).memLp_gradient q, fun η hη q => ?_⟩
  ext σ
  have h1 := (s.hasH1Gradient σ).weak η hη q
  rw [PiLp.neg_apply, eval_integral_piLp, eval_integral_piLp]
  · exact h1
  · exact fun σ => L2Limit.integrable_smul hη.memLp ((s.hasH1Gradient σ).memLp_gradient q)
  · exact fun σ => L2Limit.integrable_smul (hη.partialDeriv q).memLp (s.hasH1Gradient σ).memLp

lemma hasH1Gradient_length : HasH1Gradient s.length s.lengthGradient := s.hasH1Gradient_spinor.norm

lemma lengthGradient_sq_le (q : Fin n × Fin 3) (x : Config n) :
    s.lengthGradient q x ^ 2 ≤ ∑ σ, ‖s.grad σ q x‖ ^ 2 := by
  have h1 : |s.lengthGradient q x| ≤ ‖s.spinorGradient q x‖ := by
    rw [lengthGradient, abs_mul, abs_inv, abs_norm]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (EuclideanSpace.norm_sq_eq _)

lemma length_permute (π : Equiv.Perm (Fin n)) : ∀ᵐ x, s.length (permute π x) = s.length x := by
  filter_upwards [s.antisymmetric.sum_norm_sq_permute π] with x hx
  change s.totalDensity (permute π x) = s.totalDensity x at hx
  rw [← s.length_sq, ← s.length_sq] at hx
  exact (sq_eq_sq₀ (s.length_nonneg _) (s.length_nonneg _)).1 hx

/-- **The equation for the length.** -/
theorem length_equation (hE : (E : EReal) ≤ groundEnergy mol n) (hs : s.excess E = 0)
    {χ : Spins n → ℝ} (hχ : ∀ (π : Equiv.Perm (Fin n)) τ,
      χ (τ ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * χ τ) {τ₀ : Spins n} (hτ₀ : χ τ₀ ≠ 0)
    {η : Config n → ℝ} (hη : IsTest η) :
    (Integrable fun x => (mol.hamiltonian η x - E * η x) * s.length x) ∧
      ∫ x, (mol.hamiltonian η x - E * η x) * s.length x = 0 := by
  have hw := s.hasH1Gradient_length
  have h1 : ∀ τ, HasH1Gradient (fun x => χ τ • (s.length x : ℂ))
      fun q x => χ τ • (s.lengthGradient q x : ℂ) := fun τ => hw.ofReal.const_smul (χ τ)
  let t : State mol n := of _ _ h1 fun π τ => by
    filter_upwards [s.length_permute π] with x hx
    rw [hx, hχ]
    simp only [Complex.real_smul]
    push_cast
    ring
  -- the energy of `t` is not larger
  have h2 : ∀ τ, energyForm mol (t.ψ τ) (t.grad τ) ≤ χ τ ^ 2 * s.energy := fun τ => by
    have i1 : ∀ σ, Integrable fun x => 1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 +
        mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2 := fun σ =>
      (s.hasH1Gradient σ).integrable_kinetic.add ((s.hasH1Gradient σ).integrable_coulomb mol)
    have h3 : χ τ ^ 2 * s.energy = ∫ x, χ τ ^ 2 * ∑ σ, (1 / 2 * ∑ q, ‖s.grad σ q x‖ ^ 2 +
        mol.coulombEnergy x * ‖s.ψ σ x‖ ^ 2) := by
      rw [integral_const_mul, integral_finsetSum _ fun σ _ => i1 σ]
      rfl
    rw [h3]
    refine integral_mono ((h1 τ).integrable_kinetic.add ((h1 τ).integrable_coulomb mol))
      ((integrable_finsetSum _ fun σ _ => i1 σ).const_mul _) fun x => ?_
    change 1 / 2 * ∑ q, ‖χ τ • (s.lengthGradient q x : ℂ)‖ ^ 2 +
      mol.coulombEnergy x * ‖χ τ • (s.length x : ℂ)‖ ^ 2 ≤ _
    simp only [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, s.length_sq,
      totalDensity, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h4 : ∑ q, s.lengthGradient q x ^ 2 ≤ ∑ σ, ∑ q, ‖s.grad σ q x‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun q _ => s.lengthGradient_sq_le q x
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (χ τ))
    linarith
  have h3 : ∀ τ, ∫ x, ‖t.ψ τ x‖ ^ 2 = χ τ ^ 2 * s.normSq := fun τ => by
    rw [normSq_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [t, of, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, s.length_sq]
  have h4 : t.excess E = 0 := by
    refine le_antisymm ?_ (t.excess_nonneg hE)
    have h5 : t.excess E ≤ ∑ τ, χ τ ^ 2 * s.excess E := by
      rw [excess, energy_eq, normSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun τ _ => ?_
      rw [h3, excess, mul_sub]
      linarith [h2 τ]
    simpa [hs] using h5
  -- the equation for one spin
  have h5 := t.equation hE h4 τ₀ hη
  have i1 := (hw.ofReal.integral_hamiltonian mol E hη).1
  have h6 : ∀ x, (mol.hamiltonian η x - E * η x) • (s.length x : ℂ) =
      (((mol.hamiltonian η x - E * η x) * s.length x : ℝ) : ℂ) := fun x => by
    rw [Complex.real_smul, Complex.ofReal_mul]
  have h7 : ∀ x, (mol.hamiltonian η x - E * η x) • t.ψ τ₀ x =
      χ τ₀ • (mol.hamiltonian η x - E * η x) • (s.length x : ℂ) := fun x => smul_comm _ _ _
  simp only [h7, integral_smul, h6, integral_complex_ofReal, smul_eq_zero, hτ₀, false_or,
    Complex.ofReal_eq_zero] at h5
  refine ⟨?_, h5⟩
  simp only [h6] at i1
  exact i1.re

end State

end MolecularGround
