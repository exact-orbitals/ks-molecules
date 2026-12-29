module

public import MolecularGround.Fractional.SlaterKinetic
public import MolecularGround.Fractional.NoninteractingFockForm
public import MolecularGround.Analysis.BoundedGradient

/-!
# Noninteracting energy of smooth Slater determinants

The potential only needs to be locally integrable. In particular multiplication
by the potential need not send the occupied orbitals into L².
-/

open MeasureTheory Equiv
open scoped ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional.SlaterFamily

variable {n : ℕ} (F : SlaterFamily n) {w : R3 → ℝ}

def potentialRow (w : R3 → ℝ) (i : Fin n) : ℝ :=
  ∑ s, ∫ y, w y * ‖F.orbital i s y‖ ^ 2

/-- An arbitrary scalar multiplier in one coordinate, paired between two products. -/
lemma potential_slot (w : R3 → ℝ) (j : Fin n) (π τ : Perm (Fin n)) :
    (∑ σ, ∫ x, Complex.ofReal (w (pos x j)) *
      inner ℂ (F.term π σ x) (F.term τ σ x)) =
      if π = τ then Complex.ofReal (F.potentialRow w (π j)) else 0 := by
  let G := fun i s y => Complex.ofReal (w y) * F.orbital i s y
  have h (σ : Spins n) (x : Config n) : F.slotTerm G j τ σ x =
      Complex.ofReal (w (pos x j)) * F.term τ σ x := by
    have h' (i : Fin n) : (if i = j then G else F.orbital) (τ i) (σ i) (pos x i) =
        (if i = j then Complex.ofReal (w (pos x i)) else 1) * F.orbital (τ i) (σ i) (pos x i) := by
      split <;> simp [G]
    simp only [slotTerm, h', Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte, term]
  have hi (σ : Spins n) (x : Config n) :
      Complex.ofReal (w (pos x j)) * inner ℂ (F.term π σ x) (F.term τ σ x) =
        inner ℂ (F.slotTerm F.orbital j π σ x) (F.slotTerm G j τ σ x) := by
    rw [h]
    simp only [slotTerm, ite_self, RCLike.inner_apply, term, mul_assoc]
  simp_rw [hi]
  rw [F.slotTerm_pair]
  split
  · unfold rowPair potentialRow
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [G, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul]
  · rfl

lemma potential_expectation
    (hi : ∀ j π τ σ, Integrable fun x => Complex.ofReal (w (pos x j)) *
      inner ℂ (F.term π σ x) (F.term τ σ x)) :
    (∑ σ, ∫ x, (∑ j, w (pos x j)) * ‖F.wave σ x‖ ^ 2) = ∑ i, F.potentialRow w i := by
  apply F.expectation_of_diagonal
  · intro π τ σ
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => hi j π τ σ
  · intro π τ
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    simp_rw [fun σ => integral_finsetSum Finset.univ (fun j _ => hi j π τ σ)]
    rw [Finset.sum_comm]
    simp_rw [F.potential_slot w]
    split
    · subst τ
      exact Equiv.sum_comp π (fun i => Complex.ofReal (F.potentialRow w i))
    · simp

lemma integrable_potential_term (ht : ∀ i s, IsTest (F.orbital i s))
    (hw : LocallyIntegrable w volume) (j : Fin n) (π τ : Perm (Fin n)) (σ : Spins n) :
    Integrable fun x => Complex.ofReal (w (pos x j)) *
      inner ℂ (F.term π σ x) (F.term τ σ x) := by
  let b (i : Fin n) (y : R3) :=
    (if i = j then Complex.ofReal (w y) else 1) *
      inner ℂ (F.orbital (π i) (σ i) y) (F.orbital (τ i) (σ i) y)
  have hb (i : Fin n) : Integrable (b i) := by
    let g (y : R3) := inner ℂ (F.orbital (π i) (σ i) y) (F.orbital (τ i) (σ i) y)
    have hc : Continuous g := (ht _ _).smooth.continuous.inner (ht _ _).smooth.continuous
    have hk : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact (ht (π i) (σ i)).compact fun y hy => ?_
      apply subset_tsupport
      intro h
      exact hy (by simp [g, h])
    by_cases he : i = j
    · have h := hw.integrable_smul_right_of_hasCompactSupport hc hk
      simpa only [b, he, ↓reduceIte, g, Complex.real_smul] using h
    · simpa only [b, ite_eq_right he, one_mul] using hc.integrable_of_hasCompactSupport hk
  have h := integrable_pos_prod hb
  simpa only [b, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
    F.inner_term] using h

lemma isTest_term (ht : ∀ i s, IsTest (F.orbital i s)) (π : Perm (Fin n)) (σ : Spins n) :
    IsTest (F.term π σ) := by
  constructor
  · exact contDiff_prod (f := fun i x => F.orbital (π i) (σ i) (pos x i)) fun i _ =>
      (ht _ _).smooth.comp (posL i).contDiff
  · let assemble (y : Fin n → R3) : Config n := WithLp.toLp 2 (fun p => y p.1 p.2)
    have hc : Continuous assemble := by
      unfold assemble
      fun_prop
    have hk := isCompact_univ_pi (s := fun i => tsupport (F.orbital (π i) (σ i)))
      (fun i => (ht _ _).compact)
    refine HasCompactSupport.of_support_subset_isCompact (hk.image hc) fun x hx => ?_
    refine ⟨pos x, fun i _ => subset_tsupport _ ?_, rfl⟩
    intro h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)

lemma isSectorTest (ht : ∀ i s, IsTest (F.orbital i s)) : IsSectorTest F.wave := by
  refine ⟨fun σ => ?_, F.antisymmetric⟩
  rw [show F.wave σ = _ from funext (F.wave_eq_sum σ)]
  suffices ∀ t : Finset (Perm (Fin n)), IsTest (fun x => ∑ π ∈ t, coeff π * F.term π σ x) from
    this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | @insert π t h ih =>
    simp only [Finset.sum_insert h]
    have hp := F.isTest_term ht π σ
    exact ⟨(contDiff_const.mul hp.smooth).add ih.smooth,
      (hp.compact.mul_left (f := fun _ => coeff π)).add ih.compact⟩

lemma core_kinetic (ht : ∀ i s, IsTest (F.orbital i s)) :
    (∑ σ, (1 / 2 : ℝ) * ∫ x, ∑ p, ‖partialDeriv p (F.wave σ) x‖ ^ 2) =
      ∑ i, ∑ s, (1 / 2 : ℝ) * ∫ y, ∑ a, ‖partialDeriv a (F.orbital i s) y‖ ^ 2 := by
  let D := fun a i s => partialDeriv a (F.orbital i s)
  have hD (i s) : HasH1Gradient (F.orbital i s) (fun a => D a i s) := (ht i s).hasH1Gradient
  refine Eq.trans ?_ (F.kinetic hD)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul]
  congr 1
  have he := ((F.isSectorTest ht).1 σ).hasH1Gradient.gradient_ae_eq (F.h1_wave hD σ)
    Filter.EventuallyEq.rfl
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [hx, D]

/-- The exact shifted sector form, including the empty determinant. -/
theorem sectorCore (ht : ∀ i s, IsTest (F.orbital i s)) (hw : LocallyIntegrable w volume)
    (shift : ℝ) :
    noninteractingSectorCore w shift F.wave =
      ∑ i, ∑ s, potentialForm (fun y => w y + shift) (F.orbital i s) := by
  have hi : LocallyIntegrable (fun y => w y + shift) volume := hw.add (locallyIntegrable_const _)
  unfold noninteractingSectorCore
  rw [Finset.sum_add_distrib, F.core_kinetic ht,
    F.potential_expectation (F.integrable_potential_term ht hi)]
  simp only [potentialForm, potentialRow, Finset.sum_add_distrib]

theorem hasClosedSectorValue (ht : ∀ i s, IsTest (F.orbital i s))
    (hw : LocallyIntegrable w volume) (shift : ℝ) :
    HasClosedNoninteractingSectorValue w shift F.wave
      (∑ i, ∑ s, potentialForm (fun y => w y + shift) (F.orbital i s)) := by
  refine ⟨fun _ => F.wave, fun _ => F.isSectorTest ht, ?_, fun _ => ?_, ?_⟩
  · simp [noninteractingSectorCore, partialDeriv]
  · simp
  · simp [F.sectorCore ht hw shift]

variable {N : ℝ} {Y : DensityMatrix ℂ N}

lemma isTest_ofOccupied (l : Fin n ↪ ℕ × Fin 2) (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (ht : ∀ i, IsTest (Y.orbital (l i).1)) (i : Fin n) (s : Fin 2) :
    IsTest ((ofOccupied Y l h).orbital i s) := by
  by_cases hs : s = (l i).2
  · simpa [ofOccupied, hs] using ht i
  · simp only [ofOccupied, ite_eq_right hs]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

lemma sectorCore_ofOccupied (l : Fin n ↪ ℕ × Fin 2) (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (ht : ∀ i, IsTest (Y.orbital (l i).1)) (hw : LocallyIntegrable w volume) (shift : ℝ) :
    noninteractingSectorCore w shift (ofOccupied Y l h).wave =
      ∑ i, (potentialForm w (Y.orbital (l i).1) + shift) := by
  rw [sectorCore _ (isTest_ofOccupied l h ht) hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (l i).2]
  · let f := Y.orbital (l i).1
    have hi : Integrable (fun y => w y * ‖f y‖ ^ 2) := by
      apply hw.integrable_smul_right_of_hasCompactSupport (g := fun y => ‖f y‖ ^ 2)
      · exact (ht i).smooth.continuous.norm.pow _
      · exact (ht i).compact.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
    have hm : Integrable (fun y => shift * ‖f y‖ ^ 2) :=
      ((ht i).memLp.integrable_norm_pow two_ne_zero).const_mul _
    simp only [ofOccupied, ↓reduceIte, potentialForm, add_mul]
    rw [integral_add hi hm, integral_const_mul, Y.integral_norm_sq_orbital (h i),
      mul_one, add_assoc]
  · intro s hs
    simp [ofOccupied, hs, potentialForm, partialDeriv]

theorem hasClosedSectorValue_ofOccupied (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0) (ht : ∀ i, IsTest (Y.orbital (l i).1))
    (hw : LocallyIntegrable w volume) (shift : ℝ) :
    HasClosedNoninteractingSectorValue w shift (ofOccupied Y l h).wave
      (∑ i, (potentialForm w (Y.orbital (l i).1) + shift)) := by
  rw [← sectorCore_ofOccupied l h ht hw shift, sectorCore _ (isTest_ofOccupied l h ht) hw]
  exact hasClosedSectorValue _ (isTest_ofOccupied l h ht) hw shift

end MolecularGround.Fractional.SlaterFamily
