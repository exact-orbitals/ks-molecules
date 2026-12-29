module

public import MolecularGround.Fractional.SlaterNormalization

/-!
# Regional particle counts in a Slater determinant

One tested coordinate leaves all other factors paired by spin-orbital
orthogonality. Summing over the tested coordinate then counts each row once.
-/

open MeasureTheory Equiv

@[expose] public noncomputable section

namespace MolecularGround.Fractional.SlaterFamily

variable {n : ℕ} (F : SlaterFamily n) {A : Set R3}

def regionMass (A : Set R3) (i : Fin n) : ℝ :=
  ∑ s, ∫ y in A, ‖F.orbital i s y‖ ^ 2

private lemma spectator {π τ : Perm (Fin n)} (h : π ≠ τ) (j : Fin n) :
    ∃ i, i ≠ j ∧ π i ≠ τ i := by
  by_contra! h'
  apply h
  apply Equiv.ext
  intro i
  by_cases hi : i = j
  · subst i
    obtain ⟨k, hk⟩ := π.surjective (τ j)
    by_cases hk' : k = j
    · rwa [hk'] at hk
    · exact (hk' (τ.injective ((h' k hk').symm.trans hk))).elim
  · exact h' i hi

lemma integrable_region_term (hA : MeasurableSet A) (j : Fin n)
    (π τ : Perm (Fin n)) (σ : Spins n) :
    Integrable fun x => Complex.ofReal (A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
      inner ℂ (F.term π σ x) (F.term τ σ x) := by
  refine ((F.integrable_inner_term π τ σ).indicator
    ((continuous_pos j).measurable hA)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : pos x j ∈ A <;> simp [Set.indicator, hx]

/-- A single measured slot kills all off-diagonal terms of the alternant. -/
lemma one_slot (hA : MeasurableSet A) (j : Fin n) (π τ : Perm (Fin n)) :
    (∑ σ, ∫ x, Complex.ofReal (A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
      inner ℂ (F.term π σ x) (F.term τ σ x)) =
      if π = τ then (F.regionMass A (π j) : ℂ) else 0 := by
  let b (i : Fin n) (s : Fin 2) (y : R3) :=
    (if i = j then Complex.ofReal (A.indicator (fun _ => (1 : ℝ)) y) else 1) *
      inner ℂ (F.orbital (π i) s y) (F.orbital (τ i) s y)
  have hb (σ : Spins n) (x : Config n) :
      Complex.ofReal (A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
        inner ℂ (F.term π σ x) (F.term τ σ x) = ∏ i, b i (σ i) (pos x i) := by
    simp only [b, Finset.prod_mul_distrib, inner_term, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hs (i : Fin n) (hi : i ≠ j) :
      (∑ s, ∫ y, b i s y) = if π i = τ i then 1 else 0 := by
    simpa [b, hi] using F.orthonormal (π i) (τ i)
  simp_rw [hb]
  rw [sum_integral_spin_prod b]
  split
  · subst τ
    rw [Fintype.prod_eq_single j (fun i hi => by simp [hs i hi])]
    unfold regionMass
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_complex_ofReal, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ A <;>
      simp [b, hy]
  · rename_i h
    obtain ⟨i, hi, hne⟩ := spectator h j
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hs i hi, ite_eq_right hne])

lemma region_count (hA : MeasurableSet A) :
    (∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖F.wave σ x‖ ^ 2) =
      ∑ i, F.regionMass A i := by
  apply F.expectation_of_diagonal
  · intro π τ σ
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => F.integrable_region_term hA j π τ σ
  · intro π τ
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    have hi (σ : Spins n) := integral_finsetSum Finset.univ
      (fun j _ => F.integrable_region_term hA j π τ σ)
    simp_rw [hi]
    rw [Finset.sum_comm]
    simp_rw [F.one_slot hA]
    split
    · subst τ
      simpa using Equiv.sum_comp π (fun i => (F.regionMass A i : ℂ))
    · simp

lemma region_count_ofOccupied {N : ℝ} (Y : DensityMatrix ℂ N) (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0) (hA : MeasurableSet A) :
    (∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
      ‖(ofOccupied Y l h).wave σ x‖ ^ 2) =
      ∑ i, ∫ y in A, ‖Y.orbital (l i).1 y‖ ^ 2 := by
  rw [region_count _ hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold regionMass
  rw [Fintype.sum_eq_single (l i).2]
  · simp [ofOccupied]
  · intro s hs
    simp [ofOccupied, hs]

end MolecularGround.Fractional.SlaterFamily
