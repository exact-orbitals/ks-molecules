module

public import MolecularGround.Fractional.SlaterFockMixture

/-!
# Spatial rank-one probes of Slater waves

The probe acts on the position of one electron and leaves its spin unchanged.
No derivative or form-domain hypotheses are used.
-/

open MeasureTheory Equiv

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {u : R3 → ℂ}

lemma pos_replacePos (x : Config n) (j : Fin n) (y : R3) (i : Fin n) :
    pos (replacePos x j y) i = if i = j then y else pos x i := by
  by_cases h : i = j <;> ext a <;> simp [replacePos, pos, h]

/-- The action of the spatial operator `|u⟩⟨u|` in slot `j`. -/
def rankOneSlot (u : R3 → ℂ) (j : Fin n) (ψ : Config n → ℂ) (x : Config n) : ℂ :=
  u (pos x j) * ∫ y, inner ℂ (u y) (ψ (replacePos x j y))

namespace SlaterFamily

variable (F : SlaterFamily n)

private def rest (π : Perm (Fin n)) (σ : Spins n) (x : Config n) (j : Fin n) :=
  ∏ i ∈ Finset.univ.erase j, F.orbital (π i) (σ i) (pos x i)

private lemma term_replace (π : Perm (Fin n)) (σ : Spins n) (x : Config n) (j : Fin n) (y : R3) :
    F.term π σ (replacePos x j y) = F.orbital (π j) (σ j) y * F.rest π σ x j := by
  unfold term rest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), pos_replacePos, ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [pos_replacePos, ite_eq_right (Finset.mem_erase.mp hi).1]

def probed (u : R3 → ℂ) (j : Fin n) (τ : Perm (Fin n)) (i : Fin n) (s : Fin 2) (z : R3) :=
  if i = j then u z * ∫ y, inner ℂ (u y) (F.orbital (τ i) s y) else F.orbital (τ i) s z

lemma rankOne_term (u : R3 → ℂ) (j : Fin n) (τ : Perm (Fin n)) (σ : Spins n)
    (x : Config n) :
    rankOneSlot u j (F.term τ σ) x = ∏ i, F.probed u j τ i (σ i) (pos x i) := by
  unfold rankOneSlot
  simp_rw [term_replace, RCLike.inner_apply, mul_right_comm (F.orbital (τ j) (σ j) _)
    (F.rest τ σ x j), integral_mul_const]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [probed, ↓reduceIte, RCLike.inner_apply, ← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.mem_erase.mp hi).1).symm

lemma memLp_rankOne_term (hu : MemLp u 2 volume) (j : Fin n) (τ : Perm (Fin n)) (σ : Spins n) :
    MemLp (rankOneSlot u j (F.term τ σ)) 2 volume := by
  rw [show rankOneSlot u j (F.term τ σ) = _ from funext (F.rankOne_term u j τ σ)]
  refine memLp_pos_prod (f := fun i => F.probed u j τ i (σ i)) fun i => ?_
  unfold probed
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    exact hu.mul_const _
  · simpa [h] using F.memLp (τ i) (σ i)

lemma rankOne_wave (hu : MemLp u 2 volume) (j : Fin n) (σ : Spins n) (x : Config n) :
    rankOneSlot u j (F.wave σ) x = ∑ τ, coeff τ * rankOneSlot u j (F.term τ σ) x := by
  unfold rankOneSlot
  simp_rw [wave_eq_sum, inner_sum]
  have hi (τ : Perm (Fin n)) : Integrable fun y =>
      inner ℂ (u y) (coeff τ * F.term τ σ (replacePos x j y)) := by
    simp_rw [term_replace]
    have hg := ((F.memLp (τ j) (σ j)).mul_const (F.rest τ σ x j)).const_mul (coeff τ)
    refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (hg.toLp _)).congr ?_
    filter_upwards [hu.coeFn_toLp, hg.coeFn_toLp] with y hy hy'
    rw [hy, hy']
  rw [integral_finsetSum _ fun τ _ => hi τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [RCLike.inner_apply, mul_assoc (coeff τ), integral_const_mul (coeff τ)]
  ring

lemma memLp_rankOne_wave (hu : MemLp u 2 volume) (j : Fin n) (σ : Spins n) :
    MemLp (rankOneSlot u j (F.wave σ)) 2 volume := by
  rw [show rankOneSlot u j (F.wave σ) = _ from funext (F.rankOne_wave hu j σ)]
  exact memLp_finsetSum _ fun τ _ => (F.memLp_rankOne_term hu j τ σ).const_mul _

end SlaterFamily
end MolecularGround.Fractional
