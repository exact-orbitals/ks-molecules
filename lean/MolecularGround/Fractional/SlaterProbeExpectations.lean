module

public import MolecularGround.Fractional.SlaterProbes

/-!
# One-particle expectations in Slater determinants

Pairing two alternants with one modified slot leaves all spectator slots
orthonormal. This works for a rank-one probe and for a pair of derivatives.
-/

open MeasureTheory Equiv
open scoped ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {u : R3 → ℂ}

namespace SlaterFamily

variable (F : SlaterFamily n) (G H : Fin n → Fin 2 → R3 → ℂ)

def slotTerm (j : Fin n) (π : Perm (Fin n)) (σ : Spins n) (x : Config n) : ℂ :=
  ∏ i, (if i = j then G else F.orbital) (π i) (σ i) (pos x i)

def slotWave (j : Fin n) (σ : Spins n) (x : Config n) : ℂ :=
  ∑ π, coeff π * F.slotTerm G j π σ x

lemma memLp_slotTerm (hG : ∀ i s, MemLp (G i s) 2 volume)
    (j : Fin n) (π : Perm (Fin n)) (σ : Spins n) :
    MemLp (F.slotTerm G j π σ) 2 volume := by
  refine memLp_pos_prod (f := fun i => (if i = j then G else F.orbital) (π i) (σ i)) fun i => ?_
  split <;> [exact hG _ _; exact F.memLp _ _]

private lemma mismatch {π τ : Perm (Fin n)} (h : π ≠ τ) (j : Fin n) :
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

def rowPair (i : Fin n) : ℂ := ∑ s, ∫ y, inner ℂ (G i s y) (H i s y)

lemma slotTerm_pair (j : Fin n) (π τ : Perm (Fin n)) :
    (∑ σ, ∫ x, inner ℂ (F.slotTerm G j π σ x) (F.slotTerm H j τ σ x)) =
      if π = τ then rowPair G H (π j) else 0 := by
  let b (i : Fin n) (s : Fin 2) (y : R3) := inner ℂ
    ((if i = j then G else F.orbital) (π i) s y)
    ((if i = j then H else F.orbital) (τ i) s y)
  have hb (σ : Spins n) (x : Config n) :
      inner ℂ (F.slotTerm G j π σ x) (F.slotTerm H j τ σ x) = ∏ i, b i (σ i) (pos x i) := by
    simp only [slotTerm, b, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  have hs (i : Fin n) (hi : i ≠ j) :
      (∑ s, ∫ y, b i s y) = if π i = τ i then 1 else 0 := by
    simpa [b, hi] using F.orthonormal (π i) (τ i)
  simp_rw [hb]
  rw [sum_integral_spin_prod b]
  split
  · subst τ
    rw [Fintype.prod_eq_single j (fun i hi => by simp [hs i hi])]
    simp only [b, rowPair, ↓reduceIte]
  · rename_i h
    obtain ⟨i, hi, hne⟩ := mismatch h j
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hs i hi, ite_eq_right hne])

lemma slotWave_pair (hG : ∀ i s, MemLp (G i s) 2 volume)
    (hH : ∀ i s, MemLp (H i s) 2 volume) (j : Fin n) :
    (∑ σ, ∫ x, inner ℂ (F.slotWave G j σ x) (F.slotWave H j σ x)) =
      ∑ π : Perm (Fin n), (n.factorial : ℂ)⁻¹ * rowPair G H (π j) := by
  let b (π τ : Perm (Fin n)) (σ : Spins n) (x : Config n) :=
    (coeff τ * conj (coeff π)) * inner ℂ (F.slotTerm G j π σ x) (F.slotTerm H j τ σ x)
  have hb (π τ σ) : Integrable (b π τ σ) := by
    have hp := F.memLp_slotTerm G hG j π σ
    have ht := F.memLp_slotTerm H hH j τ σ
    refine Integrable.const_mul ?_ _
    refine (L2.integrable_inner (𝕜 := ℂ) (hp.toLp _) (ht.toLp _)).congr ?_
    filter_upwards [hp.coeFn_toLp, ht.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have h (σ : Spins n) (x : Config n) :
      inner ℂ (F.slotWave G j σ x) (F.slotWave H j σ x) = ∑ π, ∑ τ, b π τ σ x := by
    unfold slotWave
    rw [sum_inner]
    simp_rw [inner_sum]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [b, RCLike.inner_apply, map_mul]
    ring
  have hσ (σ : Spins n) :
      (∫ x, inner ℂ (F.slotWave G j σ x) (F.slotWave H j σ x)) =
        ∑ π, ∑ τ, ∫ x, b π τ σ x := by
    simp_rw [h]
    rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun τ _ => hb π τ σ]
    exact Finset.sum_congr rfl fun π _ => integral_finsetSum _ fun τ _ => hb π τ σ
  simp_rw [hσ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  simp only [b, integral_const_mul, ← Finset.mul_sum, slotTerm_pair]
  rw [Fintype.sum_eq_single π]
  · simp [coeff_mul_conj]
  · intro τ ht
    simp [Ne.symm ht]

lemma sum_slotWave_pair (hG : ∀ i s, MemLp (G i s) 2 volume)
    (hH : ∀ i s, MemLp (H i s) 2 volume) :
    (∑ j, ∑ σ, ∫ x, inner ℂ (F.slotWave G j σ x) (F.slotWave H j σ x)) =
      ∑ i, rowPair G H i := by
  simp_rw [F.slotWave_pair G H hG hH]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun π : Perm (Fin n) => Equiv.sum_comp π (rowPair G H)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

def probeRows (u : R3 → ℂ) (i : Fin n) (s : Fin 2) (z : R3) :=
  u z * ∫ y, inner ℂ (u y) (F.orbital i s y)

lemma probe_slotWave (hu : MemLp u 2 volume) (j : Fin n) (σ : Spins n) (x : Config n) :
    rankOneSlot u j (F.wave σ) x = F.slotWave (F.probeRows u) j σ x := by
  rw [F.rankOne_wave hu]
  refine Finset.sum_congr rfl fun π _ => congrArg (coeff π * ·) ?_
  rw [F.rankOne_term]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i = j <;> simp [probed, probeRows, hi]

lemma probe_pair (u : R3 → ℂ) (i : Fin n) :
    rowPair F.orbital (F.probeRows u) i =
      Complex.ofReal (∑ s, ‖∫ y, inner ℂ (u y) (F.orbital i s y)‖ ^ 2) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let v := F.orbital i s
  have h : (∫ z, inner ℂ (v z) (u z)) = conj (∫ y, inner ℂ (u y) (v y)) := by
    rw [← integral_conj]
    simp only [inner_conj_symm]
  change (∫ z, inner ℂ (v z) (u z * ∫ y, inner ℂ (u y) (v y))) =
    Complex.ofReal (‖∫ y, inner ℂ (u y) (v y)‖ ^ 2)
  simp_rw [show ∀ z (a : ℂ), inner ℂ (v z) (u z * a) = a * inner ℂ (v z) (u z) from
    fun z a => by rw [RCLike.inner_apply, RCLike.inner_apply]; ring]
  rw [integral_const_mul, h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma rankOne_expectation (hu : MemLp u 2 volume) (j : Fin n) :
    (∑ σ, ∫ x, inner ℂ (F.wave σ x) (rankOneSlot u j (F.wave σ) x)) =
      ∑ π : Perm (Fin n), (n.factorial : ℂ)⁻¹ *
        Complex.ofReal (∑ s, ‖∫ y, inner ℂ (u y) (F.orbital (π j) s y)‖ ^ 2) := by
  have hw (σ : Spins n) (x : Config n) : F.wave σ x = F.slotWave F.orbital j σ x := by
    simp only [slotWave, slotTerm, ite_self, wave_eq_sum, term]
  simp_rw [F.probe_slotWave hu, hw, F.slotWave_pair _ _ F.memLp
    (fun i s => show MemLp (F.probeRows u i s) 2 volume from hu.mul_const _), F.probe_pair]

end SlaterFamily

def sectorProbe (u : R3 → ℂ) (ψ : Spins n → Config n → ℂ) : ℂ :=
  ∑ j, ∑ σ, ∫ x, inner ℂ (ψ σ x) (rankOneSlot u j (ψ σ) x)

lemma SlaterFamily.sectorProbe_wave (F : SlaterFamily n) (hu : MemLp u 2 volume) :
    sectorProbe u F.wave =
      Complex.ofReal (∑ i, ∑ s, ‖∫ y, inner ℂ (u y) (F.orbital i s y)‖ ^ 2) := by
  have hw (j : Fin n) (σ : Spins n) (x : Config n) :
      F.wave σ x = F.slotWave F.orbital j σ x := by
    simp only [SlaterFamily.slotWave, SlaterFamily.slotTerm, ite_self, F.wave_eq_sum, SlaterFamily.term]
  unfold sectorProbe
  simp_rw [F.probe_slotWave hu]
  refine Eq.trans ?_ ((F.sum_slotWave_pair _ (F.probeRows u) F.memLp
    (fun _ _ => hu.mul_const _)).trans ?_)
  · exact Finset.sum_congr rfl fun j _ => by simp_rw [hw j]
  · rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => F.probe_pair u i

/-- Spin-summed spatial rank-one expectation, accumulated over number sectors. -/
def FockEnsemble.rankOneExpectation (Γ : FockEnsemble) (u : R3 → ℂ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' m, ENNReal.ofReal (sectorProbe u ((Γ.vector k).wave m)).re

variable {N : ℝ} {Y : DensityMatrix ℂ N}

lemma SlaterFamily.sectorProbe_ofOccupied (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0) (hu : MemLp u 2 volume) :
    sectorProbe u (ofOccupied Y l h).wave =
      Complex.ofReal (∑ i, ‖∫ y, inner ℂ (u y) (Y.orbital (l i).1 y)‖ ^ 2) := by
  rw [sectorProbe_wave _ hu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (l i).2]
  · simp [ofOccupied]
  · intro s hs
    simp [ofOccupied, hs]

theorem SlaterLaw.rankOneExpectation (L : SlaterLaw Y) (hu : MemLp u 2 volume) :
    L.ensemble.rankOneExpectation u =
      ∑' i, ENNReal.ofReal (Y.occupation i) *
        ENNReal.ofReal (‖∫ y, inner ℂ (u y) (Y.orbital i y)‖ ^ 2) := by
  rw [← L.sum_labels (fun i => ENNReal.ofReal (‖∫ y, inner ℂ (u y) (Y.orbital i y)‖ ^ 2))]
  unfold FockEnsemble.rankOneExpectation
  refine tsum_congr fun k => ?_
  rw [L.weight]
  by_cases hk : L.p k = 0
  · simp [hk]
  rw [L.vector_eq k hk, tsum_eq_single (L.S k).card]
  · simp only [SlaterFamily.vector, SlaterFamily.singleWave, dite_true]
    unfold family
    rw [SlaterFamily.sectorProbe_ofOccupied _ _ hu, Complex.ofReal_re,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact congrArg (ENNReal.ofReal (L.p k) * ·) (L.labels_sum k
      (fun a => ENNReal.ofReal (‖∫ y, inner ℂ (u y) (Y.orbital a.1 y)‖ ^ 2)))
  · intro m hm
    simp [SlaterFamily.vector, SlaterFamily.singleWave, Ne.symm hm, sectorProbe]

end MolecularGround.Fractional
