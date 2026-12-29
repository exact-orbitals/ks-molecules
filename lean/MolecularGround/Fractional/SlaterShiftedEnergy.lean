module

public import MolecularGround.Fractional.SlaterCoreApproximation
public import MolecularGround.Fractional.FractionalShiftedTrace

/-!
# Shifted energy of the normal Slater ensemble

An explicit sector witness gives the upper inequality directly.
Equality follows when the sector value is unique.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {v : R3 → ℝ} {s : ℝ}

/-- Uniqueness is needed only at normalized antisymmetric vectors. -/
def UniqueSectorValues (v : R3 → ℝ) (s : ℝ) : Prop :=
  ∀ {n : ℕ} {ψ : Spins n → Config n → ℂ}, (∀ σ, MemLp (ψ σ) 2 volume) →
    IsAntisymmetric ψ → sectorNormSq ψ = 1 → ∀ {a b : ℝ},
      HasClosedNoninteractingSectorValue v s ψ a →
      HasClosedNoninteractingSectorValue v s ψ b → a = b

lemma HasClosedNoninteractingSectorValue.shiftedEnergy_le
    {ψ : Spins n → Config n → ℂ} {a : ℝ} (h : HasClosedNoninteractingSectorValue v s ψ a) :
    noninteractingSectorShiftedEnergy v s ψ ≤ ENNReal.ofReal a :=
  iInf_le _ (⟨a,h⟩ : {t : ℝ // HasClosedNoninteractingSectorValue v s ψ t})

@[simp] lemma noninteractingSectorShiftedEnergy_zero (v : R3 → ℝ) (s : ℝ) (n : ℕ) :
    noninteractingSectorShiftedEnergy v s (0 : Spins n → Config n → ℂ) = 0 := by
  have h : HasClosedNoninteractingSectorValue v s (0 : Spins n → Config n → ℂ) 0 := by
    refine ⟨fun _ => 0, fun _ => ⟨fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩,
      fun _ _ => ae_of_all _ fun x => by simp⟩, ?_, fun _ => ?_, ?_⟩ <;>
      simp [noninteractingSectorCore, partialDeriv]
  exact le_antisymm (h.shiftedEnergy_le.trans_eq ENNReal.ofReal_zero) bot_le

lemma SlaterFamily.shiftedEnergy_eq (F : SlaterFamily n) {a : ℝ}
    (h : HasClosedNoninteractingSectorValue v s F.wave a) (hu : UniqueSectorValues v s) :
    noninteractingSectorShiftedEnergy v s F.wave = ENNReal.ofReal a := by
  refine le_antisymm h.shiftedEnergy_le (le_iInf fun b => ?_)
  rw [hu F.memLp_wave F.antisymmetric F.normalized h b.property]

variable {N : ℝ} {Y : DensityMatrix ℂ N} {e : ℕ → ℝ}

lemma SlaterFamily.shiftedEnergy_ofOccupied (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i))
    (hv : InClosableClass ℝ v) (hu : UniqueSectorValues v s) :
    noninteractingSectorShiftedEnergy v s (ofOccupied Y l h).wave =
      ENNReal.ofReal (∑ i, (e (l i).1 + s)) :=
  shiftedEnergy_eq _ (closedValue_ofOccupied l h he hv s) hu

namespace SlaterLaw

variable (L : SlaterLaw Y)

lemma energy_atom (v : R3 → ℝ) (s : ℝ) (k : ℕ) (hk : L.p k ≠ 0) :
    (∑' m, noninteractingSectorShiftedEnergy v s ((L.ensemble.vector k).wave m)) =
      noninteractingSectorShiftedEnergy v s (L.family k hk).wave := by
  rw [L.vector_eq k hk, tsum_eq_single (L.S k).card]
  · simp only [SlaterFamily.vector, SlaterFamily.singleWave, dite_true]
  · intro m hm
    simp [SlaterFamily.vector, SlaterFamily.singleWave, Ne.symm hm]

lemma shifted_label_sum (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i)) :
    (∑' k, ENNReal.ofReal (L.p k) *
      ∑ a ∈ L.S k, ENNReal.ofReal (e a.1 + s)) = Y.shiftedEnergy v s := by
  rw [L.sum_labels (fun i => ENNReal.ofReal (e i + s)),
    (Y.shiftedEnergy_eq_sum_of_values hs (fun _ hf => closedFormValue_unique_complex hv hf) he).2]
  exact tsum_congr fun i => (ENNReal.ofReal_mul (Y.occupation_nonneg i)).symm

lemma closed_atom (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i))
    (k : ℕ) (hk : L.p k ≠ 0) :
    ∃ a, HasClosedNoninteractingSectorValue v s (L.family k hk).wave a ∧
      ENNReal.ofReal a = ∑ b ∈ L.S k, ENNReal.ofReal (e b.1 + s) := by
  refine ⟨_, SlaterFamily.closedValue_ofOccupied _ (L.occupied k hk) he
    ((inClosableClass_complex_iff_real v).mp hv) s, ?_⟩
  have hn (i) : 0 ≤ e (L.labels k i).1 + s := by
    have h := L.occupied k hk i
    have hl := hs.nonneg_value (Y.memLp _ h) (he _ h)
    rwa [Y.integral_norm_sq_orbital h, mul_one] at hl
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i)]
  exact L.labels_sum k (fun b => ENNReal.ofReal (e b.1 + s))

theorem shiftedEnergy_le (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s) :
    L.ensemble.noninteractingShiftedEnergy v s ≤ Y.shiftedEnergy v s := by
  by_cases ht : Y.shiftedEnergy v s = ∞
  · rw [ht]
    exact le_top
  obtain ⟨e, he, -⟩ := Y.hasEnergy_of_shiftedEnergy_ne_top hs
    (fun _ hf => closedFormValue_unique_complex hv hf) ht
  rw [← L.shifted_label_sum hv hs he]
  unfold FockEnsemble.noninteractingShiftedEnergy
  refine tsum_le_tsum fun k => ?_
  rw [L.weight]
  by_cases hk : L.p k = 0
  · simp [hk]
  obtain ⟨a, ha, heq⟩ := L.closed_atom hv hs he k hk
  rw [L.energy_atom v s k hk, ← heq]
  exact mul_le_mul_right ha.shiftedEnergy_le _

/-- Equality also covers a divergent shifted trace if every occupied orbital
has a finite closed form value. -/
theorem shiftedEnergy_eq_of_values (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hu : UniqueSectorValues v s)
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i)) :
    L.ensemble.noninteractingShiftedEnergy v s = Y.shiftedEnergy v s := by
  rw [← L.shifted_label_sum hv hs he]
  unfold FockEnsemble.noninteractingShiftedEnergy
  refine tsum_congr fun k => ?_
  rw [L.weight]
  by_cases hk : L.p k = 0
  · simp [hk]
  obtain ⟨a, ha, heq⟩ := L.closed_atom hv hs he k hk
  rw [L.energy_atom v s k hk, (L.family k hk).shiftedEnergy_eq ha hu, heq]

theorem shiftedEnergy_eq (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hu : UniqueSectorValues v s) (ht : Y.shiftedEnergy v s ≠ ∞) :
    L.ensemble.noninteractingShiftedEnergy v s = Y.shiftedEnergy v s := by
  obtain ⟨e, he, -⟩ := Y.hasEnergy_of_shiftedEnergy_ne_top hs
    (fun _ hf => closedFormValue_unique_complex hv hf) ht
  exact L.shiftedEnergy_eq_of_values hv hs hu he

theorem shiftedEnergy_of_hasEnergy (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hu : UniqueSectorValues v s) {E : ℝ} (hE : Y.HasEnergy v E) :
    L.ensemble.noninteractingShiftedEnergy v s = ENNReal.ofReal (E + s * N) := by
  have h := ((hasEnergy_iff_shiftedEnergy_complex Y hv hs).mp hE).2
  exact (L.shiftedEnergy_eq hv hs hu (h.symm ▸ ENNReal.ofReal_ne_top)).trans h

end SlaterLaw
end MolecularGround.Fractional
