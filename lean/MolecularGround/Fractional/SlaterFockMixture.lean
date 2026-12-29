module

public import MolecularGround.Fractional.SlaterMarginals
public import MolecularGround.Fractional.CountableDeterminantMixture

/-!
# Realizing a determinant law as a normal Fock ensemble

Each positive atom gives a single normalized number component. Zero-weight
atoms use the vacuum, so their labels require no regularity assumptions.
-/

open MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {N : ℝ}

namespace SlaterLaw

theorem exists_law (Y : DensityMatrix ℂ N) : Nonempty (SlaterLaw Y) := by
  obtain ⟨S, p, hn, ht, hc, hm⟩ := Y.hasDeterminantMarginals
  exact ⟨⟨S, p, hn, ht, hc, hm⟩⟩

variable {Y : DensityMatrix ℂ N} (L : SlaterLaw Y)

lemma weight (k : ℕ) : (L.ensemble.weight k : ℝ≥0∞) = ENNReal.ofReal (L.p k) :=
  ENNReal.coe_nnreal_eq _

lemma vector_eq (k : ℕ) (hk : L.p k ≠ 0) :
    L.ensemble.vector k = (L.family k hk).vector := by
  simp [ensemble, hk]

/-- The identity holds for unbounded nonnegative row observables as well. -/
lemma sum_labels (f : ℕ → ℝ≥0∞) :
    (∑' k, ENNReal.ofReal (L.p k) * ∑ a ∈ L.S k, f a.1) =
      ∑' i, ENNReal.ofReal (Y.occupation i) * f i := by
  let b (k : ℕ) (a : ℕ × Fin 2) := if a ∈ L.S k then L.p k else 0
  have hb (k : ℕ) : ENNReal.ofReal (L.p k) * ∑ a ∈ L.S k, f a.1 =
      ∑' a, ENNReal.ofReal (b k a) * f a.1 := by
    rw [tsum_eq_sum (s := L.S k) (fun a ha => by simp [b, ha]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a ha => by simp [b, ha]
  have hm (a : ℕ × Fin 2) : (∑' k, ENNReal.ofReal (b k a)) =
      ENNReal.ofReal (Y.occupation a.1 / 2) := by
    have h : HasSum (fun k => b k a) (Y.occupation a.1 / 2) := L.marginal a.1 a.2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
      unfold b
      split <;> [exact L.nonneg k; exact le_rfl]) h.summable, h.tsum_eq]
  simp_rw [hb]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, hm]
  rw [tsum_prod']
  refine tsum_congr fun i => ?_
  rw [tsum_fintype, Fin.sum_univ_two, ← add_mul, ← ENNReal.ofReal_add
    (div_nonneg (Y.occupation_nonneg i) zero_le_two) (div_nonneg (Y.occupation_nonneg i) zero_le_two), add_halves]

lemma hasMean : L.ensemble.HasMean N := by
  refine ⟨Y.trace.nonneg Y.occupation_nonneg, ?_⟩
  unfold FockEnsemble.blockWeight
  simp_rw [← ENNReal.tsum_mul_left, L.weight]
  rw [tsum_comm]
  refine Eq.trans ?_ ((L.sum_labels (fun _ => 1)).trans ?_)
  · refine tsum_congr fun k => ?_
    by_cases hk : L.p k = 0
    · simp [hk]
    rw [L.vector_eq k hk]
    simp only [SlaterFamily.vector, SlaterFamily.singleWave_norm]
    rw [tsum_eq_single (L.S k).card]
    · simp [mul_comm]
    · intro m hm
      simp [hm]
  · simp only [mul_one, ← ENNReal.ofReal_tsum_of_nonneg Y.occupation_nonneg Y.trace.summable,
      Y.trace.tsum_eq]

lemma particlesIn {A : Set R3} (hA : MeasurableSet A) :
    L.ensemble.particlesIn A =
      ∑' i, ENNReal.ofReal (Y.occupation i) * ENNReal.ofReal (∫ y in A, ‖Y.orbital i y‖ ^ 2) := by
  rw [← L.sum_labels (fun i => ENNReal.ofReal (∫ y in A, ‖Y.orbital i y‖ ^ 2))]
  unfold FockEnsemble.particlesIn
  refine tsum_congr fun k => ?_
  rw [L.weight]
  by_cases hk : L.p k = 0
  · simp [hk]
  rw [L.vector_eq k hk, tsum_eq_single (L.S k).card]
  · simp only [SlaterFamily.vector, SlaterFamily.singleWave, dite_true]
    unfold family
    rw [SlaterFamily.region_count_ofOccupied _ _ _ hA,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _)]
    exact congrArg (ENNReal.ofReal (L.p k) * ·) (L.labels_sum k
      (fun a => ENNReal.ofReal (∫ y in A, ‖Y.orbital a.1 y‖ ^ 2)))
  · intro m hm
    simp [SlaterFamily.vector, SlaterFamily.singleWave, Ne.symm hm]

lemma hasDensity {ρ : R3 → ℝ} (hρ : Y.HasDensity ρ) : L.ensemble.HasDensity ρ := by
  let f := fun i x => Y.occupation i * ‖Y.orbital i x‖ ^ 2
  have hf (i : ℕ) : Integrable (f i) := by
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · exact ((Y.memLp i hi).integrable_norm_pow two_ne_zero).const_mul _
  have hfI (i : ℕ) : (∫ x, ‖f i x‖) = Y.occupation i := by
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · simp [f, Real.norm_of_nonneg (mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)),
        integral_const_mul, Y.integral_norm_sq_orbital hi]
  obtain ⟨σ, hσ, hs, hset⟩ := exists_integrable_hasSum hf
    (by simpa only [hfI] using Y.trace.summable)
  have he : σ =ᵐ[volume] ρ := by
    filter_upwards [hs, hρ] with x hx hy
    exact hx.unique hy
  refine ⟨hσ.congr he, ?_, fun A hA => ?_⟩
  · filter_upwards [hρ] with x hx
    exact hx.nonneg (fun i => mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _))
  · rw [L.particlesIn hA, ← integral_congr_ae (ae_restrict_of_ae he), ← (hset A).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x =>
        mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)) (hset A).summable]
    exact tsum_congr fun i => by rw [integral_const_mul,
      ENNReal.ofReal_mul (Y.occupation_nonneg i)]

end SlaterLaw

theorem DensityMatrix.exists_slaterEnsemble (Y : DensityMatrix ℂ N) {ρ : R3 → ℝ}
    (hρ : Y.HasDensity ρ) :
    ∃ L : SlaterLaw Y, L.ensemble.HasMean N ∧ L.ensemble.HasDensity ρ := by
  obtain ⟨L⟩ := SlaterLaw.exists_law Y
  exact ⟨L, L.hasMean, L.hasDensity hρ⟩

end MolecularGround.Fractional
