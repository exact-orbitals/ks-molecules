module

public import MolecularGround.Fractional.SectorReducedPairing

/-!
# Trace of the spatial reduced operator

Parseval in each spatial coordinate gives the expected particle number
upon summing the diagonal of the reduced operator in any countable basis.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ SpatialL2) {n : ℕ}

omit [Countable ι] in
lemma sliceOverlap_parseval {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ∀ᵐ z, HasSum (fun i => ‖sliceOverlap (b i) j f z‖ ^ 2)
      (∫ y, ‖f (sectorSlotJoin j (y,z))‖ ^ 2) := by
  filter_upwards [ae_memLp_slice hf j] with z hz
  let v := hz.toLp _
  have he : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [integral_norm_sq_eq_norm_toLp hz, ← he]
  refine (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner v v)).congr_fun fun i => ?_
  have h : inner ℂ (b i) v = sliceOverlap (b i) j f z :=
    inner_eq_integral_of_ae (Filter.EventuallyEq.rfl) hz.coeFn_toLp
  symm
  change (inner ℂ v (b i) * inner ℂ (b i) v).re = _
  rw [← inner_conj_symm v (b i), h, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma sliceOverlap_trace {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    (∑' i, ENNReal.ofReal (∫ z, ‖sliceOverlap (b i) j f z‖ ^ 2)) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have hi (i) := (memLp_sliceOverlap (Lp.memLp (b i)) hf j).integrable_norm_pow two_ne_zero
  have h : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  have he := (measurePreserving_sectorSlotJoin j).integral_comp (sectorSlotJoin_embedding j)
    (fun x => ‖f x‖ ^ 2)
  rw [← he]
  erw [integral_prod_symm _ h]
  simp_rw [fun i => ofReal_integral_eq_lintegral_ofReal (hi i)
    (ae_of_all _ fun _ => sq_nonneg _)]
  rw [← lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal),
    ofReal_integral_eq_lintegral_ofReal h.integral_prod_right
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [sliceOverlap_parseval b hf j] with z hz
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hz.summable, hz.tsum_eq]

private lemma tsum_sum_comm_ennreal {α β : Type*} [Fintype β] (a : α → β → ℝ≥0∞) :
    (∑' i, ∑ j, a i j) = ∑ j, ∑' i, a i j := by
  exact Summable.tsum_finsetSum (fun j _ => CompleteLattice.summable)

theorem sectorProbe_trace {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    (∑' i, ENNReal.ofReal (sectorProbe (b i) ψ).re) =
      (n : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ψ) := by
  cases n with
  | zero => simp [sectorProbe]
  | succ n =>
    have hp (i : ι) (j : Fin (n+1)) (σ : Spins (n+1)) :
        0 ≤ ∫ z, ‖sliceOverlap (b i) j (ψ σ) z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    simp_rw [fun i => sectorProbe_eq_sliceOverlap (Lp.memLp (b i)) hψ, Complex.ofReal_re,
      fun i => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun σ _ => hp i j σ),
      fun i j => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun σ _ => hp i j σ)]
    rw [tsum_sum_comm_ennreal]
    simp_rw [tsum_sum_comm_ennreal (α := ι), fun σ j => sliceOverlap_trace b (hψ σ) j]
    rw [sectorNormSq, ENNReal.ofReal_sum_of_nonneg
      (fun σ _ => integral_nonneg fun _ => sq_nonneg _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

namespace FockEnsemble

variable {Γ : FockEnsemble} {N : ℝ}

theorem rankOneExpectation_trace (Γ : FockEnsemble) :
    (∑' i, Γ.rankOneExpectation (b i)) = ∑' n : ℕ, (n : ℝ≥0∞) * Γ.blockWeight n := by
  unfold rankOneExpectation blockWeight
  simp_rw [← ENNReal.tsum_mul_left]
  conv_lhs => rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_mul_left, sectorProbe_trace b ((Γ.vector k).memLp n)]
  ring

theorem reducedOperator_trace (hΓ : Γ.HasMean N) :
    HasSum (fun i => (inner ℂ (b i) (Γ.reducedOperator (b i))).re) N := by
  have he (i : ι) : (inner ℂ (b i) (Γ.reducedOperator (b i))).re =
      (Γ.rankOneExpectation (b i)).toReal := by
    have h := Γ.reducedOperator_probe hΓ (Lp.memLp (b i))
    rw [Lp.toLp_coeFn] at h
    rw [h, Complex.ofReal_re]
  simp_rw [he]
  have ht := (Γ.rankOneExpectation_trace b).trans hΓ.2
  have hs := ENNReal.summable_toReal (ht ▸ ENNReal.ofReal_ne_top :
    ∑' i, Γ.rankOneExpectation (b i) ≠ ∞)
  have h := hs.hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun i => Γ.rankOneExpectation_ne_top hΓ (Lp.memLp (b i))),
    ht, ENNReal.toReal_ofReal hΓ.1] at h

end FockEnsemble
end MolecularGround.Fractional
