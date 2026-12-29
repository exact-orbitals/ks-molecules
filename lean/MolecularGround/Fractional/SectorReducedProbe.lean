module

public import MolecularGround.Fractional.SlaterProbeExpectations
public import MolecularGround.Fractional.NoninteractingSectorSlices

/-!
# Spatial probes on general square-integrable number components

An overlap against the one-particle probe function leaves a square-integrable
function of the spectator coordinates. Its squared norm is the expectation of
the rank-one operator in the tested slot. Neither antisymmetry nor membership
in a quadratic-form domain is needed here.
-/

open MeasureTheory
open scoped ComplexConjugate ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {u : R3 → ℂ} {f : Config (n+1) → ℂ}

/-- The coefficient remaining after pairing one position with the probe. -/
def sliceOverlap (u : R3 → ℂ) (j : Fin (n+1)) (f : Config (n+1) → ℂ) (z : Config n) :=
  ∫ y, inner ℂ (u y) (f (sectorSlotJoin j (y,z)))

lemma sectorSlotJoin_embedding (j : Fin (n+1)) : MeasurableEmbedding (sectorSlotJoin j) := by
  have he := (oneLeaves j).joinL.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Config 1 × Config n)).measurableEmbedding
  exact he.comp (oneConfig.toHomeomorph.measurableEmbedding.prodMap
    (MeasurableEquiv.refl (Config n)).measurableEmbedding)

lemma rankOneSlot_join (u : R3 → ℂ) (j : Fin (n+1)) (f : Config (n+1) → ℂ)
    (y : R3) (z : Config n) :
    rankOneSlot u j f (sectorSlotJoin j (y,z)) = u y * sliceOverlap u j f z := by
  have h (t : R3) : replacePos (sectorSlotJoin j (y,z)) j t = sectorSlotJoin j (t,z) := by
    apply ext_pos
    intro i
    rw [pos_replacePos]
    by_cases hi : i = j
    · subst i
      simp
    rw [ite_eq_right hi]
    obtain ⟨k, rfl⟩ := exists_oneLeaves_inr hi
    simp only [sectorSlotJoin, Division.pos_join_inr]
  simp only [rankOneSlot, pos_sectorSlotJoin, h, sliceOverlap]

lemma ae_memLp_slice (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ∀ᵐ z, MemLp (fun y => f (sectorSlotJoin j (y,z))) 2 volume := by
  have h : MemLp (fun p => f (sectorSlotJoin j p)) 2 (volume.prod volume) :=
    hf.comp_measurePreserving (measurePreserving_sectorSlotJoin j)
  filter_upwards [(h.integrable_norm_pow two_ne_zero).prod_left_ae,
    h.aestronglyMeasurable.prodMk_right] with z h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

lemma sliceOverlap_sq_le (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ∀ᵐ z, ‖sliceOverlap u j f z‖ ^ 2 ≤
      (∫ y, ‖u y‖ ^ 2) * ∫ y, ‖f (sectorSlotJoin j (y,z))‖ ^ 2 := by
  filter_upwards [ae_memLp_slice hf j] with z hz
  have h := norm_inner_le_norm (𝕜 := ℂ) (hu.toLp _) (hz.toLp _)
  rw [inner_eq_integral_of_ae hu.coeFn_toLp hz.coeFn_toLp] at h
  rw [integral_norm_sq_eq_norm_toLp hu, integral_norm_sq_eq_norm_toLp hz, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma memLp_sliceOverlap (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    MemLp (sliceOverlap u j f) 2 volume := by
  have h : MemLp (fun p => f (sectorSlotJoin j p)) 2 (volume.prod volume) :=
    hf.comp_measurePreserving (measurePreserving_sectorSlotJoin j)
  have hm : AEStronglyMeasurable (sliceOverlap u j f) volume := by
    have he := h.aestronglyMeasurable.comp_measurePreserving Measure.measurePreserving_swap
    exact (hu.aestronglyMeasurable.comp_snd.inner (𝕜 := ℂ) he).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (h.integrable_norm_pow two_ne_zero).integral_prod_right
  refine (hi.const_mul (∫ y, ‖u y‖ ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [sliceOverlap_sq_le hu hf j] with z hz
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

lemma integral_sliceOverlap_sq_le (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (j : Fin (n+1)) :
    (∫ z, ‖sliceOverlap u j f z‖ ^ 2) ≤ (∫ y, ‖u y‖ ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  have h : Integrable (fun p => ‖f (sectorSlotJoin j p)‖ ^ 2) (volume.prod volume) :=
    (measurePreserving_sectorSlotJoin j).integrable_comp_of_integrable
      (hf.integrable_norm_pow two_ne_zero)
  have hi := (memLp_sliceOverlap hu hf j).integrable_norm_pow two_ne_zero
  have he := (measurePreserving_sectorSlotJoin j).integral_comp (sectorSlotJoin_embedding j)
    (fun x => ‖f x‖ ^ 2)
  rw [← he]
  erw [integral_prod_symm _ h, ← integral_const_mul]
  exact integral_mono_ae hi (h.integral_prod_right.const_mul _) (sliceOverlap_sq_le hu hf j)

lemma memLp_rankOneSlot (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    MemLp (rankOneSlot u j f) 2 volume := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have hj (p : R3 × Config n) : rankOneSlot u j f (sectorSlotJoin j p) =
      u p.1 * sliceOverlap u j f p.2 := rankOneSlot_join u j f p.1 p.2
  have he := sectorSlotJoin_embedding j
  have hg := memLp_sliceOverlap hu hf j
  have ha : AEStronglyMeasurable (rankOneSlot u j f) volume := by
    apply (hm.aestronglyMeasurable_comp_iff he).mp
    simp only [Function.comp_def, hj]
    exact hu.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm ha, ← hm.integrable_comp_emb he]
  simp only [Function.comp_def, hj, norm_mul, mul_pow]
  exact (hu.integrable_norm_pow two_ne_zero).mul_prod (hg.integrable_norm_pow two_ne_zero)

theorem rankOneSlot_eq_sliceOverlap (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (j : Fin (n+1)) :
    (∫ x, inner ℂ (f x) (rankOneSlot u j f x)) =
      Complex.ofReal (∫ z, ‖sliceOverlap u j f z‖ ^ 2) := by
  have hg := memLp_rankOneSlot hu hf j
  have hi : Integrable (fun x => inner ℂ (f x) (rankOneSlot u j f x)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp _) (hg.toLp _)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  rw [← hm.integral_comp (sectorSlotJoin_embedding j), ← integral_complex_ofReal]
  erw [integral_prod_symm _ (hm.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h (y) : inner ℂ (f (sectorSlotJoin j (y,z))) (rankOneSlot u j f (sectorSlotJoin j (y,z))) =
      sliceOverlap u j f z * conj (inner ℂ (u y) (f (sectorSlotJoin j (y,z)))) := by
    rw [rankOneSlot_join, inner_conj_symm, RCLike.inner_apply, RCLike.inner_apply]
    ring
  simp only [Function.comp_apply, h, integral_const_mul, integral_conj]
  exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))

theorem sectorProbe_eq_sliceOverlap {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    sectorProbe u ψ = Complex.ofReal
      (∑ j, ∑ σ, ∫ z, ‖sliceOverlap u j (ψ σ) z‖ ^ 2) := by
  unfold sectorProbe
  simp_rw [Complex.ofReal_sum, fun σ j => rankOneSlot_eq_sliceOverlap hu (hψ σ) j]

theorem slotProbe_le {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (j : Fin (n+1)) :
    (∑ σ, ∫ z, ‖sliceOverlap u j (ψ σ) z‖ ^ 2) ≤
      (∫ y, ‖u y‖ ^ 2) * sectorNormSq ψ := by
  rw [sectorNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => integral_sliceOverlap_sq_le hu (hψ σ) j

theorem sectorProbe_bounds {ψ : Spins n → Config n → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    (sectorProbe u ψ).im = 0 ∧ 0 ≤ (sectorProbe u ψ).re ∧
      (sectorProbe u ψ).re ≤ (n : ℝ) * ((∫ y, ‖u y‖ ^ 2) * sectorNormSq ψ) := by
  cases n with
  | zero => simp [sectorProbe]
  | succ n =>
    rw [sectorProbe_eq_sliceOverlap hu hψ, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨rfl, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _, ?_⟩
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => slotProbe_le hu hψ j)

/-- A finite mean controls the rank-one expectation without an energy hypothesis. -/
theorem FockEnsemble.rankOneExpectation_le {Γ : FockEnsemble} {N : ℝ}
    (hΓ : Γ.HasMean N) (hu : MemLp u 2 volume) :
    Γ.rankOneExpectation u ≤ ENNReal.ofReal N * ENNReal.ofReal (∫ y, ‖u y‖ ^ 2) := by
  have h (k n : ℕ) := (sectorProbe_bounds hu ((Γ.vector k).memLp n)).2.2
  have hn : 0 ≤ ∫ y, ‖u y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  unfold rankOneExpectation
  rw [← hΓ.2]
  unfold blockWeight
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k => ?_
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal (h k n)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast]
  ring

theorem FockEnsemble.rankOneExpectation_ne_top {Γ : FockEnsemble} {N : ℝ}
    (hΓ : Γ.HasMean N) (hu : MemLp u 2 volume) : Γ.rankOneExpectation u ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (rankOneExpectation_le hΓ hu)

end MolecularGround.Fractional
