module

public import MolecularGround.Fractional.SectorReducedPairing
public import MolecularGround.Fractional.FockDephasing

/-!
# Pauli bound for the spatial reduced operator

For fixed spin data, applying the same spatial rank-one operator to two
equal-spin slots gives zero by antisymmetry. There are two spin labels.
-/

open MeasureTheory Equiv
open scoped ENNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace Pauli

variable {n : ℕ} {u : R3 → ℂ}

private def joinTwo (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t : R3) :=
  sectorSlotJoin i (y, sectorSlotJoin r (t,z))

private lemma joinTwo_preserving (i : Fin (n+2)) (r : Fin (n+1)) :
    MeasurePreserving (fun p : Config n × R3 × R3 => joinTwo i r p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume)) volume :=
  (measurePreserving_sectorSlotJoin i).comp
    (((MeasurePreserving.id volume).prod (measurePreserving_sectorSlotJoin r)).comp
      ((measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap))

private lemma pos_second (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t : R3) :
    pos (joinTwo i r z y t) ((oneLeaves i) (.inr r)) = t := by
  unfold joinTwo
  change pos ((oneLeaves i).join (oneConfig y) (sectorSlotJoin r (t,z))) _ = _
  rw [Division.pos_join_inr, pos_sectorSlotJoin]

private lemma pos_other (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n)
    (a : Fin (n+2)) (hi : a ≠ i) (hr : a ≠ oneLeaves i (.inr r)) (y t y' t' : R3) :
    pos (joinTwo i r z y t) a = pos (joinTwo i r z y' t') a := by
  obtain ⟨k, rfl⟩ := exists_oneLeaves_inr hi
  have hk : k ≠ r := fun h => hr (by rw [h])
  obtain ⟨l, hl⟩ := exists_oneLeaves_inr hk
  rw [← hl]
  simp only [joinTwo, sectorSlotJoin, Division.pos_join_inr]

private lemma swap_joinTwo (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t : R3) :
    permute (swap i (oneLeaves i (.inr r))) (joinTwo i r z y t) = joinTwo i r z t y := by
  apply ext_pos
  intro a
  change pos (joinTwo i r z y t) ((swap i (oneLeaves i (.inr r))) a) = _
  by_cases hi : a = i
  · subst a
    rw [swap_apply_left, pos_second]
    simp [joinTwo]
  by_cases hr : a = oneLeaves i (.inr r)
  · subst a
    rw [swap_apply_right, pos_second]
    exact pos_sectorSlotJoin i _
  rw [swap_apply_of_ne_of_ne hi hr]
  exact pos_other i r z a hi hr _ _ _ _

private lemma replace_joinTwo (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t w : R3) :
    replacePos (joinTwo i r z y t) (oneLeaves i (.inr r)) w = joinTwo i r z y w := by
  apply ext_pos
  intro a
  rw [pos_replacePos]
  by_cases hr : a = oneLeaves i (.inr r)
  · subst a
    rw [ite_eq_left rfl, pos_second]
  rw [ite_eq_right hr]
  by_cases hi : a = i
  · subst a
    simp [joinTwo]
  exact pos_other i r z a hi hr _ _ _ _

private lemma double_inner_zero {g : R3 × R3 → ℂ} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 (volume.prod volume))
    (ha : ∀ᵐ p ∂(volume.prod volume), g (p.2,p.1) = -g p) :
    (∫ y, ∫ t, conj (u y) * (g (y,t) * conj (u t))) = 0 := by
  let b (p : R3 × R3) := conj (u p.1) * (g p * conj (u p.2))
  have hm : MemLp (fun p : R3 × R3 => u p.1 * u p.2) 2 (volume.prod volume) := by
    erw [memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable.comp_fst.mul
      hu.aestronglyMeasurable.comp_snd)]
    simp only [Pi.mul_apply, norm_mul, mul_pow]
    exact (hu.integrable_norm_pow two_ne_zero).mul_prod (hu.integrable_norm_pow two_ne_zero)
  have hb : Integrable b (volume.prod volume) := by
    refine (hg.integrable_mul hm.star).congr (ae_of_all _ fun p => ?_)
    change g p * conj (u p.1 * u p.2) = _
    rw [map_mul]
    unfold b
    ring
  change (∫ y, ∫ t, b (y,t)) = 0
  rw [← integral_prod _ hb]
  have hs : (∫ p, b p ∂(volume.prod volume)) = -(∫ p, b p ∂(volume.prod volume)) := by
    rw [← integral_neg]
    refine (Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding b).symm.trans ?_
    refine integral_congr_ae (ha.mono fun p hp => ?_)
    change b (p.2,p.1) = -b p
    unfold b
    rw [hp]
    ring
  linear_combination hs / 2

private lemma second_overlap_zero {f : Config (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume)
    (i : Fin (n+2)) (r : Fin (n+1))
    (ha : ∀ᵐ x, f (permute (swap i (oneLeaves i (.inr r))) x) = -f x) :
    sliceOverlap u i (rankOneSlot u (oneLeaves i (.inr r)) f) =ᵐ[volume] 0 := by
  let j := oneLeaves i (.inr r)
  let g (z : Config n) (p : R3 × R3) := f (joinTwo i r z p.1 p.2)
  have hm : MemLp (fun p : Config n × R3 × R3 => g p.1 p.2)
      2 (volume.prod (volume.prod volume)) := hf.comp_measurePreserving (joinTwo_preserving i r)
  have h0 : ∀ᵐ z, ∀ t, sliceOverlap u i (rankOneSlot u j f) (sectorSlotJoin r (t,z)) = 0 := by
    filter_upwards [(hm.integrable_norm_pow two_ne_zero).prod_right_ae,
      hm.aestronglyMeasurable.prodMk_left,
      Measure.ae_ae_of_ae_prod ((joinTwo_preserving i r).quasiMeasurePreserving.ae ha)]
      with z h1 h2 hz t
    have hg : MemLp (g z) 2 (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm h2).2 h1
    have hs : ∀ᵐ p ∂(volume.prod volume), g z (p.2,p.1) = -g z p := by
      refine hz.mono fun p hp => ?_
      change f (permute (swap i j) (joinTwo i r z p.1 p.2)) = -g z p at hp
      unfold j at hp
      rw [swap_joinTwo] at hp
      exact hp
    have h := double_inner_zero hu hg hs
    change (∫ y, inner ℂ (u y) (rankOneSlot u j f (joinTwo i r z y t))) = 0
    simp only [rankOneSlot, j, pos_second, replace_joinTwo, RCLike.inner_apply]
    have he (y : R3) :
        u t * (∫ w, f (joinTwo i r z y w) * conj (u w)) * conj (u y) =
          u t * ∫ w, conj (u y) * (g z (y,w) * conj (u w)) := by
      rw [integral_const_mul]
      unfold g
      dsimp
      ring
    simp_rw [he, integral_const_mul (u t), h, mul_zero]
  have h1 : ∀ᵐ p : R3 × Config n, sliceOverlap u i (rankOneSlot u j f)
      (sectorSlotJoin r p) = 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
    exact hp _
  have h2 := ((sectorSlotJoin_embedding r).ae_map_iff (μ := volume)
    (p := fun z => sliceOverlap u i (rankOneSlot u j f) z = 0)).mpr h1
  rw [(measurePreserving_sectorSlotJoin r).map_eq] at h2
  exact h2

theorem same_spin_zero {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (ha : IsAntisymmetric ψ)
    (σ : Spins (n+1)) {i j : Fin (n+1)} (hij : i ≠ j) (hs : σ i = σ j) :
    sliceOverlap u i (rankOneSlot u j (ψ σ)) =ᵐ[volume] 0 := by
  have he : σ ∘ swap i j = σ := by
    funext a
    by_cases h : a = i
    · simp [h, hs]
    by_cases h' : a = j
    · simp [h', hs]
    simp [swap_apply_of_ne_of_ne h h']
  have hx := ha (swap i j) σ
  simp only [he, Perm.sign_swap hij, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul] at hx
  cases n with
  | zero => exact (hij (by omega)).elim
  | succ n =>
    obtain ⟨r, rfl⟩ := exists_oneLeaves_inr hij.symm
    exact second_overlap_zero hu (hψ σ) i r hx

private lemma integrable_inner {f g : Config n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private lemma slot_cross {f g : Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (j : Fin (n+1)) :
    (∫ x, inner ℂ (rankOneSlot u j f x) (g x)) =
      ∫ z, inner ℂ (sliceOverlap u j f z) (sliceOverlap u j g z) := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  have hi := integrable_inner (memLp_rankOneSlot hu hf j) hg
  rw [← hm.integral_comp (sectorSlotJoin_embedding j)]
  erw [integral_prod_symm _ (hm.integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply, rankOneSlot_join, RCLike.inner_apply, map_mul, ← mul_assoc]
  rw [integral_mul_const]
  rfl

lemma same_spin_orthogonal {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (ha : IsAntisymmetric ψ)
    (σ : Spins (n+1)) {i j : Fin (n+1)} (hij : i ≠ j) (hs : σ i = σ j) :
    (∫ x, inner ℂ (rankOneSlot u i (ψ σ) x) (rankOneSlot u j (ψ σ) x)) = 0 := by
  rw [slot_cross hu (hψ σ) (memLp_rankOneSlot hu (hψ σ) j) i]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [same_spin_zero hu hψ ha σ hij hs] with z hz
  simp [hz]

private lemma slot_norm {f : Config (n+1) → ℂ}
    (j : Fin (n+1)) :
    (∫ x, ‖rankOneSlot u j f x‖ ^ 2) = (∫ y, ‖u y‖ ^ 2) * ∫ z, ‖sliceOverlap u j f z‖ ^ 2 := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  rw [← hm.integral_comp (sectorSlotJoin_embedding j)]
  have h (p : R3 × Config n) : rankOneSlot u j f (sectorSlotJoin j p) =
      u p.1 * sliceOverlap u j f p.2 := rankOneSlot_join u j f p.1 p.2
  simp only [h, norm_mul, mul_pow]
  exact integral_prod_mul (fun y => ‖u y‖ ^ 2) (fun z => ‖sliceOverlap u j f z‖ ^ 2)

lemma spin_bound {ψ : Spins (n+1) → Config (n+1) → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (ha : IsAntisymmetric ψ)
    (σ : Spins (n+1)) (s : Fin 2) :
    (∑ i with σ i = s, ∫ z, ‖sliceOverlap u i (ψ σ) z‖ ^ 2) ≤
      (∫ y, ‖u y‖ ^ 2) * ∫ x, ‖ψ σ x‖ ^ 2 := by
  let t := Finset.univ.filter (fun i => σ i = s)
  let q (i) := ∫ z, ‖sliceOverlap u i (ψ σ) z‖ ^ 2
  let P (i) := (memLp_rankOneSlot hu (hψ σ) i).toLp _
  let v := (hψ σ).toLp _
  have hv : inner ℂ v (∑ i ∈ t, P i) = Complex.ofReal (∑ i ∈ t, q i) := by
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (inner_eq_integral_of_ae (hψ σ).coeFn_toLp
      (memLp_rankOneSlot hu (hψ σ) i).coeFn_toLp).trans (rankOneSlot_eq_sliceOverlap hu (hψ σ) i)
  have hq : ‖∑ i ∈ t, P i‖ ^ 2 = (∫ y, ‖u y‖ ^ 2) * ∑ i ∈ t, q i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← show inner ℂ (∑ i ∈ t, P i) (∑ i ∈ t, P i) = (‖∑ i ∈ t, P i‖ : ℂ)^2 from inner_self_eq_norm_sq_to_K _, sum_inner,
      Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [show inner ℂ (P i) (P i) = (‖P i‖ : ℂ)^2 from inner_self_eq_norm_sq_to_K _, ← Complex.ofReal_pow]
      unfold P
      rw [Lp.norm_toLp, toReal_eLpNorm_sq (memLp_rankOneSlot hu (hψ σ) i), slot_norm]
    · intro j hj hji
      exact (inner_eq_integral_of_ae (memLp_rankOneSlot hu (hψ σ) i).coeFn_toLp
        (memLp_rankOneSlot hu (hψ σ) j).coeFn_toLp).trans (same_spin_orthogonal hu hψ ha σ
          hji.symm ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) v (∑ i ∈ t, P i)) 2
  rw [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hq] at h
  unfold v at h
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (hψ σ)] at h
  change (∑ i ∈ t, q i) ≤ _
  by_cases hp : 0 < ∑ i ∈ t, q i
  · apply le_of_mul_le_mul_right _ hp
    linarith
  · exact (le_of_not_gt hp).trans (mul_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))

end Pauli

theorem sectorProbe_pauli {n : ℕ} {u : R3 → ℂ} {ψ : Spins n → Config n → ℂ}
    (hu : MemLp u 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (ha : IsAntisymmetric ψ) :
    (sectorProbe u ψ).re ≤ 2 * (∫ y, ‖u y‖ ^ 2) * sectorNormSq ψ := by
  cases n with
  | zero =>
    simp only [sectorProbe, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re]
    exact mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
      (sectorNormSq_nonneg _)
  | succ n =>
    rw [sectorProbe_eq_sliceOverlap hu hψ, Complex.ofReal_re, Finset.sum_comm,
      sectorNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => Pauli.spin_bound hu hψ ha σ s
    simp only [Finset.sum_filter] at h
    rw [Finset.sum_comm] at h
    simpa [mul_assoc] using h

namespace FockEnsemble

variable {Γ : FockEnsemble} {N : ℝ}

theorem rankOneExpectation_pauli (Γ : FockEnsemble) {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    Γ.rankOneExpectation u ≤ ENNReal.ofReal (2 * (∫ y, ‖u y‖ ^ 2)) := by
  have hn : 0 ≤ 2 * ∫ y, ‖u y‖ ^ 2 :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hw : ∑' k, (Γ.weight k : ℝ≥0∞) = 1 := by
    simpa only [ENNReal.ofReal_coe_nnreal, Γ.normalized.tsum_eq, ENNReal.ofReal_one] using
      (ENNReal.ofReal_tsum_of_nonneg (fun k => NNReal.coe_nonneg (Γ.weight k))
        Γ.normalized.summable).symm
  unfold rankOneExpectation
  rw [← one_mul (ENNReal.ofReal _), ← hw, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k => mul_le_mul_right ?_ _
  have hv : ∑' n, ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sectorNormSq_nonneg _)
      (Γ.vector k).normalized.summable, (Γ.vector k).normalized.tsum_eq, ENNReal.ofReal_one]
  rw [← mul_one (ENNReal.ofReal _), ← hv, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul hn]
  exact ENNReal.ofReal_le_ofReal
    (sectorProbe_pauli hu ((Γ.vector k).memLp n) ((Γ.vector k).antisymmetric n))

theorem reducedOperator_pauli (hΓ : Γ.HasMean N) (u : SpatialL2) :
    (inner ℂ u (Γ.reducedOperator u)).re ≤ 2 * ‖u‖ ^ 2 := by
  have h := Γ.reducedOperator_probe hΓ (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h
  rw [h, Complex.ofReal_re]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Γ.rankOneExpectation_pauli (Lp.memLp u))).trans_eq ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)),
    ← toReal_eLpNorm_sq (Lp.memLp u), ← Lp.norm_toLp _ (Lp.memLp u), Lp.toLp_coeFn]

end FockEnsemble
end MolecularGround.Fractional
