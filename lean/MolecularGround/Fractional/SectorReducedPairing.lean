module

public import MolecularGround.Fractional.SectorReducedProbe

/-!
# Reduced spatial operator of a finite-mean Fock ensemble

Complex conjugation of the slice overlap makes the map in the spatial
probe linear. The reduced operator is the sum of the resulting positive
squares over spins, slots, number components and ensemble weights.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

@[expose] public noncomputable section

namespace MolecularGround.Fractional

abbrev SpatialL2 := Lp ℂ 2 (volume : Measure R3)
abbrev SpatialOperator := SpatialL2 →L[ℂ] SpatialL2

namespace ReducedProbe

variable {n : ℕ} {f : Config (n+1) → ℂ}

def sliceVector (hf : MemLp f 2 volume) (j : Fin (n+1)) (u : SpatialL2) :
    Lp ℂ 2 (volume : Measure (Config n)) :=
  (memLp_sliceOverlap (Lp.memLp u) hf j).star.toLp _

private lemma sliceVector_ae (hf : MemLp f 2 volume) (j : Fin (n+1)) (u : SpatialL2) :
    ∀ᵐ z, ∀ h : MemLp (fun y => f (sectorSlotJoin j (y,z))) 2 volume,
      sliceVector hf j u z = inner ℂ (h.toLp _) u := by
  filter_upwards [(memLp_sliceOverlap (Lp.memLp u) hf j).star.coeFn_toLp] with z hz h
  change sliceVector hf j u z = conj (sliceOverlap u j f z) at hz
  rw [hz, ← inner_conj_symm]
  congr 1
  exact (inner_eq_integral_of_ae Filter.EventuallyEq.rfl h.coeFn_toLp).symm

def sliceLinear (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    SpatialL2 →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Config n)) where
  toFun := sliceVector hf j
  map_add' u w := by
    apply Lp.ext
    filter_upwards [ae_memLp_slice hf j, sliceVector_ae hf j (u+w), sliceVector_ae hf j u,
      sliceVector_ae hf j w, Lp.coeFn_add (sliceVector hf j u) (sliceVector hf j w)]
      with z hz h hu hw ha
    rw [ha, Pi.add_apply, h hz, hu hz, hw hz, inner_add_right]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [ae_memLp_slice hf j, sliceVector_ae hf j (c • u), sliceVector_ae hf j u,
      Lp.coeFn_smul c (sliceVector hf j u)] with z hz h hu ha
    rw [RingHom.id_apply, ha, Pi.smul_apply, h hz, hu hz, inner_smul_right]
    rfl

private lemma norm_sq_sliceLinear (hf : MemLp f 2 volume) (j : Fin (n+1)) (u : SpatialL2) :
    ‖sliceLinear hf j u‖ ^ 2 = ∫ z, ‖sliceOverlap u j f z‖ ^ 2 := by
  have h := (memLp_sliceOverlap (Lp.memLp u) hf j).star
  change ‖h.toLp _‖ ^ 2 = _
  rw [Lp.norm_toLp, toReal_eLpNorm_sq h]
  simp

/-- Linear contraction of the wave along one spatial coordinate. -/
def sliceMap (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    SpatialL2 →L[ℂ] Lp ℂ 2 (volume : Measure (Config n)) :=
  (sliceLinear hf j).mkContinuous (Real.sqrt (∫ x, ‖f x‖ ^ 2)) fun u => by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_sliceLinear, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      mul_comm]
    have h := integral_sliceOverlap_sq_le (Lp.memLp u) hf j
    rwa [integral_norm_sq_eq_norm_toLp (Lp.memLp u), Lp.toLp_coeFn] at h

lemma norm_sq_sliceMap (hf : MemLp f 2 volume) (j : Fin (n+1)) {u : R3 → ℂ}
    (hu : MemLp u 2 volume) :
    ‖sliceMap hf j (hu.toLp u)‖ ^ 2 = ∫ z, ‖sliceOverlap u j f z‖ ^ 2 := by
  rw [show ‖sliceMap hf j (hu.toLp u)‖ ^ 2 = _ from norm_sq_sliceLinear hf j (hu.toLp u)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h : sliceOverlap (hu.toLp u) j f z = sliceOverlap u j f z := by
    exact integral_congr_ae (hu.coeFn_toLp.mono fun y hy => by simp only [hy])
  simp only [h]

lemma sliceMap_norm_le (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ‖sliceMap hf j‖ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) :=
  by unfold sliceMap; apply LinearMap.mkContinuous_norm_le; exact Real.sqrt_nonneg _

def slotOperator (hf : MemLp f 2 volume) (j : Fin (n+1)) : SpatialOperator :=
  (ContinuousLinearMap.adjoint (sliceMap hf j)).comp (sliceMap hf j)

lemma slotOperator_norm_le (hf : MemLp f 2 volume) (j : Fin (n+1)) :
    ‖slotOperator hf j‖ ≤ ∫ x, ‖f x‖ ^ 2 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [ContinuousLinearMap.adjoint.norm_map, ← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (sliceMap_norm_le hf j) 2).trans_eq
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _))

lemma slotOperator_pair (hf : MemLp f 2 volume) (j : Fin (n+1)) (u w : SpatialL2) :
    inner ℂ u (slotOperator hf j w) = inner ℂ (sliceMap hf j u) (sliceMap hf j w) :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

def sectorOperator : {m : ℕ} → {ψ : Spins m → Config m → ℂ} →
    (∀ σ, MemLp (ψ σ) 2 volume) → SpatialOperator
  | 0, _, _ => 0
  | _+1, _, h => ∑ j, ∑ σ, slotOperator (h σ) j

lemma sectorOperator_norm_le {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    ‖sectorOperator hψ‖ ≤ (n : ℝ) * sectorNormSq ψ := by
  cases n with
  | zero => simp [sectorOperator]
  | succ n =>
    rw [sectorOperator]
    apply (norm_sum_le _ _).trans
    have h (j : Fin (n+1)) : ‖∑ σ, slotOperator (hψ σ) j‖ ≤ sectorNormSq ψ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => slotOperator_norm_le (hψ σ) j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ => h j

lemma sectorOperator_probe {ψ : Spins n → Config n → ℂ} (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    inner ℂ (hu.toLp u) (sectorOperator hψ (hu.toLp u)) = sectorProbe u ψ := by
  cases n with
  | zero => simp [sectorOperator, sectorProbe]
  | succ n =>
    rw [sectorProbe_eq_sliceOverlap hu hψ, sectorOperator]
    simp only [sum_apply, inner_sum, slotOperator_pair,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_sq_sliceMap _ _ hu,
      Complex.ofReal_sum]
    rfl

end ReducedProbe

namespace FockEnsemble

open ReducedProbe

variable (Γ : FockEnsemble) {N : ℝ}

def reducedTerm (p : ℕ × ℕ) : SpatialOperator :=
  Complex.ofReal (Γ.weight p.1 : ℝ) • sectorOperator ((Γ.vector p.1).memLp p.2)

def particleMass (p : ℕ × ℕ) : ℝ≥0∞ :=
  (p.2 : ℝ≥0∞) * ((Γ.weight p.1 : ℝ≥0∞) *
    ENNReal.ofReal (sectorNormSq ((Γ.vector p.1).wave p.2)))

lemma tsum_particleMass (hΓ : Γ.HasMean N) : ∑' p, Γ.particleMass p = ENNReal.ofReal N := by
  rw [tsum_prod', tsum_comm, ← hΓ.2]
  simp only [particleMass, blockWeight, ENNReal.tsum_mul_left]

lemma reducedTerm_norm_le (p : ℕ × ℕ) : ‖Γ.reducedTerm p‖ ≤ (Γ.particleMass p).toReal := by
  have hn : 0 ≤ sectorNormSq ((Γ.vector p.1).wave p.2) :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  simp only [reducedTerm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Γ.weight p.1).coe_nonneg,
    particleMass, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hn]
  rw [mul_left_comm (p.2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sectorOperator_norm_le _) (Γ.weight p.1).coe_nonneg

lemma summable_reducedTerm (hΓ : Γ.HasMean N) : Summable Γ.reducedTerm :=
  Summable.of_norm_bounded (ENNReal.summable_toReal
    ((Γ.tsum_particleMass hΓ).symm ▸ ENNReal.ofReal_ne_top)) Γ.reducedTerm_norm_le

/-- The spatial one-body reduced operator. Its series converges in operator
norm for every ensemble of finite mean. -/
def reducedOperator : SpatialOperator := ∑' p, Γ.reducedTerm p

lemma reducedOperator_norm_le (hΓ : Γ.HasMean N) : ‖Γ.reducedOperator‖ ≤ N := by
  have h := Γ.tsum_particleMass hΓ
  have hs := ENNReal.summable_toReal (f := Γ.particleMass)
    (by rw [h]; exact ENNReal.ofReal_ne_top)
  have ht : ∀ p, Γ.particleMass p ≠ ∞ := by
    intro p
    exact ne_top_of_le_ne_top (by rw [h]; exact ENNReal.ofReal_ne_top)
      (le_tsum Γ.particleMass p)
  have hnorm : Summable (fun p => ‖Γ.reducedTerm p‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) Γ.reducedTerm_norm_le hs
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  refine (hnorm.tsum_le_tsum Γ.reducedTerm_norm_le hs).trans_eq ?_
  rw [← ENNReal.tsum_toReal_eq ht, h, ENNReal.toReal_ofReal hΓ.1]

lemma reducedOperator_pair (hΓ : Γ.HasMean N) (u w : SpatialL2) :
    HasSum (fun p => inner ℂ u (Γ.reducedTerm p w)) (inner ℂ u (Γ.reducedOperator w)) :=
  (innerSL ℂ u).hasSum ((ContinuousLinearMap.apply ℂ SpatialL2 w).hasSum
    (Γ.summable_reducedTerm hΓ).hasSum)

lemma reducedOperator_probe (hΓ : Γ.HasMean N) {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    inner ℂ (hu.toLp u) (Γ.reducedOperator (hu.toLp u)) =
      Complex.ofReal (Γ.rankOneExpectation u).toReal := by
  let a (p : ℕ × ℕ) := (Γ.weight p.1 : ℝ≥0∞) *
    ENNReal.ofReal (sectorProbe u ((Γ.vector p.1).wave p.2)).re
  have h : Γ.rankOneExpectation u = ∑' p, a p := by
    rw [tsum_prod']
    simp only [rankOneExpectation, a, ENNReal.tsum_mul_left]
  have ht (p) : a p ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  rw [← (Γ.reducedOperator_pair hΓ _ _).tsum_eq, h, ENNReal.tsum_toReal_eq ht,
    Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  obtain ⟨him, hn, -⟩ := sectorProbe_bounds hu ((Γ.vector p.1).memLp p.2)
  have he : Complex.ofReal (sectorProbe u ((Γ.vector p.1).wave p.2)).re =
      sectorProbe u ((Γ.vector p.1).wave p.2) := Complex.ext rfl him.symm
  simp only [a, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hn,
    Complex.ofReal_mul, he, reducedTerm, smul_apply,
    inner_smul_right, sectorOperator_probe _ hu]

lemma reducedOperator_positive (hΓ : Γ.HasMean N) : Γ.reducedOperator.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  have h := Γ.reducedOperator_probe hΓ (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h
  rw [← inner_conj_symm, h]
  simp [ENNReal.toReal_nonneg]

end FockEnsemble
end MolecularGround.Fractional
