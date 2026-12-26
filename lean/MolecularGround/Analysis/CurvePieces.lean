module

public import MolecularGround.Analysis.FastEnergy
public import MolecularGround.Analysis.FastPieces
public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.Rotation

/-!
# A piece from a continuation along the curve

The solutions of a rotated molecule are the rotated solutions (`IsLocalizedSolution.turn`), and
complex conjugates of solutions are solutions (`IsLocalizedSolution.conj`). A continuation along the
curve `s - i t σ(s)` for the rotated molecule is a piece on the configurations at which `σ` is zero
in the coordinates of electron `j` and the identity in the others (`isFastPiece_of_curve`). Its
complex conjugate is a piece for the negative slopes (`IsFastPiece.of_conj`).
-/

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {mol : Molecule} {D E : ℝ} {Ψ : Config n → ℂ}

/-! ## Rotated and conjugate solutions -/

lemma coulombEnergy_turn (mol : Molecule) (T : R3 ≃ₗᵢ[ℝ] R3) (x : Config n) :
    (mol.turn T).coulombEnergy (turn T x) = mol.coulombEnergy x := by
  simp only [Molecule.coulombEnergy, Molecule.potential, pos_turn, T.dist_map, Molecule.turn]
  rfl

theorem IsLocalizedSolution.turn (h : IsLocalizedSolution mol E Ψ) (T : R3 ≃ₗᵢ[ℝ] R3) :
    IsLocalizedSolution (mol.turn T) E fun x => Ψ ((MolecularGround.turn T).symm x) where
  memH1 := let ⟨_, hg⟩ := h.memH1; ⟨_, hg.comp_isometry (MolecularGround.turn T).symm⟩
  equation η hη := by
    let S : Config n ≃ₗᵢ[ℝ] Config n := MolecularGround.turn T
    rw [← h.equation _ (hη.comp_isometry S), ← S.measurePreserving.integral_comp
      S.toHomeomorph.measurableEmbedding fun x => ((mol.turn T).hamiltonian η x - E * η x) •
        Ψ (S.symm x)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Molecule.hamiltonian, S, coulombEnergy_turn, LinearIsometryEquiv.symm_apply_apply,
      laplacian_comp_isometry _ hη.smooth]
  decay := by
    obtain ⟨b, hb, hd⟩ := h.decay
    refine ⟨b, hb, ?_⟩
    simpa only [Function.comp_def, LinearIsometryEquiv.norm_map] using
      hd.comp_measurePreserving (MolecularGround.turn (k := n) T).symm.measurePreserving

theorem IsLocalizedSolution.conj (h : IsLocalizedSolution mol E Ψ) :
    IsLocalizedSolution mol E fun x => conj (Ψ x) where
  memH1 := let ⟨_, hg⟩ := h.memH1; ⟨_, hg.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)⟩
  equation η hη := by
    have h1 := congrArg conj (h.equation η hη)
    rw [← integral_conj, map_zero] at h1
    simpa only [Complex.real_smul, map_mul, Complex.conj_ofReal] using h1
  decay := by
    obtain ⟨b, hb, hd⟩ := h.decay
    refine ⟨b, hb, ?_⟩
    simpa only [Pi.star_def, RCLike.star_def, Complex.real_smul, map_mul,
      Complex.conj_ofReal] using hd.star

/-! ## The coordinates after a rotation -/

lemma turn_symm_single (T : R3 ≃ₗᵢ[ℝ] R3) (p q : Fin n × Fin 3) :
    (turn T).symm (EuclideanSpace.single q (1 : ℝ)) p =
      turn T (EuclideanSpace.single p (1 : ℝ)) q := by
  have h1 := (turn (k := n) T).inner_map_eq_flip (EuclideanSpace.single p (1 : ℝ))
    (EuclideanSpace.single q (1 : ℝ))
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h1
  simpa using h1.symm

lemma turn_single_eq_zero (T : R3 ≃ₗᵢ[ℝ] R3) {p q : Fin n × Fin 3} (h : p.1 ≠ q.1) :
    turn T (EuclideanSpace.single p (1 : ℝ)) q = 0 := by
  have h1 : pos (EuclideanSpace.single p (1 : ℝ) : Config n) q.1 = 0 := by
    ext k
    simp [pos, Prod.ext_iff, h.symm]
  change T (pos (EuclideanSpace.single p (1 : ℝ) : Config n) q.1) q.2 = 0
  rw [h1, map_zero]
  rfl

lemma turn_stretch (T : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (x : Config n) :
    turn T (stretch j s x) = stretch j s (turn T x) := by
  have h1 : ∀ i, pos (stretch j s x) i = (if i = j then 1 else s) • pos x i := fun i => by
    ext k
    by_cases hi : i = j <;> simp [pos, stretch, hi]
  ext p
  change T (pos (stretch j s x) p.1) p.2 = if p.1 = j then turn T x p else s * turn T x p
  rw [h1, map_smul]
  by_cases hp : p.1 = j
  · simp only [hp, ite_true, one_smul]
    exact congrArg (fun i => T (pos x i) p.2) hp.symm
  · simp only [hp, ite_false]
    rfl

/-! ## The piece -/

/-- The configurations at which, after the rotation `T`, the coordinates of electron `j` are smaller
than `Y` and the coordinates of the others are between `4Y` and `LY`. -/
def curveSet (j : Fin n) (T : R3 ≃ₗᵢ[ℝ] R3) (L Y : ℝ) : Set (Config n) :=
  {x | ∀ p, if p.1 = j then |turn T x p| < Y else 4 * Y < |turn T x p| ∧ |turn T x p| < L * Y}

lemma isOpen_curveSet {T : R3 ≃ₗᵢ[ℝ] R3} {L Y : ℝ} : IsOpen (curveSet j T L Y) := by
  simp only [curveSet, ofPred_forall]
  refine isOpen_iInter_of_finite fun p => ?_
  have h1 : Continuous fun x : Config n => |turn T x p| :=
    ((PiLp.continuous_apply 2 _ p).comp (turn T).continuous).abs
  by_cases hp : p.1 = j
  · simp only [hp, ite_true]
    exact isOpen_lt h1 continuous_const
  · simp only [hp, ite_false]
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

lemma mem_slopeTube {N ρ t : ℝ} (hρ : 0 < ρ) (hN : 0 ≤ N) (ht : t ∈ Icc 0 N) :
    1 - (t : ℂ) * Complex.I - 1 ∈ slopeTube ρ N := by
  refine Metric.self_subset_thickening hρ _ ?_
  rcases hN.eq_or_lt with hN0 | hN0
  · have : t = 0 := le_antisymm (ht.2.trans hN0.symm.le) ht.1
    simpa [this] using left_mem_segment ℝ (0 : ℂ) (N • -Complex.I)
  · rw [segment_eq_image]
    refine ⟨t / N, ⟨div_nonneg ht.1 hN, div_le_one_of_le₀ ht.2 hN⟩, ?_⟩
    have h1 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
    simp only [smul_zero, zero_add, Complex.real_smul]
    push_cast
    field_simp
    ring

section Curve

variable {T : R3 ≃ₗᵢ[ℝ] R3} {C L Y N ρ : ℝ} {σ : ℝ → ℝ} {U : ℂ → Config n → ℂ}
  {G : ℂ → Fin n × Fin 3 → Config n → ℂ}

/-- The slope at the coordinates of a configuration in the set. -/
lemma slope_of_mem_curveSet (hσ : IsSlope C Y σ)
    (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s) {x : Config n} (hx : x ∈ curveSet j T L Y)
    (p : Fin n × Fin 3) :
    (p.1 = j → |turn T x p| < Y ∧ σ (turn T x p) = 0) ∧ (p.1 ≠ j →
      4 * Y < |turn T x p| ∧ |turn T x p| < L * Y ∧ σ (turn T x p) = turn T x p) := by
  have h1 := hx p
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [ite_eq_left hp] at h1
    exact ⟨h1, hσ.zero _ h1.le⟩
  · rw [ite_eq_right hp] at h1
    exact ⟨h1.1, h1.2, hσL _ h1.1.le h1.2.le⟩

lemma curveSpeed_of_mem_curveSet (hσ : IsSlope C Y σ)
    (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s) {x : Config n} (hx : x ∈ curveSet j T L Y)
    (t : ℝ) (p : Fin n × Fin 3) : curveDrift σ t (turn T x p) = 0 ∧
      curveSpeed σ t (turn T x p) = if p.1 = j then 1 else 1 - t * Complex.I := by
  obtain ⟨h3, h4⟩ := slope_of_mem_curveSet hσ hσL hx p
  by_cases hp : p.1 = j
  · have h5 : σ =ᶠ[𝓝 (turn T x p)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (h3 hp).1] with s hs
      exact hσ.zero s (le_of_lt hs)
    have h6 := h5.deriv
    simp only [curveDrift, curveSpeed, h6.deriv_eq, h6.eq_of_nhds, hp, ite_true]
    simp
  · have h5 : σ =ᶠ[𝓝 (turn T x p)] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (h4 hp).1,
        (isOpen_lt continuous_abs continuous_const).mem_nhds (h4 hp).2.1] with s hs hs'
      exact hσL s (le_of_lt hs) (le_of_lt hs')
    have h6 := h5.deriv
    simp only [curveDrift, curveSpeed, h6.deriv_eq, h6.eq_of_nhds, hp, ite_false]
    simp

lemma complexEnergy_of_mem_curveSet (hσ : IsSlope C Y σ)
    (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s) {x : Config n} (hx : x ∈ curveSet j T L Y)
    {t : ℝ} (ht : 0 ≤ t) : (mol.turn T).complexEnergy (fun p => curvePoint σ t (turn T x p)) =
      fastEnergy mol j t x := by
  rw [fastEnergy, ite_eq_left ht, ← complexEnergy_turn mol T]
  congr 1
  funext p
  obtain ⟨h3, h4⟩ := slope_of_mem_curveSet hσ hσL hx p
  rw [fastPoint, curvePoint]
  split_ifs with hp
  · simp [(h3 hp).2]
  · rw [(h4 hp).2.2]
    ring

/-- The part of the statement about the scales. -/
lemma isScaleFamily_of_curve (hN : 0 ≤ N) (hρ : 0 < ρ) (hσ : IsSlope C Y σ)
    (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s)
    (h : IsCurveContinuation (mol.turn T) E D N ρ σ (fun x => Ψ ((turn T).symm x)) U G) :
    IsScaleFamily j Ψ (curveSet j T L Y) ((· - 1) ⁻¹' slopeTube ρ N)
      fun κ x => U (κ - 1) (turn T x) where
  measurableSet := isOpen_curveSet.measurableSet
  isOpen := Metric.isOpen_thickening.preimage (by fun_prop)
  convex := by
    have h1 : (· - 1 : ℂ → ℂ) = (· + -1) := funext fun κ => sub_eq_add_neg κ 1
    rw [h1]
    exact ((convex_segment (0 : ℂ) (N • -Complex.I)).thickening ρ).translate_preimage_left (-1)
  one_mem := by simpa using mem_slopeTube hρ hN (t := 0) ⟨le_rfl, hN⟩
  memLp κ hκ := (h.memLp _ hκ).comp_measurePreserving (turn T).measurePreserving
  holomorphic b hb := by
    have h0 : Differentiable ℂ fun κ : ℂ => κ - 1 := by fun_prop
    have h1 := (h.holomorphic _ (hb.comp_measurePreserving
      (turn (k := n) T).symm.measurePreserving)).comp h0.differentiableOn
        (mapsTo_preimage _ (slopeTube ρ N))
    refine h1.congr fun κ _ => ?_
    have h2 := (turn (k := n) T).measurePreserving.integral_comp
      (turn T).toHomeomorph.measurableEmbedding fun x => b ((turn T).symm x) * U (κ - 1) x
    simp only [LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2
  real := by
    have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 0) := by
      have : Continuous fun s : ℝ => s - 1 := by fun_prop
      simpa using this.tendsto 1
    filter_upwards [h1.eventually h.real] with s hs
    filter_upwards [(turn T).measurePreserving.quasiMeasurePreserving.ae_eq_comp hs] with x hx hxA
    have h2 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2]
    refine hx.trans ?_
    simp only [Function.comp_apply]
    congr 1
    rw [LinearIsometryEquiv.symm_apply_eq, turn_stretch]
    ext p
    obtain ⟨h3, h4⟩ := slope_of_mem_curveSet hσ hσL hxA p
    simp only [stretch]
    split_ifs with hp
    · rw [(h3 hp).2, mul_zero, add_zero]
    · rw [(h4 hp).2.2]
      ring

/-- The part of the statement about the equation. -/
lemma integral_fastIntegrand_of_curve (hE : E = -(1 / 2) * D ^ 2) (hσ : IsSlope C Y σ)
    (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s) {t : ℝ} (ht : 0 ≤ t) {u : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (h : IsCurveSolution (mol.turn T) E σ t u g)
    {η : Config n → ℝ} (hη : IsTest η) (hηA : tsupport η ⊆ curveSet j T L Y) :
    ∫ x, fastIntegrand D j t (fastEnergy mol j t) (fun x => u (turn T x))
      (fun p x => ∑ q, turn T (EuclideanSpace.single p 1) q • g q (turn T x)) η x = 0 := by
  let S : Config n ≃ₗᵢ[ℝ] Config n := turn T
  have hη' := hη.comp_isometry S.symm
  rw [← h.equation _ hη', ← S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding
    fun x => ∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ * ((partialDeriv p (fun y => η (S.symm y)) x -
      curveDrift σ t (x p) * η (S.symm x)) * g p x) + ((mol.turn T).complexEnergy
        (fun p => curvePoint σ t (x p)) - E) * (η (S.symm x) * u x)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hd : ∀ q, partialDeriv q (fun y => η (S.symm y)) (S x) =
      ∑ p, S (EuclideanSpace.single p 1) q * partialDeriv p η x := fun q => by
    have h4 := partialDeriv_eq_sum_comp S.symm hη'.smooth q (S x)
    simpa only [S.symm_symm, S.symm_apply_apply, S, turn_symm_single] using h4
  simp only [S.symm_apply_apply, hd, fastIntegrand]
  by_cases hx : x ∈ tsupport η
  swap
  · have h5 : ∀ p, partialDeriv p η x = 0 := fun p =>
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_partialDeriv _ p h)
    simp [h5, image_eq_zero_of_notMem_tsupport hx]
  have h1 := curveSpeed_of_mem_curveSet hσ hσL (hηA hx) t
  have h2 := complexEnergy_of_mem_curveSet (mol := mol) hσ hσL (hηA hx) ht
  simp only [S, h1, h2, hE, zero_mul, sub_zero]
  congr 1
  · simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul,
      Complex.real_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases hpq : p.1 = q.1
    · rw [hpq]
      by_cases hq : q.1 = j
      · simp only [hq, ite_true]
        ring
      · simp only [hq, ite_false, mul_inv]
        ring
    · simp [turn_single_eq_zero T hpq]
  · push_cast
    ring

/-- **The continuation along the curve is a piece.** -/
theorem isFastPiece_of_curve (hN : 0 ≤ N) (hρ : 0 < ρ) (hE : E = -(1 / 2) * D ^ 2)
    (hσ : IsSlope C Y σ) (hσL : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → σ s = s)
    (h : IsCurveContinuation (mol.turn T) E D N ρ σ (fun x => Ψ ((turn T).symm x)) U G) :
    IsFastPiece D j Ψ (fastEnergy mol j) (curveSet j T L Y) ((· - 1) ⁻¹' slopeTube ρ N) (Icc 0 N)
      fun κ x => U (κ - 1) (turn T x) := by
  refine ⟨isOpen_curveSet, isScaleFamily_of_curve hN hρ hσ hσL h,
    fun t ht => mem_slopeTube hρ hN ht, fun t ht => ?_⟩
  have h1 := h.family.solution t ht
  have h2 : 1 - (t : ℂ) * Complex.I - 1 = -(t * Complex.I) := by ring
  simp only [h2]
  exact ⟨_, h1.hasH1Gradient.comp_isometry (turn T), fun η hη hηA =>
    integral_fastIntegrand_of_curve hE hσ hσL ht.1 h1 hη hηA⟩

end Curve

/-- **The complex conjugate of a piece.** -/
theorem IsFastPiece.of_conj {W W' : ℝ → Config n → ℂ} {A : Set (Config n)} {O : Set ℂ}
    {S S' : Set ℝ} {V : ℂ → Config n → ℂ}
    (h : IsFastPiece D j (fun x => conj (Ψ x)) W A O S V) (hS : ∀ t ∈ S', -t ∈ S)
    (hW : ∀ t ∈ S', W' t = fun x => conj (W (-t) x)) :
    IsFastPiece D j Ψ W' A (conj ⁻¹' O) S' fun κ x => conj (V (conj κ) x) := by
  have h1 : ∀ t : ℝ, conj (1 - t * Complex.I) = 1 - (-t : ℝ) * Complex.I := fun t => by
    simp
  refine ⟨h.isOpen, h.family.of_conj, fun t ht => ?_, fun t ht => ?_⟩
  · rw [mem_preimage, h1]
    exact h.mem _ (hS t ht)
  · obtain ⟨g, hg, heq⟩ := h.solution _ (hS t ht)
    simp only [h1]
    refine ⟨_, hg.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ), fun η hη hA => ?_⟩
    have h2 := congrArg conj (heq η hη hA)
    rw [← integral_conj, map_zero] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h3 : ∀ p : Fin n × Fin 3, conj (if p.1 = j then 1 else
        ((1 - ((-t : ℝ) : ℂ) * Complex.I) ^ 2)⁻¹) =
          if p.1 = j then 1 else ((1 - t * Complex.I) ^ 2)⁻¹ := fun p => by
      split_ifs
      · exact map_one _
      · rw [map_inv₀, map_pow, h1, neg_neg]
    have h4 : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    simp only [fastIntegrand, hW t ht, map_add, map_mul, map_sum, h3, h4, Complex.conj_ofReal]
    rfl

end MolecularGround
