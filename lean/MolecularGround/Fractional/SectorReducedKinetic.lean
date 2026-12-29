module

public import MolecularGround.Fractional.SectorReducedMatching
public import MolecularGround.Analysis.SobolevSpace

/-!
# Weak derivative probes for reduced kinetic energy

Integration by parts in a single slot transfers a derivative of the
spatial probe to the sector wave. Parseval in that slot then computes
the directional kinetic trace.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace ReducedKinetic

variable {n : ℕ} {f : Config (n+1) → ℂ} {g : Fin (n+1) × Fin 3 → Config (n+1) → ℂ}
  {η : R3 → ℝ} {u : R3 → ℂ}

private lemma average_weak (hf : HasH1Gradient f g) (j : Fin (n+1)) (a : Fin 3)
    {ζ : Config 1 → ℝ} (hζ : IsTest ζ) :
    (oneLeaves j).average (partialDeriv (0,a) ζ) f =ᵐ[volume]
      -(oneLeaves j).average ζ (g (j,a)) := by
  let e := oneLeaves j
  let p : Fin 1 × Fin 3 := (0,a)
  have h0 := (e.memLp_average (hζ.partialDeriv p) hf.memLp).2.1
  have h1 := (e.memLp_average hζ (hf.memLp_gradient (j,a))).2.1
  refine ae_eq_of_integral_contDiff_smul_eq (h0.locallyIntegrable one_le_two)
    (h1.neg.locallyIntegrable one_le_two) fun θ hθ hc => ?_
  have ht : IsTest θ := ⟨hθ,hc⟩
  have hw := hf.weak _ (e.isTest_mul hζ ht) (e (.inl p.1), p.2)
  have he : e (.inl p.1) = j := by simp [e, oneLeaves_inl]
  rw [he] at hw
  simp only [Pi.neg_apply, smul_neg, integral_neg]
  rw [e.integral_smul_average (hζ.partialDeriv p) hf.memLp ht,
    e.integral_smul_average hζ (hf.memLp_gradient (j,a)) ht, ← hw]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← he, partialDeriv_mul
    ((contDiff_leaving hζ.smooth).differentiable (by simp) x)
    ((contDiff_staying ht.smooth).differentiable (by simp) x),
    Division.partialDeriv_leaving_inl e hζ.smooth p,
    Division.partialDeriv_staying_inl e ht.smooth p, mul_zero, zero_add]

lemma sliceOverlap_weak_real (hf : HasH1Gradient f g) (j : Fin (n+1)) (a : Fin 3)
    (hη : IsTest η) :
    sliceOverlap (fun x => Complex.ofReal (partialDeriv a η x)) j f =ᵐ[volume]
      -sliceOverlap (fun x => (η x : ℂ)) j (g (j,a)) := by
  have hζ : IsTest (fun y => η (oneConfig.symm y)) :=
    ⟨hη.smooth.comp oneConfig.symm.contDiff,hη.compact.comp_homeomorph oneConfig.symm.toHomeomorph⟩
  have hd (x : R3) :
      partialDeriv (0,a) (fun y => η (oneConfig.symm y)) (oneConfig x) = partialDeriv a η x := by
    rw [show oneConfig.symm = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ oneCoord.symm from
      LinearIsometryEquiv.piLpCongrLeft_symm oneCoord, partialDeriv_reindex oneCoord.symm hη.smooth]
    exact congrArg (partialDeriv a η) (oneConfig.symm_apply_apply x)
  filter_upwards [average_weak hf j a hζ] with z hz
  simp only [Division.average, Pi.neg_apply] at hz
  rw [← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding,
    ← oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding] at hz
  simpa only [sliceOverlap, sectorSlotJoin, Pi.neg_apply, RCLike.inner_apply, Complex.conj_ofReal,
    Function.comp_apply, oneConfig.symm_apply_apply, hd, Complex.real_smul, mul_comm] using hz

private lemma split_overlap (hf : MemLp f 2 volume) (j : Fin (n+1)) (hu : MemLp u 2 volume) :
    ∀ᵐ z, sliceOverlap u j f z =
      sliceOverlap (fun x => Complex.ofReal (u x).re) j f z -
      Complex.I * sliceOverlap (fun x => Complex.ofReal (u x).im) j f z := by
  filter_upwards [ae_memLp_slice hf j] with z hz
  have hi (L : ℂ →L[ℝ] ℝ) : Integrable fun x =>
      inner ℂ (Complex.ofReal (L (u x))) (f (sectorSlotJoin j (x,z))) := by
    refine (L2Limit.integrable_smul (L.comp_memLp' hu) hz).congr (ae_of_all _ fun x => ?_)
    simp [RCLike.inner_apply, Complex.real_smul, mul_comm]
  unfold sliceOverlap
  erw [← integral_const_mul, ← integral_sub (hi Complex.reCLM) ((hi Complex.imCLM).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  apply Complex.ext <;> simp ; ring

lemma sliceOverlap_weak (hf : HasH1Gradient f g) (j : Fin (n+1)) (a : Fin 3)
    (hu : IsTest u) :
    sliceOverlap (partialDeriv a u) j f =ᵐ[volume] -sliceOverlap u j (g (j,a)) := by
  have he (L : ℂ →L[ℝ] ℝ) : partialDeriv a (fun x => L (u x)) =
      fun x => L (partialDeriv a u x) :=
    funext fun x => partialDeriv_clm L (hu.smooth.differentiable (by simp) x) a
  have h (L : ℂ →L[ℝ] ℝ) := sliceOverlap_weak_real hf j a (hu.clm L)
  simp only [he] at h
  filter_upwards [split_overlap hf.memLp j (hu.partialDeriv a).memLp,
    split_overlap (hf.memLp_gradient (j,a)) j hu.memLp, h Complex.reCLM, h Complex.imCLM]
    with z h1 h2 h3 h4
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Pi.neg_apply] at h3 h4
  rw [Pi.neg_apply, h1, h2, h3, h4]
  ring

variable {ψ : Spins n → Config n → ℂ}
  {D : Spins n → Fin n × Fin 3 → Config n → ℂ}

/-- A directional probe of the spatial derivatives in every particle slot. -/
def gradientProbe (D : Spins n → Fin n × Fin 3 → Config n → ℂ) (a : Fin 3) (u : R3 → ℂ) : ℝ :=
  ∑ j, ∑ σ, (∫ x, inner ℂ (D σ (j,a) x) (rankOneSlot u j (D σ (j,a)) x)).re

theorem sectorProbe_deriv (hψ : ∀ σ, HasH1Gradient (ψ σ) (D σ))
    (a : Fin 3) (hu : IsTest u) :
    (sectorProbe (partialDeriv a u) ψ).re = gradientProbe D a u := by
  cases n with
  | zero => simp [sectorProbe, gradientProbe]
  | succ n =>
    rw [sectorProbe_eq_sliceOverlap (hu.partialDeriv a).memLp (fun σ => (hψ σ).memLp),
      Complex.ofReal_re, gradientProbe]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [rankOneSlot_eq_sliceOverlap hu.memLp ((hψ σ).memLp_gradient (j,a)), Complex.ofReal_re]
    refine integral_congr_ae ?_
    filter_upwards [sliceOverlap_weak (hψ σ) j a hu] with z hz
    simp [hz]

theorem gradientProbe_trace {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ SpatialL2)
    (hD : ∀ σ p, MemLp (D σ p) 2 volume) (a : Fin 3) :
    (∑' i, ENNReal.ofReal (gradientProbe D a (b i))) =
      ∑ j, ∑ σ, ENNReal.ofReal (∫ x, ‖D σ (j,a) x‖ ^ 2) := by
  cases n with
  | zero => simp [gradientProbe]
  | succ n =>
    have hp (i : ι) (j : Fin (n+1)) (σ : Spins (n+1)) :
        0 ≤ ∫ z, ‖sliceOverlap (b i) j (D σ (j,a)) z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    simp_rw [gradientProbe, fun i j σ => rankOneSlot_eq_sliceOverlap
      (Lp.memLp (b i)) (hD σ (j,a)) j, Complex.ofReal_re,
      fun i => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun σ _ => hp i j σ),
      fun i j => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun σ _ => hp i j σ)]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact Finset.sum_congr rfl fun σ _ => sliceOverlap_trace b (hD σ (j,a)) j

lemma gradientProbe_bounds (hD : ∀ σ p, MemLp (D σ p) 2 volume) (a : Fin 3)
    (hu : MemLp u 2 volume) :
    0 ≤ gradientProbe D a u ∧ gradientProbe D a u ≤
      (∫ y, ‖u y‖ ^ 2) * ∑ j, ∑ σ, ∫ x, ‖D σ (j,a) x‖ ^ 2 := by
  cases n with
  | zero => simp [gradientProbe]
  | succ n =>
    simp_rw [gradientProbe, fun j σ => rankOneSlot_eq_sliceOverlap
      hu (hD σ (j,a)) j, Complex.ofReal_re, Finset.mul_sum]
    exact ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _, Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun σ _ => integral_sliceOverlap_sq_le hu (hD σ (j,a)) j⟩

end ReducedKinetic

namespace FockEnsemble

open ReducedKinetic

variable {Γ : FockEnsemble} {N : ℝ} {Y : DensityMatrix ℂ N}

namespace Gradient

def probe (G : Γ.Gradient) (a : Fin 3) (u : R3 → ℂ) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n, ENNReal.ofReal (gradientProbe (G.D k n) a u)

variable (G : Γ.Gradient) {u : R3 → ℂ}

theorem probe_eq (a : Fin 3) (hu : IsTest u) :
    G.probe a u = Γ.rankOneExpectation (partialDeriv a u) := by
  refine tsum_congr fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  exact congrArg ((Γ.weight k : ℝ≥0∞) * ·) (tsum_congr fun n =>
    congrArg ENNReal.ofReal (sectorProbe_deriv (G.weak k hk n) a hu).symm)

theorem probe_le (a : Fin 3) (hu : MemLp u 2 volume) :
    G.probe a u ≤ G.directionalMass a * ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
  unfold probe directionalMass
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  rw [mul_assoc, ← ENNReal.tsum_mul_right]
  refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
  rw [mul_comm, ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (gradientProbe_bounds (fun σ => (G.weak k hk n σ).memLp_gradient) a hu).2

theorem probe_trace {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ SpatialL2) (a : Fin 3) :
    (∑' i, G.probe a (b i)) = G.directionalMass a := by
  unfold probe directionalMass
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  refine congrArg ((Γ.weight k : ℝ≥0∞) * ·) (tsum_congr fun n => ?_)
  rw [gradientProbe_trace b (fun σ => (G.weak k hk n σ).memLp_gradient) a,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun σ _ =>
      integral_nonneg fun _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun σ _ => integral_nonneg fun _ => sq_nonneg _)).symm

end Gradient
end FockEnsemble

namespace ReducedKinetic

def tests : Submodule ℂ (R3 → ℂ) where
  carrier := {f | IsTest f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' _c _f hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

lemma isTest (x : tests) : IsTest x.val := x.property

def J : tests →ₗ[ℂ] SpatialL2 where
  toFun x := (isTest x).memLp.toLp _
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

lemma J_injective : Function.Injective J := fun x y h => Subtype.ext <|
  ((isTest x).smooth.continuous.ae_eq_iff_eq volume (isTest y).smooth.continuous).1
    ((MemLp.toLp_eq_toLp_iff (isTest x).memLp (isTest y).memLp).1 h)

def dJ (a : Fin 3) : tests →ₗ[ℂ] SpatialL2 where
  toFun x := ((isTest x).partialDeriv a).memLp.toLp _
  map_add' x y := by
    have h : partialDeriv a (x+y).val = partialDeriv a x.val + partialDeriv a y.val :=
      funext fun w => partialDeriv_add ((isTest x).smooth.differentiable (by simp) w)
        ((isTest y).smooth.differentiable (by simp) w) a
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (((isTest x).partialDeriv a).memLp.toLp _)
      (((isTest y).partialDeriv a).memLp.toLp _), ((isTest x).partialDeriv a).memLp.coeFn_toLp,
      ((isTest y).partialDeriv a).memLp.coeFn_toLp, ((isTest (x+y)).partialDeriv a).memLp.coeFn_toLp]
      with w hw hx hy hz
    rw [hw, hz, h, Pi.add_apply, Pi.add_apply, hx, hy]
  map_smul' c x := by
    have h : partialDeriv a (c • x).val = c • partialDeriv a x.val := by
      funext w
      change partialDeriv a (c • x.val) w = _
      simp [partialDeriv, fderiv_const_smul ((isTest x).smooth.differentiable (by simp) w)]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (((isTest x).partialDeriv a).memLp.toLp _),
      ((isTest x).partialDeriv a).memLp.coeFn_toLp, ((isTest (c • x)).partialDeriv a).memLp.coeFn_toLp]
      with w hw hx hz
    rw [RingHom.id_apply, hw, hz, h, Pi.smul_apply, Pi.smul_apply, hx]

lemma exists_gradient_vector (a : Fin 3) (v : SpatialL2) {C : ℝ}
    (h : ∀ x, ‖inner ℂ v (dJ a x)‖ ≤ C * ‖J x‖) :
    ∃ w : SpatialL2, ∀ x, inner ℂ (dJ a x) v = -inner ℂ (J x) w := by
  let e := LinearEquiv.ofInjective J J_injective
  let l := (innerSL ℂ v).toLinearMap.comp ((dJ a).comp e.symm.toLinearMap)
  have hl : ∀ y, ‖l y‖ ≤ C * ‖y‖ := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change ‖inner ℂ v (dJ a (e.symm (e x)))‖ ≤ _
    rw [e.symm_apply_apply]
    exact h x
  obtain ⟨L, hL, -⟩ := exists_extension_norm_eq (LinearMap.range J) (l.mkContinuous C hl)
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℂ SpatialL2).surjective L
  refine ⟨-w, fun x => ?_⟩
  have h1 : inner ℂ w (J x) = inner ℂ v (dJ a x) := by
    have hs := hL (e x)
    rw [← hw] at hs
    change inner ℂ w (J x) = inner ℂ v (dJ a (e.symm (e x))) at hs
    rwa [e.symm_apply_apply] at hs
  rw [inner_neg_right, neg_neg, ← inner_conj_symm (dJ a x) v, ← h1, inner_conj_symm]

lemma J_orthogonal : (LinearMap.range J)ᗮ = ⊥ := by
  refine bot_unique fun v hv => ?_
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp v).locallyIntegrable one_le_two) fun η hη hc => ?_
  have ht : IsTest η := ⟨hη,hc⟩
  let x : tests := ⟨_, ht.clm Complex.ofRealCLM⟩
  rw [← ht.inner_toLp (𝕜 := ℂ) (y := v) .rfl]
  exact hv (J x) ⟨x, rfl⟩

open InnerProductSpace in
lemma exists_test_basis :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ SpatialL2), ∀ i, b i ∈ LinearMap.range J := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology SpatialL2 := inferInstance
  let V := LinearMap.range J
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq V
  let v := V.subtypeL ∘ w
  let q := gramSchmidtNormed ℂ v
  let ι := {i : ℕ | q i ≠ 0}
  let y : ι → SpatialL2 := fun i => q i
  have hy : Orthonormal ℂ y := gramSchmidtNormed_orthonormal' v
  have hq : Submodule.span ℂ (Set.range q) = Submodule.span ℂ (Set.range v) :=
    (span_gramSchmidtNormed_range v).trans (span_gramSchmidt ℂ v)
  let S := Submodule.span ℂ (Set.range y)
  have hle : Submodule.span ℂ (Set.range v) ≤ S := by
    rw [← hq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : q i = 0
    · exact h ▸ S.zero_mem
    · exact Submodule.subset_span ⟨⟨i,h⟩, rfl⟩
  have hd : V ≤ S.topologicalClosure := by
    intro z hz
    have h := mem_closure_image V.subtypeL.continuous.continuousAt (hw ⟨z,hz⟩)
    rw [← Set.range_comp] at h
    exact closure_mono (show Set.range v ⊆ (S : Set SpatialL2) from fun _ hx =>
      hle (Submodule.subset_span hx)) h
  have hz : Sᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure S]
    exact bot_unique ((Submodule.orthogonal_le hd).trans J_orthogonal.le)
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hy hz, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hV : Submodule.span ℂ (Set.range q) ≤ V := by
    rw [hq]
    exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact (w j).property)
  exact hV (Submodule.subset_span ⟨i.val,rfl⟩)

end ReducedKinetic

namespace FockEnsemble.Gradient

open ReducedKinetic

variable {Γ : FockEnsemble} {N : ℝ} {Y : DensityMatrix ℂ N}
  (G : Γ.Gradient)

lemma exists_orbital_derivative (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (a : Fin 3) (ha : G.directionalMass a ≠ ∞) (i : ℕ) (hi : Y.occupation i ≠ 0) :
    ∃ w : SpatialL2, ∀ x : tests, (∫ y, inner ℂ (partialDeriv a x.val y) (Y.orbital i y)) =
      -inner ℂ (J x) w := by
  let v := (Y.memLp i hi).toLp _
  have hp := lt_of_le_of_ne (Y.occupation_nonneg i) (Ne.symm hi)
  have hb (x : tests) :
      ‖inner ℂ v (dJ a x)‖ ≤ Real.sqrt ((G.directionalMass a).toReal / Y.occupation i) * ‖J x‖ := by
    have hn := (isTest x).memLp
    have hs := h.probe_hasSum hΓ ((isTest x).partialDeriv a).memLp
    have he : inner ℂ (dJ a x) v = ∫ y, inner ℂ (partialDeriv a x.val y) (Y.orbital i y) :=
      inner_eq_integral_of_ae ((isTest x).partialDeriv a).memLp.coeFn_toLp
        (Y.memLp i hi).coeFn_toLp
    have ht := le_hasSum hs i (fun k _ => mul_nonneg (Y.occupation_nonneg k) (sq_nonneg _))
    rw [← G.probe_eq a (isTest x), ← he, norm_inner_symm] at ht
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top) (G.probe_le a hn)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
      integral_norm_sq_eq_norm_toLp hn] at hm
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hp.le), div_mul_eq_mul_div,
      le_div_iff₀ hp, mul_comm]
    exact ht.trans hm
  obtain ⟨w, hw⟩ := exists_gradient_vector a v hb
  refine ⟨w, fun x => ?_⟩
  rw [← hw]
  exact (inner_eq_integral_of_ae ((isTest x).partialDeriv a).memLp.coeFn_toLp
    (Y.memLp i hi).coeFn_toLp).symm

lemma probe_congr (a : Fin 3) {u v : R3 → ℂ} (hu : MemLp u 2 volume) (he : u =ᵐ[volume] v) :
    G.probe a u = G.probe a v := by
  refine tsum_congr fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  refine congrArg ((Γ.weight k : ℝ≥0∞) * ·) (tsum_congr fun n => congrArg ENNReal.ofReal ?_)
  cases n with
  | zero => simp [gradientProbe]
  | succ n =>
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
    have hf := (G.weak k hk _ σ).memLp_gradient (j,a)
    rw [rankOneSlot_eq_sliceOverlap hu hf, rankOneSlot_eq_sliceOverlap (hu.ae_eq he) hf]
    have hov : sliceOverlap u j (G.D k (n+1) σ (j,a)) =
        sliceOverlap v j (G.D k (n+1) σ (j,a)) := by
      funext z
      exact integral_congr_ae (he.mono fun y hy => by simp only [hy])
    rw [hov]

private lemma basis_trace {ι : Type} (b : HilbertBasis ι ℂ SpatialL2) (w : SpatialL2) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) w‖ ^ 2)) = ENNReal.ofReal (‖w‖ ^ 2) := by
  have h : HasSum (fun i => ‖inner ℂ (b i) w‖ ^ 2) (‖w‖ ^ 2) := by
    have he : (inner ℂ w w).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [← he]
    refine (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner w w)).congr_fun fun i => ?_
    change _ = (inner ℂ w (b i) * inner ℂ (b i) w).re
    rw [← inner_conj_symm w (b i), mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]

theorem orbital_trace (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (a : Fin 3) (w : ℕ → SpatialL2) (hw : ∀ i, Y.occupation i ≠ 0 → ∀ x : tests,
      (∫ y, inner ℂ (partialDeriv a x.val y) (Y.orbital i y)) = -inner ℂ (J x) (w i)) :
    (∑' i, ENNReal.ofReal (Y.occupation i) * ENNReal.ofReal (‖w i‖ ^ 2)) =
      G.directionalMass a := by
  obtain ⟨ι,b,hb⟩ := exists_test_basis
  have : Countable ι := ReducedProbe.basis_countable b
  rw [← G.probe_trace b a]
  simp_rw [← basis_trace b, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  obtain ⟨x, hx⟩ := hb k
  have he : b k =ᵐ[volume] x.val := by
    rw [← hx]
    exact (isTest x).memLp.coeFn_toLp
  rw [G.probe_congr a (Lp.memLp _) he, G.probe_eq a (isTest x),
    h.rankOneExpectation hΓ ((isTest x).partialDeriv a).memLp]
  refine tsum_congr fun i => ?_
  by_cases hi : Y.occupation i = 0
  · simp [hi]
  rw [hw i hi x, hx, norm_neg]

/-- The finite directional masses of the original ensemble give exactly
the kinetic energy of its natural orbitals. No sector smoothness is required. -/
theorem hasKineticEnergy (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hfin : ∀ a, G.directionalMass a ≠ ∞) :
    Y.HasKineticEnergy (1 / 2 * ∑ a, (G.directionalMass a).toReal) := by
  choose! w hw using fun i (hi : Y.occupation i ≠ 0) (a : Fin 3) =>
    G.exists_orbital_derivative h hΓ a (hfin a) i hi
  have hs (a : Fin 3) : HasSum (fun i => Y.occupation i * ‖w i a‖ ^ 2)
      (G.directionalMass a).toReal := by
    have hsum := G.orbital_trace h hΓ a (fun i => w i a) (fun i hi => hw i hi a)
    have hx := ENNReal.hasSum_toReal (hsum ▸ hfin a :
      (∑' i, ENNReal.ofReal (Y.occupation i) * ENNReal.ofReal (‖w i a‖ ^ 2)) ≠ ∞)
    rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), hsum] at hx
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Y.occupation_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] using hx
  refine ⟨fun i a => w i a, fun i hi => ⟨Y.memLp i hi, fun a => Lp.memLp _, ?_⟩, ?_⟩
  · intro η hη a
    let x : tests := ⟨_, hη.clm Complex.ofRealCLM⟩
    have hd (y) : partialDeriv a x.val y = Complex.ofReal (partialDeriv a η y) :=
      partialDeriv_clm Complex.ofRealCLM (hη.smooth.differentiable (by simp) y) a
    have he := hw i hi a x
    have hJ : J x = hη.toLp ℂ := rfl
    rw [hJ, hη.inner_toLp (y := w i a) .rfl] at he
    simpa only [hd, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm] using he
  · refine ((hasSum_sum fun a (_ : a ∈ Finset.univ) => hs a).mul_left (1 / 2)).congr_fun
      fun i => ?_
    rw [integral_finsetSum _ fun a _ => (Lp.memLp (w i a)).integrable_norm_pow two_ne_zero,
      ← Finset.mul_sum]
    simp_rw [fun a => integral_norm_sq_eq_norm_toLp (Lp.memLp (w i a)), Lp.toLp_coeFn]
    ring

end FockEnsemble.Gradient
end MolecularGround.Fractional
