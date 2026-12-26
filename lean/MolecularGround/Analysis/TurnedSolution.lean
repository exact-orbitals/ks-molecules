module

public import MolecularGround.Analysis.RegionEquation
public import MolecularGround.Analysis.SlowElectron
public import MolecularGround.Analysis.TurnedForm

/-!
# The continued equation in turned coordinates

For a complex number `e` of modulus one and positive real part, the continued function at the scale
`e` solves the equation of the turned coordinates in an open region
(`IsFastContinuation.exists_isRegionSolution`).
-/

open MeasureTheory Set
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n}

lemma partialDeriv_comp_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {f : Config n → F} (hf : Differentiable ℝ f) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (fun y => f (rescale j a b y)) x =
      (if p.1 = j then b else a) • partialDeriv p f (rescale j a b x) := by
  have h1 : HasFDerivAt (rescale j a b) (rescaleL j a b).toContinuousLinearMap x :=
    (rescaleL j a b).toContinuousLinearMap.hasFDerivAt
  have h2 := (hf (rescale j a b x)).hasFDerivAt.comp x h1
  have h3 : rescale j a b (EuclideanSpace.single p 1) =
      (if p.1 = j then b else a) • EuclideanSpace.single p (1 : ℝ) := by
    ext k
    simp only [rescale_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hk : k = p
    · subst hk
      split_ifs <;> simp
    · simp [hk]
  change fderiv ℝ (f ∘ rescale j a b) x _ = _
  rw [h2.fderiv, partialDeriv, ← map_smul, ← h3]
  rfl

/-- Substitution of `rescale` in an integral. -/
lemma exists_integral_comp_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k : ℝ, ∀ F : Config n → ℂ, ∫ x, F (rescale j a b x) = k • ∫ x, F x := by
  refine ⟨(ENNReal.ofReal |(LinearMap.det (rescaleL j a b))⁻¹|).toReal, fun F => ?_⟩
  have h1 := map_rescale_restrict (j := j) ha hb univ
  have h2 : rescale j a b '' univ = univ := by
    rw [image_univ]
    exact (rescaleHomeo j ha hb).surjective.range_eq
  rw [h2, Measure.restrict_univ] at h1
  rw [← integral_smul_measure, ← h1]
  exact ((rescaleHomeo j ha hb).measurableEmbedding.integral_map F).symm

lemma memLp_comp_rescale_restrict {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : Config n → ℂ}
    {K : Set (Config n)} (hf : MemLp f 2 (volume.restrict (rescale j a b '' K))) :
    MemLp (fun x => f (rescale j a b x)) 2 (volume.restrict K) := by
  refine (rescaleHomeo j ha hb).measurableEmbedding.memLp_map_measure_iff.1 ?_
  change MemLp f 2 ((volume.restrict K).map (rescale j a b))
  rw [map_rescale_restrict ha hb]
  exact hf.smul_measure ENNReal.ofReal_ne_top

variable {mol : Molecule} {D c C t : ℝ} {Ψ : Config n → ℂ} {u : ℝ → Config n → ℂ}

lemma isOpen_fastRegion : IsOpen (fastRegion j c C t) := by
  have h1 := continuous_others (j := j).norm
  have h2 := fun i => continuous_pos (n := n) i
  have h3 : fastRegion j c C t = ({x | C < ‖pos x j‖} ∩ {x | C * ‖pos x j‖ < ‖others j x‖} ∩
      {x | C * (1 + |t|) ^ C < ‖others j x‖}) ∩ ((⋂ i, {x | i ≠ j → c * ‖others j x‖ < ‖pos x i‖}) ∩
        ⋂ i, ⋂ k, {x | i ≠ j ∧ k ≠ j ∧ k ≠ i → c * ‖others j x‖ < ‖pos x i - pos x k‖}) := by
    ext x
    simp only [fastRegion, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    grind
  have h4 : ∀ (q : Prop) {f : Config n → ℝ}, Continuous f →
      IsOpen {x | q → c * ‖others j x‖ < f x} := fun q f hf => by
    by_cases hq : q
    · simpa [hq] using isOpen_lt (h1.const_mul c) hf
    · simp [hq]
  rw [h3]
  exact (((isOpen_lt continuous_const (h2 j).norm).inter (isOpen_lt ((h2 j).norm.const_mul C)
    h1)).inter (isOpen_lt continuous_const h1)).inter
      ((isOpen_iInter_of_finite fun i => h4 _ (h2 i).norm).inter
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
          h4 _ ((h2 i).sub (h2 k)).norm))

/-- The continued function is square integrable on bounded parts of the region. -/
lemma IsFastContinuation.memLp_of_bounded (h : IsFastContinuation mol D j c C Ψ u) (hC : 1 ≤ C)
    (hD : 0 ≤ D) (t : ℝ) (N : ℕ) :
    MemLp (u t) 2 (volume.restrict (fastRegion j c C t ∩ {x | ‖others j x‖ ≤ 2 ^ N})) := by
  induction N with
  | zero =>
    have h1 : fastRegion j c C t ∩ {x | ‖others j x‖ ≤ 2 ^ 0} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨⟨h2, h3, -⟩, h4⟩ := hx
      rw [mem_ofPred_eq, pow_zero] at h4
      nlinarith
    rw [h1, Measure.restrict_empty]
    exact memLp_measure_zero
  | succ N ih =>
    have h1 := h.bound t (2 ^ N) (one_le_pow₀ one_le_two)
    set A := fastRegion j c C t ∩ {x | 2 ^ N ≤ ‖others j x‖ ∧ ‖others j x‖ ≤ 2 * 2 ^ N} with hA
    have h2 : MemLp (u t) 2 (volume.restrict A) := by
      have h3 : MemLp (fun x => Real.exp (D * ‖others j x‖) • u t x) 2 (volume.restrict A) :=
        h1.trans_lt ENNReal.ofReal_lt_top
      refine h3.of_le ((h.measurable t).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)) (.of_forall fun x => ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    refine (ih.add_measure h2).mono_measure ((Measure.restrict_mono (fun x hx => ?_) le_rfl).trans
      (Measure.restrict_union_le _ _))
    rcases le_total ‖others j x‖ (2 ^ N) with h4 | h4
    · exact .inl ⟨hx.1, h4⟩
    · exact .inr ⟨hx.1, h4, hx.2.trans_eq (by ring)⟩

lemma IsFastContinuation.memLp_of_isCompact (h : IsFastContinuation mol D j c C Ψ u) (hC : 1 ≤ C)
    (hD : 0 ≤ D) {K : Set (Config n)} (hK : IsCompact K) (hs : K ⊆ fastRegion j c C t) :
    MemLp (u t) 2 (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_others (j := j)).continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  have h1 : K ⊆ fastRegion j c C t ∩ {x | ‖others j x‖ ≤ 2 ^ N} :=
    fun x hx => ⟨hs hx, (hM x hx).trans hN.le⟩
  exact (h.memLp_of_bounded hC hD t N).mono_measure (Measure.restrict_mono h1 le_rfl)

/-- The region of the turned coordinates at the scale `e`. -/
def turnedRegion (j : Fin n) (c C : ℝ) (e : ℂ) : Set (Config n) :=
  stretch j e.re ⁻¹' fastRegion j c C (-e.im / e.re)

lemma isOpen_turnedRegion (e : ℂ) : IsOpen (turnedRegion j c C e) := by
  refine isOpen_fastRegion.preimage ?_
  have h1 : (stretch j e.re : Config n → Config n) = rescale j e.re 1 :=
    funext fun x => stretch_eq _ _
  rw [h1]
  exact continuous_rescale _ _

/-- The coefficients of the kinetic energy in turned coordinates. -/
def turnCoeff (j : Fin n) (e : ℂ) (p : Fin n × Fin 3) : ℂ := if p.1 = j then 1 else conj e ^ 2

lemma isTurnCoeff_turnCoeff (e : ℂ) (p : Fin n × Fin 3) : IsTurnCoeff e (turnCoeff j e p) := by
  unfold turnCoeff
  split_ifs
  exacts [.inl rfl, .inr rfl]

theorem IsFastContinuation.exists_isRegionSolution (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 ≤ D) {e : ℂ} (he : ‖e‖ = 1) (h0 : 0 < e.re) :
    ∃ U g, IsRegionSolution (turnedRegion j c C e) (turnCoeff j e) U (atScale j u e) g ∧
      ∀ x ∈ turnedRegion j c C e,
        ‖U x - ((D ^ 2 / 2 - mol.totalCharge / ‖pos x j‖ : ℝ) : ℂ)‖ ≤
          C * (1 / (e.re * ‖others j x‖) + 1 / ‖pos x j‖ ^ 2) := by
  obtain ⟨g, W, hs⟩ := h.solution (-e.im / e.re)
  set ϑ := e.re with hϑ
  set t := -e.im / ϑ with ht
  have hϑ0 : ϑ ≠ 0 := h0.ne'
  have e1 : ∀ x : Config n, stretch j ϑ x = rescale j ϑ 1 x := fun x => stretch_eq _ _
  have e2 : ∀ x : Config n, rescale j ϑ⁻¹ 1 (rescale j ϑ 1 x) = x := fun x => by
    rw [rescale_rescale, inv_mul_cancel₀ hϑ0, one_mul, rescale_one]
  have e3 : ∀ x : Config n, rescale j ϑ 1 (rescale j ϑ⁻¹ 1 x) = x := fun x => by
    rw [rescale_rescale, mul_inv_cancel₀ hϑ0, one_mul, rescale_one]
  obtain ⟨k, hk⟩ := exists_integral_comp_rescale (n := n) (j := j) hϑ0 one_ne_zero
  -- A test function in the old coordinates.
  have t1 : ∀ {η : Config n → ℝ}, IsTest η → tsupport η ⊆ turnedRegion j c C e →
      IsTest (fun x => η (rescale j ϑ⁻¹ 1 x)) ∧
        tsupport (fun x => η (rescale j ϑ⁻¹ 1 x)) ⊆ fastRegion j c C t := by
    intro η hη hηs
    refine ⟨⟨hη.smooth.comp (rescaleL j ϑ⁻¹ 1).toContinuousLinearMap.contDiff,
      hη.compact.comp_homeomorph (rescaleHomeo j (inv_ne_zero hϑ0) one_ne_zero)⟩, fun x hx => ?_⟩
    have h1 : rescale j ϑ⁻¹ 1 x ∈ tsupport η :=
      tsupport_comp_subset_preimage η (continuous_rescale ϑ⁻¹ 1) hx
    have h2 := hηs h1
    rw [turnedRegion, mem_preimage, ← hϑ, e1, e3] at h2
    exact h2
  have t2 : ∀ {η : Config n → ℝ}, IsTest η → ∀ p x,
      partialDeriv p (fun x => η (rescale j ϑ⁻¹ 1 x)) (rescale j ϑ 1 x) =
        (if p.1 = j then 1 else ϑ⁻¹) * partialDeriv p η x := fun hη p x => by
    rw [partialDeriv_comp_rescale (hη.smooth.differentiable (by simp)), e2, smul_eq_mul]
  have m1 : ∀ {K : Set (Config n)}, IsCompact K → K ⊆ turnedRegion j c C e →
      IsCompact (rescale j ϑ 1 '' K) ∧ rescale j ϑ 1 '' K ⊆ fastRegion j c C t := by
    refine fun hK hKs => ⟨hK.image (continuous_rescale ϑ 1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hKs hx
    rwa [turnedRegion, mem_preimage, ← hϑ, e1] at this
  have c1 : ((1 - (t : ℂ) * Complex.I) ^ 2)⁻¹ = conj e ^ 2 * (ϑ : ℂ) ^ 2 := by
    have h1 : (ϑ : ℂ) * (1 - t * Complex.I) = e := by
      apply Complex.ext
      · simp [hϑ]
      · simp [ht, mul_div_cancel₀ _ hϑ0]
    have h2 : e * conj e = 1 := by rw [Complex.mul_conj', he]; simp
    have h3 : (1 - (t : ℂ) * Complex.I) ^ 2 * (conj e ^ 2 * (ϑ : ℂ) ^ 2) = 1 := by
      calc _ = ((ϑ : ℂ) * (1 - t * Complex.I)) ^ 2 * conj e ^ 2 := by ring
        _ = (e * conj e) ^ 2 := by rw [h1]; ring
        _ = 1 := by rw [h2, one_pow]
    exact inv_eq_of_mul_eq_one_right h3
  have ec : (ϑ : ℂ) ≠ 0 := by exact_mod_cast hϑ0
  have e4 : ∀ x : Config n, atScale j u e x = u t (rescale j ϑ 1 x) := fun x => by
    rw [atScale, stretch_eq]
  refine ⟨fun x => W (rescale j ϑ 1 x) + (1 / 2 * D ^ 2 : ℝ),
    fun p x => (if p.1 = j then 1 else (ϑ : ℂ)) * g p (rescale j ϑ 1 x), ?_, ?_⟩
  · refine ⟨fun K hK hKs => ?_, fun K hK hKs p => ?_, fun η hη hηs p => ?_, ?_, fun K hK hKs => ?_,
      fun η hη hηs => ?_⟩
    · obtain ⟨k1, k2⟩ := m1 hK hKs
      simp only [funext e4]
      exact memLp_comp_rescale_restrict hϑ0 one_ne_zero (h.memLp_of_isCompact hC hD k1 k2)
    · obtain ⟨k1, k2⟩ := m1 hK hKs
      exact (memLp_comp_rescale_restrict hϑ0 one_ne_zero
        (hs.memLp_gradient _ k1 k2 p)).const_mul _
    · obtain ⟨k1, k2⟩ := t1 hη hηs
      have h1 := hs.weak _ k1 k2 p
      have h2 := hk fun x => partialDeriv p (fun x => η (rescale j ϑ⁻¹ 1 x)) x • u t x
      have h3 := hk fun x => η (rescale j ϑ⁻¹ 1 x) • g p x
      rw [h1, smul_neg, ← h3] at h2
      simp only [t2 hη, e2] at h2
      have h4 := congrArg (fun z : ℂ => (if p.1 = j then 1 else (ϑ : ℂ)) * z) h2
      beta_reduce at h4
      rw [mul_neg, ← integral_const_mul, ← integral_const_mul] at h4
      refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h4.trans
        (congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))))
      · simp only [e4, Complex.real_smul]
        split_ifs <;> push_cast <;> field_simp
      · simp only [Complex.real_smul]
        ring
    · refine AEStronglyMeasurable.add ?_ aestronglyMeasurable_const
      refine (rescaleHomeo j hϑ0 one_ne_zero).measurableEmbedding.aestronglyMeasurable_map_iff.1 ?_
      change AEStronglyMeasurable W ((volume.restrict _).map (rescale j ϑ 1))
      rw [map_rescale_restrict hϑ0 one_ne_zero]
      refine (hs.measurable.mono_measure (Measure.restrict_mono ?_ le_rfl)).smul_measure _
      rintro _ ⟨x, hx, rfl⟩
      rwa [turnedRegion, mem_preimage, ← hϑ, e1] at hx
    · obtain ⟨-, k2⟩ := m1 hK hKs
      refine ⟨C * (1 + 1) + |mol.totalCharge| + |1 / 2 * D ^ 2|, fun x hx => ?_⟩
      have h1 := k2 (mem_image_of_mem _ hx)
      have h2 := hs.energy_le _ h1
      set y := rescale j ϑ 1 x
      have r1 : 1 ≤ ‖pos y j‖ := hC.trans h1.1.le
      have r2 : 1 ≤ ‖others j y‖ := by nlinarith [h1.2.1]
      have r3 : C * (1 / ‖others j y‖ + 1 / ‖pos y j‖ ^ 2) ≤ C * (1 + 1) := by
        gcongr
        · exact (div_le_one (by linarith)).2 r2
        · exact (div_le_one (by positivity)).2 (one_le_pow₀ r1)
      have r4 : ‖((mol.totalCharge / ‖pos y j‖ : ℝ) : ℂ)‖ ≤ |mol.totalCharge| := by
        rw [Complex.norm_real, norm_div, norm_norm, Real.norm_eq_abs]
        exact div_le_self (abs_nonneg _) r1
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [Complex.norm_real, Real.norm_eq_abs]))
      calc ‖W y‖ = ‖(W y + (mol.totalCharge / ‖pos y j‖ : ℝ)) -
            (mol.totalCharge / ‖pos y j‖ : ℝ)‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (h2.trans r3) r4)
    · obtain ⟨k1, k2⟩ := t1 hη hηs
      have h1 := hs.equation _ k1 k2
      have h2 := hk fun x => (1 / 2 * ∑ p : Fin n × Fin 3,
        (if p.1 = j then 1 else ((1 - t * Complex.I) ^ 2)⁻¹) *
          (partialDeriv p (fun x => η (rescale j ϑ⁻¹ 1 x)) x * g p x) +
        (W x + (1 / 2 * D ^ 2 : ℝ)) * (η (rescale j ϑ⁻¹ 1 x) * u t x))
      rw [h1, smul_zero] at h2
      rw [← h2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [t2 hη, e2, e4, c1, turnCoeff]
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · push_cast
        ring
      · push_cast
        field_simp
  · intro x hx
    have h1 := hs.energy_le (rescale j ϑ 1 x) (by
      rwa [turnedRegion, mem_preimage, ← hϑ, e1] at hx)
    rw [others_rescale, pos_rescale_self, one_smul, norm_smul, Real.norm_of_nonneg h0.le] at h1
    refine le_of_eq_of_le (congrArg norm ?_) h1
    push_cast
    ring

end MolecularGround
