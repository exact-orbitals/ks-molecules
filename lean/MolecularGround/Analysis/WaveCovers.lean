module

public import MolecularGround.Analysis.WaveDirections

/-!
# Families of functionals with decay against waves

`HasWaveDecay h𝒞 V K N R E` says that the functionals `R l` satisfy
`ρ^N |R l (cos (ρ η · x + θ) ⟨η, V x⟩^{2N} b)| ≤ C M E(l, ρ)` for test functions `b` with support
in `K` whose derivatives up to some order are at most `M`. It is enough to prove this near every
point of `K` (`hasWaveDecay_of_local`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 K : Set (EuclideanSpace ℝ ι)} {Λ : Type*}

/-- Decay against waves for the amplitudes `⟨η, V x⟩^{2N} b`. -/
def HasWaveDecay (h𝒞 : IsOpen 𝒞) (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (K : Set (EuclideanSpace ℝ ι)) (N : ℕ) (R : Λ → OpenTest 𝒞 →ₗ[ℝ] ℂ) (E : Λ → ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ l, ∀ η : EuclideanSpace ℝ ι, ‖η‖ ≤ 1 → ∀ ρ ≥ 0,
    ∀ (θ : ℝ) (b : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, b x = 0) → DerivBound k M b →
      ρ ^ N * ‖R l (((OpenTest.phase h𝒞 V η ^ (2 * N)) b).mulWave (ρ • η) θ)‖ ≤ C * M * E l ρ

omit [DecidableEq ι] in
/-- Factors commute with the products with waves and with the amplitudes. -/
lemma OpenTest.mul_phase_mulWave (h𝒞 : IsOpen 𝒞) (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞) (η κ : EuclideanSpace ℝ ι) (θ : ℝ)
    (n : ℕ) (b : OpenTest 𝒞) :
    OpenTest.mul h𝒞 hf (((OpenTest.phase h𝒞 V η ^ n) b).mulWave κ θ) =
      ((OpenTest.phase h𝒞 V η ^ n) (OpenTest.mul h𝒞 hf b)).mulWave κ θ := by
  refine OpenTest.ext_of_mem fun x _ => ?_
  simp only [OpenTest.mul_apply, OpenTest.mulWave_apply, OpenTest.phase_pow_apply]
  ring

namespace HasWaveDecay

variable {h𝒞 : IsOpen 𝒞} {V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {N : ℕ}
  {R R' : Λ → OpenTest 𝒞 →ₗ[ℝ] ℂ} {E E' : Λ → ℝ → ℝ}

lemma mono (h1 : HasWaveDecay h𝒞 V K N R E) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ l, ∀ ρ ≥ 0, E l ρ ≤ c * E' l ρ) : HasWaveDecay h𝒞 V K N R E' := by
  obtain ⟨k, C, hC, h2⟩ := h1
  refine ⟨k, C * c, by positivity, fun l η hη ρ hρ θ b M hb hM =>
    (h2 l η hη ρ hρ θ b M hb hM).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hE l ρ hρ) (mul_nonneg hC hM.nonneg)).trans (le_of_eq ?_)
  ring

lemma congr (h1 : HasWaveDecay h𝒞 V K N R E) (h2 : ∀ l a, R' l a = R l a) :
    HasWaveDecay h𝒞 V K N R' E := by
  obtain ⟨k, C, hC, h1⟩ := h1
  exact ⟨k, C, hC, fun l η hη ρ hρ θ b M hb hM => by
    rw [h2]
    exact h1 l η hη ρ hρ θ b M hb hM⟩

lemma sub (h1 : HasWaveDecay h𝒞 V K N R E) (h2 : HasWaveDecay h𝒞 V K N R' E) :
    HasWaveDecay h𝒞 V K N (fun l => R l - R' l) E := by
  obtain ⟨k, C, hC, h1⟩ := h1
  obtain ⟨k', C', hC', h2⟩ := h2
  refine ⟨max k k', C + C', by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  rw [LinearMap.sub_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add (h1 l η hη ρ hρ θ b M hb (hM.antitone (le_max_left _ _)))
    (h2 l η hη ρ hρ θ b M hb (hM.antitone (le_max_right _ _)))).trans (le_of_eq (by ring))

/-- Factors that depend on `l`. -/
lemma comp_mul (h1 : HasWaveDecay h𝒞 V K N R E) {f : Λ → EuclideanSpace ℝ ι → ℝ}
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) 𝒞) {φ : Λ → ℝ} (hfφ : ∀ k, ∃ C, 0 ≤ C ∧ ∀ l,
      ∀ (b : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, b x = 0) → DerivBound k M b →
        DerivBound k (C * φ l * M) (OpenTest.mul h𝒞 (hf l) b)) :
    HasWaveDecay h𝒞 V K N (fun l => R l ∘ₗ OpenTest.mul h𝒞 (hf l)) fun l ρ => φ l * E l ρ := by
  obtain ⟨k, C, hC, h1⟩ := h1
  obtain ⟨C', hC', h2⟩ := hfφ k
  refine ⟨k, C * C', by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  rw [LinearMap.comp_apply, OpenTest.mul_phase_mulWave]
  refine (h1 l η hη ρ hρ θ _ _ (fun x hx => by rw [OpenTest.mul_apply, hb x hx, mul_zero])
    (h2 l b M hb hM)).trans (le_of_eq (by ring))

end HasWaveDecay

/-- **Bounds for the derivatives along a field give decay against waves.** -/
theorem hasWaveDecay_of_along (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    {V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {R : Λ → OpenTest 𝒞 →ₗ[ℝ] ℂ} {g : Λ → ℝ}
    (hg : ∀ l, 0 < g l) (N : ℕ) (h : ∀ j ≤ N, ∃ C, 0 ≤ C ∧ ∀ l, ∀ (a : OpenTest 𝒞) (M : ℝ),
      (∀ x ∉ K, a x = 0) → (∀ x, |a x| ≤ M) →
        ‖R l ((OpenTest.along h𝒞 V ^ j) a)‖ ≤ C * g l * M) :
    HasWaveDecay h𝒞 V K N R fun l _ => g l := by
  have h1 : ∀ j, ∃ C, 0 ≤ C ∧ (j ≤ N → ∀ l, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) →
      (∀ x, |a x| ≤ M) → ‖R l ((OpenTest.along h𝒞 V ^ j) a)‖ ≤ C * g l * M) := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨C, hC, h1⟩ := h j hj
      exact ⟨C, hC, fun _ => h1⟩
    · exact ⟨0, le_rfl, fun h => (hj h).elim⟩
  choose C hC h1 using h1
  set c := 1 + ∑ j ∈ Finset.range (N + 1), C j with hc
  have hc0 : 0 < c := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (N + 1)) => hC j
    positivity
  obtain ⟨k, C₁, hC₁, h2⟩ := exists_along_wave_le h𝒞 hK hK𝒞 V N N 0 (by omega)
  refine ⟨k, C₁ * c, by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  have hκ : 0 < c * g l := mul_pos hc0 (hg l)
  have h3 := h2 ((c * g l)⁻¹ • R l) (fun j hj a M' ha hM' => by
    rw [LinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hκ.le, inv_mul_le_iff₀ hκ]
    refine (h1 j hj l a M' ha hM').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (hg l).le) ((abs_nonneg _).trans (hM' 0)))
    have := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith) η hη ρ hρ θ b M hb hM
  rw [pow_zero, one_apply_eq_self, LinearMap.smul_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg hκ.le, mul_left_comm, inv_mul_le_iff₀ hκ] at h3
  exact h3.trans (le_of_eq (by ring))

/-! ## Averages over dilations -/

/-- The average of `R (l + s)` over `0 ≤ s ≤ 1` with the weight `φ s`. -/
def averageL (R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ) (hR : ∀ a, Continuous fun l => R l a) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (l : ℝ) : OpenTest 𝒞 →ₗ[ℝ] ℂ where
  toFun a := ∫ s in (0 : ℝ)..1, φ s • R (l + s) a
  map_add' a b := by
    have h1 : ∀ a, IntervalIntegrable (fun s => φ s • R (l + s) a) volume 0 1 := fun a =>
      (hφ.smul ((hR a).comp (continuous_const.add continuous_id))).intervalIntegrable _ _
    simp only [map_add, smul_add]
    exact intervalIntegral.integral_add (h1 a) (h1 b)
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply, smul_comm _ c]
    exact intervalIntegral.integral_smul c _

omit [DecidableEq ι] in
lemma averageL_apply {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ} (hR : ∀ a, Continuous fun l => R l a) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (l : ℝ) (a : OpenTest 𝒞) :
    averageL R hR hφ l a = ∫ s in (0 : ℝ)..1, φ s • R (l + s) a := rfl

lemma averageL_sub {R R' : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ} (hR : ∀ a, Continuous fun l => R l a)
    (hR' : ∀ a, Continuous fun l => R' l a) (h : ∀ a, Continuous fun l => (R l - R' l) a)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (l : ℝ) (a : OpenTest 𝒞) :
    averageL (fun l => R l - R' l) h hφ l a = averageL R hR hφ l a - averageL R' hR' hφ l a := by
  have h1 : ∀ {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ}, (∀ a, Continuous fun l => R l a) →
      IntervalIntegrable (fun s => φ s • R (l + s) a) volume 0 1 := fun hR =>
    (hφ.smul ((hR a).comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  rw [averageL_apply, averageL_apply, averageL_apply,
    ← intervalIntegral.integral_sub (h1 hR) (h1 hR')]
  simp only [LinearMap.sub_apply, smul_sub]

omit [DecidableEq ι] in
lemma norm_averageL_le {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ} (hR : ∀ a, Continuous fun l => R l a)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {W : ℝ} (hW : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ s| ≤ W) {l B : ℝ}
    {a : OpenTest 𝒞} (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖R (l + s) a‖ ≤ B) :
    ‖averageL R hR hφ l a‖ ≤ W * B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => φ s • R (l + s) a) (C := W * B) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      have h2 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hW s h2) (hB s h2) (norm_nonneg _) ((abs_nonneg _).trans (hW s h2))
  rwa [sub_zero, abs_one, mul_one] at h1

lemma HasWaveDecay.average {h𝒞 : IsOpen 𝒞} {V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {N : ℕ}
    {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ} (hR : ∀ a, Continuous fun l => R l a) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {E : ℝ → ℝ → ℝ}
    (h1 : HasWaveDecay h𝒞 V K N (fun l : Set.Ici (0 : ℝ) => R l) fun l => E l) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ l ≥ 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ρ ≥ 0, E (l + s) ρ ≤ c * E l ρ) :
    HasWaveDecay h𝒞 V K N (fun l : Set.Ici (0 : ℝ) => averageL R hR hφ l) fun l => E l := by
  obtain ⟨k, C, hC, h2⟩ := h1
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hφ.continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 (by simp))
  refine ⟨k, C * W * c, by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  have hM0 := hM.nonneg
  have h4 : 0 ≤ ρ ^ N := pow_nonneg hρ N
  have h5 : ∀ (Q : OpenTest 𝒞 →ₗ[ℝ] ℂ) a, ρ ^ N * ‖Q a‖ = ‖Q (ρ ^ N • a)‖ := fun Q a => by
    rw [map_smul, norm_smul, Real.norm_of_nonneg h4]
  rw [h5]
  refine (norm_averageL_le hR hφ hW (B := C * M * (c * E l ρ)) fun s hs => ?_).trans
    (le_of_eq (by ring))
  have hl : 0 ≤ (l : ℝ) := l.2
  have h6 := h2 ⟨l + s, add_nonneg hl hs.1⟩ η hη ρ hρ θ b M hb hM
  rw [h5] at h6
  exact h6.trans (mul_le_mul_of_nonneg_left (hE l hl s hs ρ hρ) (by positivity))

/-- **Integration by parts in the scale.** -/
lemma averageL_along {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ}
    (hR : ∀ a, Continuous fun l => R l a)
    (hT : ∀ a l, 0 ≤ l → HasDerivAt (fun l => R l a) (-R l (T a)) l) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ1 : tsupport φ ⊆ Set.Ioo 0 1) (i : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (a : OpenTest 𝒞) : averageL R hR hφ.continuous l ((T ^ i) a) =
      averageL R hR (hφ.continuous_iteratedDeriv i (by simp)) l a := by
  induction i generalizing a with
  | zero => simp only [pow_zero, one_apply_eq_self, iteratedDeriv_zero]
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, averageL_apply, averageL_apply]
    have h1 : ∀ s ∉ Set.Ioo (0 : ℝ) 1, iteratedDeriv i φ s = 0 := fun s hs => by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
      by_contra h2
      exact hs (hφ1 (support_iteratedFDeriv_subset i (Function.mem_support.2 h2)))
    have h2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (iteratedDeriv i φ)
        (iteratedDeriv (i + 1) φ s) s := fun s _ => by
      rw [iteratedDeriv_succ]
      exact ((hφ.differentiable_iteratedDeriv i
        (by exact_mod_cast WithTop.coe_lt_top _)) s).hasDerivAt
    have h3 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => R (l + s) a) (-R (l + s) (T a)) s :=
      fun s hs => by
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact (hT a (l + s) (add_nonneg hl hs.1)).comp_const_add l s
    have h4 := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      (fun s hs => (h2 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h3 s hs).continuousAt.continuousWithinAt)
      (fun s hs => h2 s (Set.Ioo_subset_Icc_self hs))
      (fun s hs => h3 s (Set.Ioo_subset_Icc_self hs))
      ((hφ.continuous_iteratedDeriv (i + 1) (by simp)).intervalIntegrable 0 1)
      (((hR (T a)).comp (continuous_const.add continuous_id)).neg.intervalIntegrable 0 1)
    rw [h1 0 (by simp), h1 1 (by simp), zero_smul, zero_smul, sub_zero, zero_sub] at h4
    simp only [smul_neg, intervalIntegral.integral_neg] at h4
    exact neg_injective h4

/-- **The dilations.** -/
theorem hasWaveDecay_dilations (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    {V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {R : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ}
    (hR : ∀ a, Continuous fun l => R l a)
    (hT : ∀ a l, 0 ≤ l → HasDerivAt (fun l => R l a) (-R l (OpenTest.along h𝒞 V a)) l) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ1 : tsupport φ ⊆ Set.Ioo 0 1) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ l ≥ 0, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → (∀ x, |a x| ≤ M) →
      ‖R l a‖ ≤ C * Real.exp (B * l) * M) (N : ℕ) :
    HasWaveDecay h𝒞 V K N (fun l : Set.Ici (0 : ℝ) => averageL R hR hφ.continuous l)
      fun l _ => Real.exp (B * l) := by
  refine hasWaveDecay_of_along h𝒞 hK hK𝒞 (fun l => Real.exp_pos _) N fun j _ => ?_
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (hφ.continuous_iteratedDeriv j (by simp)).continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 (by simp))
  refine ⟨W * (C * Real.exp B), by positivity, fun l a M ha hM => ?_⟩
  have hl : (0 : ℝ) ≤ l := l.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [averageL_along hR hT hφ hφ1 j hl]
  refine (norm_averageL_le hR _ hW (B := C * (Real.exp B * Real.exp (B * l)) * M)
    fun s hs => (h (l + s) (add_nonneg hl hs.1) a M ha hM).trans ?_).trans (le_of_eq (by ring))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hM0
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [hs.2])

/-- **Decay against waves is a local property.** -/
theorem hasWaveDecay_of_local (h𝒞 : IsOpen 𝒞) (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) (N : ℕ) {R : Λ → OpenTest 𝒞 →ₗ[ℝ] ℂ} {E : Λ → ℝ → ℝ}
    (h : ∀ X ∈ K, ∃ r > 0, HasWaveDecay h𝒞 V (K ∩ Metric.closedBall X r) N R E) :
    HasWaveDecay h𝒞 V K N R E := by
  have h1 : ∃ (χ : EuclideanSpace ℝ ι → ℝ) (hχ : ContDiffOn ℝ ∞ χ 𝒞), (∀ x ∈ K, χ x = 1) ∧
      HasWaveDecay h𝒞 V K N (fun l => R l ∘ₗ OpenTest.mul h𝒞 hχ) E := by
    refine hK.induction_on (p := fun S => ∃ (χ : EuclideanSpace ℝ ι → ℝ) (hχ : ContDiffOn ℝ ∞ χ 𝒞),
      (∀ x ∈ S, χ x = 1) ∧ HasWaveDecay h𝒞 V K N (fun l => R l ∘ₗ OpenTest.mul h𝒞 hχ) E)
      ?_ ?_ ?_ ?_
    · refine ⟨fun _ => 0, contDiffOn_const, fun _ h => h.elim, 0, 0, le_rfl,
        fun l η _ ρ _ θ b M _ _ => ?_⟩
      have h2 : ∀ a : OpenTest 𝒞, OpenTest.mul h𝒞 (contDiffOn_const (c := (0 : ℝ))) a = 0 :=
        fun a => OpenTest.ext_of_mem fun x _ => by simp
      rw [LinearMap.comp_apply, h2, map_zero, norm_zero]
      simp
    · rintro S T hST ⟨χ, hχ, h2, h3⟩
      exact ⟨χ, hχ, fun x hx => h2 x (hST hx), h3⟩
    · rintro S T ⟨χ, hχ, h2, k, C, hC, h3⟩ ⟨ψ, hψ, h4, k', C', hC', h5⟩
      have h6 : ContDiffOn ℝ ∞ (fun x => 1 - χ x) 𝒞 := contDiffOn_const.sub hχ
      refine ⟨fun x => χ x + ψ x * (1 - χ x), hχ.add (hψ.mul h6), fun x hx => ?_, ?_⟩
      · rcases hx with hx | hx
        · change χ x + ψ x * (1 - χ x) = 1
          rw [h2 x hx, sub_self, mul_zero, add_zero]
        · change χ x + ψ x * (1 - χ x) = 1
          rw [h4 x hx]
          ring
      · obtain ⟨C₁, hC₁, h7⟩ := exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k' h6
        refine ⟨max k k', C + C' * C₁, by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
        have h8 : ∀ a : OpenTest 𝒞, OpenTest.mul h𝒞 (hχ.add (hψ.mul h6)) a =
            OpenTest.mul h𝒞 hχ a + OpenTest.mul h𝒞 hψ (OpenTest.mul h𝒞 h6 a) := fun a =>
          OpenTest.ext_of_mem fun x _ => by
            simp only [OpenTest.mul_apply, OpenTest.add_apply]
            ring
        rw [LinearMap.comp_apply, h8, map_add, OpenTest.mul_phase_mulWave h𝒞 V h6]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
        rw [mul_add]
        refine (add_le_add (h3 l η hη ρ hρ θ b M hb (hM.antitone (le_max_left _ _)))
          (h5 l η hη ρ hρ θ _ (C₁ * M) (fun x hx => by rw [OpenTest.mul_apply, hb x hx, mul_zero])
            (h7 b M b.smooth hb (hM.antitone (le_max_right _ _))))).trans (le_of_eq (by ring))
    · intro X hX
      obtain ⟨r, hr, k, C, hC, h2⟩ := h X hX
      let χ : ContDiffBump X := ⟨r / 2, r, by positivity, by linarith⟩
      refine ⟨Metric.closedBall X (r / 2), mem_nhdsWithin_of_mem_nhds
        (Metric.closedBall_mem_nhds X (by positivity)), χ, χ.contDiff.contDiffOn,
          fun x hx => χ.one_of_mem_closedBall hx, ?_⟩
      obtain ⟨C₁, hC₁, h3⟩ := exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k
        (χ.contDiff (n := ⊤)).contDiffOn
      refine ⟨k, C * C₁, by positivity, fun l η hη ρ hρ θ b M hb hM => ?_⟩
      rw [LinearMap.comp_apply, OpenTest.mul_phase_mulWave]
      refine (h2 l η hη ρ hρ θ _ (C₁ * M) (fun x hx => ?_) (h3 b M b.smooth hb hM)).trans
        (le_of_eq (by ring))
      rw [OpenTest.mul_apply]
      by_cases hxK : x ∈ K
      · rw [χ.zero_of_le_dist (le_of_lt ?_), zero_mul]
        by_contra h4
        exact hx ⟨hxK, not_lt.1 h4⟩
      · rw [hb x hxK, mul_zero]
  obtain ⟨χ, hχ, h2, k, C, hC, h3⟩ := h1
  refine ⟨k, C, hC, fun l η hη ρ hρ θ b M hb hM => ?_⟩
  have h4 := h3 l η hη ρ hρ θ b M hb hM
  have h5 : OpenTest.mul h𝒞 hχ b = b := OpenTest.ext_of_mem fun x _ => by
    rw [OpenTest.mul_apply]
    by_cases hx : x ∈ K
    · rw [h2 x hx, one_mul]
    · rw [hb x hx, mul_zero]
  rwa [LinearMap.comp_apply, OpenTest.mul_phase_mulWave, h5] at h4

end MolecularGround
