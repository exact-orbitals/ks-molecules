module

public import MolecularGround.Analysis.AxisSymmetry

/-!
# Words that the complex reflection fixes

The map `½(1 + σ)` with the complex reflection `σ` is a symmetry of the levels
(`isLevelSymmetry_symmetrization`), and `σ` fixes all words of a function that it fixes
(`IsWord.complexReflection_eq`). Since `σ` takes the coordinate `t` to `-t + p ξ`, the moments of
such a word with `ξ^m t` are multiples of those with `ξ^{m+1}` (`two_mul_moment_eq`). So their
leading coefficients at the second order are zero (`leadingMoment_eq_zero_of_symmetric`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b r : ℝ} {𝓐 𝓕 : Frame} {Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ} {z : ℂ} {u A G : R3 → ℂ}

/-- The map `½(1 + σ)`. -/
def symmetrization (𝓐 : Frame) (Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ) : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ) :=
  (1 / 2 : ℂ) • (LinearMap.id + complexReflection 𝓐 Λ)

section Level

variable (hO : OneElectronLevels)
  (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
  (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0)
include hO hax hΛ hz

/-- **`½(1 + σ)` is a symmetry of the levels.** -/
theorem isLevelSymmetry_symmetrization (hR : ReducedInverse) {ζ : Fin 3 → ℂ}
    (hζ : IsAxisForm 𝓐 z ζ) : IsLevelSymmetry mol ζ (symmetrization 𝓐 Λ) where
  level b hb u hu := by
    refine ⟨(levelFunctions mol b).smul_mem _ ((levelFunctions mol b).add_mem hu
      (hu.complexReflection hO hb hax hΛ)), ?_⟩
    change (1 / 2 : ℂ) * (u 0 + complexReflection 𝓐 Λ u 0) = u 0
    rw [complexReflection_zero hΛ]
    ring
  commutes b hb b' hb' k u v hu hv := by
    obtain ⟨P, R, hP⟩ := exists_isReducedPair hO hR mol hb'
    have hσ := hu.complexReflection hO hb hax hΛ
    have hmem : ∀ {u}, IsInLevel mol b u → u ∈ expDecaying := fun hu =>
      fastDecaying_le hb (hu.mem_fastDecaying hO hb)
    set U : expDecaying := mulPolynomial (linearFactor ζ ^ k) ⟨u, hmem hu⟩ with hU
    set U' : expDecaying := mulPolynomial (linearFactor ζ ^ k) ⟨_, hmem hσ⟩ with hU'
    have h1 : v = (P U).1 := (hP.isLevelPart_iff hO hb').1 (by
      rw [hU, mulPolynomial_pow]; exact hv)
    have h2 : complexReflection 𝓐 Λ v = (P U').1 := (hP.isLevelPart_iff hO hb').1 (by
      rw [hU', mulPolynomial_pow]
      exact IsLevelPart.complexReflection hO hb hax hΛ hζ hz hb' hu hv)
    have h3 : symmetrization 𝓐 Λ v = (P ((1 / 2 : ℂ) • (U + U'))).1 := by
      rw [map_smul, map_add]
      change (1 / 2 : ℂ) • (v + complexReflection 𝓐 Λ v) = (1 / 2 : ℂ) • ((P U).1 + (P U').1)
      rw [h2, ← h1]
    have h4 := (hP.isLevelPart_iff hO hb').2 h3
    convert h4 using 1
    funext y
    change _ = (1 / 2 : ℂ) * (U.1 y + U'.1 y)
    rw [hU, hU', mulPolynomial_pow, mulPolynomial_pow]
    change _ * ((1 / 2 : ℂ) * (u y + complexReflection 𝓐 Λ u y)) = _
    ring

lemma complexReflection_symmetrization (hb : b < 0) (hu : IsInLevel mol b u) :
    complexReflection 𝓐 Λ (symmetrization 𝓐 Λ u) = symmetrization 𝓐 Λ u := by
  change complexReflection 𝓐 Λ ((1 / 2 : ℂ) • (u + complexReflection 𝓐 Λ u)) =
    (1 / 2 : ℂ) • (u + complexReflection 𝓐 Λ u)
  rw [map_smul, map_add, complexReflection_complexReflection hO hb hax hΛ hz hu, add_comm]

/-- **All words of a function that `σ` fixes are fixed.** -/
theorem IsWord.complexReflection_eq (hR : ReducedInverse) (hζ : IsAxisForm 𝓐 z 𝓕.ζ)
    (hA : ∃ b < 0, IsInLevel mol b A) (h0 : complexReflection 𝓐 Λ A = A)
    (hG : IsWord mol 𝓕.ζ A G) : complexReflection 𝓐 Λ G = G := by
  induction hG with
  | base => exact h0
  | step b' u v g hb' hu hg hv ih =>
    obtain ⟨b, hb, hub⟩ := hu.isInLevel hA
    obtain ⟨P, R, hP⟩ := exists_isReducedPair hO hR mol hb'
    set U : expDecaying := ⟨u, fastDecaying_le hb (hub.mem_fastDecaying hO hb)⟩
    set W : expDecaying := mulPolynomial (linearFactor 𝓕.ζ) U
    have hW : W.1 = fun y : R3 => (∑ i, 𝓕.ζ i * y i) ^ 1 * u y := by
      rw [← mulPolynomial_pow 𝓕.ζ 1 U, pow_one]
    have h1 := (hP.isLevelPart_iff hO hb' (f := ((b : ℂ) - b') • W)).1
      ((IsInLevel.isLevelPart_derivative (u := U) hub hg 𝓕.ζ).1 hv)
    have h2 : IsLevelPart mol b' W.1 (P W).1 := (hP.isLevelPart_iff hO hb').2 rfl
    have h3 := (hP.isLevelPart_iff hO hb' (f := W)).1 (by
      rw [hW] at h2 ⊢
      have h4 := IsLevelPart.complexReflection hO hb hax hΛ hζ hz hb' hub h2
      rwa [ih] at h4)
    rw [h1, map_smul]
    change complexReflection 𝓐 Λ (((b : ℂ) - b') • (P W).1) = ((b : ℂ) - b') • (P W).1
    rw [map_smul, h3]

end Level

/-! ## The moments of a fixed function -/

/-- The coordinate `t` under the complex reflection. -/
def IsAxisNormal (𝓐 𝓕 : Frame) (z p : ℂ) : Prop :=
  ∃ a b c : ℂ, (∀ y, 𝓕.t y = a * 𝓐.ξ y + b * 𝓐.η y + c * 𝓐.t y) ∧
    ∀ y, a * (z * 𝓐.η y) + b * (z⁻¹ * 𝓐.ξ y) + c * 𝓐.t y = p * 𝓕.ξ y - 𝓕.t y

/-- **The moments with `ξ^m t` are multiples of those with `ξ^{m+1}`.** -/
theorem two_mul_moment_eq (hO : OneElectronLevels) (hb : b < 0) (hr : 0 < r)
    (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
    (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0) (hζ : IsAxisForm 𝓐 z 𝓕.ζ) {p : ℂ}
    (hn : IsAxisNormal 𝓐 𝓕 z p) (hG : IsInLevel mol b G) (h : complexReflection 𝓐 Λ G = G)
    (m q : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    2 * moment 𝓕 r G m 0 1 q κ = p * moment 𝓕 r G (m + 1) 0 0 q κ := by
  obtain ⟨a', b', c', ht, ht'⟩ := hn
  set g : R3 → ℂ := fun y => Real.exp (-(κ * ‖y‖)) * momentKernel 𝓕 r 0 0 0 q y with hg
  have hker : ∀ i k y, (momentKernel 𝓕 r i 0 k q y : ℂ) =
      momentKernel 𝓕 r 0 0 0 q y * (𝓕.ξ y ^ i * 𝓕.t y ^ k) := fun i k y => by
    simp only [momentKernel, Frame.mono, pow_zero, mul_one]
  have hmom : ∀ i k, moment 𝓕 r G i 0 k q κ = ∫ y, g y * (𝓕.ξ y ^ i * 𝓕.t y ^ k) * G y :=
    fun i k => by
      rw [moment, laplaceIntegral]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hg, hker i k y, Complex.real_smul]
      ring
  have hL2 : ∀ i k, MemLp (fun y => g y * (𝓕.ξ y ^ i * 𝓕.t y ^ k)) 2 volume := fun i k => by
    have h1 := (hasSimplePole_momentKernel (𝓕 := 𝓕) hr i 0 k q).mul_bounded
      (g := fun y => (Real.exp (-(κ * ‖y‖)) : ℂ)) (M := 1) (by fun_prop) fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff,
          neg_nonpos]
        positivity
    obtain ⟨C, hC⟩ := h1.bound
    refine (memLp_of_le_inv h1.measurable hC h1.zero).ae_eq (ae_of_all _ fun y => ?_)
    simp only [hg, hker i k y]
    ring
  have hgT : ∀ θ y, g (𝓐.axisReflection θ y) = g y := fun θ y => by
    simp only [hg, momentKernel, Frame.mono, pow_zero, LinearIsometryEquiv.norm_map]
  have hGm : G ∈ expDecaying := fastDecaying_le hb (hG.mem_fastDecaying hO hb)
  have hc : (fun (_ : ℝ) (y : R3) => G y) ∈ trigFamilies ∧
      evalFamily Λ (fun (_ : ℝ) (y : R3) => G y) = G := by
    have h1 : (fun (_ : ℝ) (y : R3) => G y) = fun θ y => character 0 θ * G y := by
      funext θ y; simp [character]
    rw [h1]
    exact ⟨Submodule.subset_span ⟨0, ⟨G, hGm⟩, rfl⟩, by
      rw [evalFamily_character hΛ, zpow_zero, one_smul]⟩
  obtain ⟨h1, h2⟩ := linearForm_mul_mem (𝓐 := 𝓐) hΛ hz a' b' c' hc.1
  obtain ⟨h3, h4⟩ := hζ.pow_mul_mem hΛ hz h1 m
  have h5 := evalFamily_integral hΛ h3 (by simpa using hL2 0 0)
  have h6 := evalFamily_integral hΛ (hG.mem_trigFamilies hO hb hax) (hL2 m 1)
  rw [h4, h2, hc.2] at h5
  change _ = ∫ y, _ * complexReflection 𝓐 Λ G y at h6
  rw [h, ← hmom] at h6
  have h7 : ∀ θ, ∫ y, g y * (𝓕.ξ y ^ m * 𝓕.t y ^ 1) * G (𝓐.axisReflection θ y) =
      ∫ y, g y * ((∑ i, 𝓕.ζ i * (𝓐.axisReflection θ y) i) ^ m *
        ((a' * 𝓐.ξ (𝓐.axisReflection θ y) + b' * 𝓐.η (𝓐.axisReflection θ y) +
          c' * 𝓐.t (𝓐.axisReflection θ y)) * G y)) := fun θ => by
    rw [← (𝓐.axisReflection θ).measurePreserving.integral_comp
      (𝓐.axisReflection θ).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [𝓐.axisReflection_self, hgT, ← ht, pow_one]
    change _ = g y * (𝓕.ξ (𝓐.axisReflection θ y) ^ m * _)
    ring
  simp only [h7] at h6
  rw [h5] at h6
  have h8 : ∀ i k, Integrable (fun y => g y * (𝓕.ξ y ^ i * 𝓕.t y ^ k) * G y) volume := fun i k =>
    (hL2 i k).integrable_mul hG.memLp
  have h9 : moment 𝓕 r G m 0 1 q κ =
      p * moment 𝓕 r G (m + 1) 0 0 q κ - moment 𝓕 r G m 0 1 q κ := by
    conv_lhs => rw [← h6]
    rw [hmom, hmom, ← integral_const_mul, ← integral_sub ((h8 _ _).const_mul p) (h8 _ _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ht']
    change g y * (𝓕.ξ y ^ m * _) = _
    ring
  linear_combination h9

/-- **The leading coefficients of `ξ^m t` of a fixed function are zero.** -/
theorem leadingMoment_eq_zero_of_symmetric (hO : OneElectronLevels) (hb : b < 0) {Z : ℝ}
    {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} (hV : HasMonomialExpansion 𝓕 r V v)
    (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
    (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0) (hζ : IsAxisForm 𝓐 z 𝓕.ζ) {p : ℂ}
    (hn : IsAxisNormal 𝓐 𝓕 z p) (hG : IsLevelZero mol 𝓕 r Z V (weight 1) b G)
    (h : complexReflection 𝓐 Λ G = G) (m : ℕ) :
    leadingMoment 𝓕 r (weight 1) G m 0 1 0 = 0 := by
  have hN := isWeight_weight 1
  have h1 := (hG.tendsto_leadingMoment hV hN m 0 1 0).const_mul 2
  have h2 := (hG.tendsto_of_lt hV hN (m + 1) 0 0 0 (E := momentExponent (weight 1) m 1 0)
    (by simp only [momentExponent, weight]; norm_num)).const_mul p
  rw [mul_zero] at h2
  have h3 := tendsto_nhds_unique (h2.congr' ?_) h1
  · simpa using h3.symm
  · filter_upwards [eventually_ge_atTop 0] with κ hκ
    have h4 := two_mul_moment_eq hO hb hV.pos hax hΛ hz hζ hn hG.level h m 0 hκ
    linear_combination -(κ : ℂ) ^ momentExponent (weight 1) m 1 0 * h4

end MolecularGround
