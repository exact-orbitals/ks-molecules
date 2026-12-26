module

public import MolecularGround.Analysis.AxisRatio

/-!
# No function vanishes on all levels

Suppose that all words of `u = Π A` vanish at the origin. Then all their moments vanish below the
first order, and either `u = 0`, or some leading coefficient of `ξ^m t` is not zero
(`exists_leadingMoment_ne_zero`). In the second case all nuclei lie on one line through the origin.

For such a molecule the complex reflection `σ` that fixes `ζ · y` gives the symmetry `Π = ½(1 + σ)`,
and the words of `Π u` have no leading coefficient of `ξ^m t`. So `Π A = 0`, and `σ A = -A`. The
conjugate null vector gives a second complex reflection `σ'` with `σ' A = -A`. The parameters of `σ`
and `σ'` have different absolute values, so `A` contains only the mode that is constant along the
circles about the line. An ordinary reflection fixes this mode, and `A = 0`.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b r : ℝ} {𝓐 𝓕 : Frame} {u A : R3 → ℂ}

/-- A unit vector is the third vector of a frame. -/
lemma Frame.exists_n_eq {x : R3} (hx : ‖x‖ = 1) : ∃ 𝓐 : Frame, 𝓐.n = x := by
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := R3)
    (ι := Fin 3) (by simp) (v := fun _ => x) (s := {2})
    ⟨fun _ => hx, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h := B.orthonormal
  exact ⟨⟨B 0, B 1, B 2, h.1 0, h.1 1, h.1 2, h.2 (by decide), h.2 (by decide), h.2 (by decide)⟩,
    hB 2 rfl⟩

/-- The identity is a symmetry of the levels. -/
lemma isLevelSymmetry_id (ζ : Fin 3 → ℂ) : IsLevelSymmetry mol ζ LinearMap.id :=
  ⟨fun _ _ _ hu => ⟨hu, rfl⟩, fun _ _ _ _ _ _ _ _ hv => hv⟩

/-- **A function in a level with two complex reflections of different parameters.** -/
theorem eq_zero_of_two_reflections (hO : OneElectronLevels) (hb : b < 0)
    (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
    {Λ Λ' : (ℝ → ℂ) →ₗ[ℂ] ℂ} {z z' : ℂ} (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m)
    (hΛ' : ∀ m : ℤ, Λ' (character m) = z' ^ m) (hz : ∀ m : ℤ, m ≠ 0 → z ^ m ≠ z' ^ m)
    (hA : IsInLevel mol b A) (h : complexReflection 𝓐 Λ A = -A)
    (h' : complexReflection 𝓐 Λ' A = -A) : A = 0 := by
  obtain ⟨F, w, -, hw, hF⟩ := hA.exists_axis_modes hO hb hax
  rw [complexReflection_eq_sum hΛ hF] at h
  rw [complexReflection_eq_sum hΛ' hF] at h'
  have h1 : ∀ m ∈ F, m ≠ 0 → w m = 0 := fun m hm hm0 => by
    funext y
    have h2 : ∑ k ∈ F, ((z ^ k - z' ^ k) * w k (𝓐.axisReflection 0 y)) •
        (character (-k) : ℝ → ℂ) = 0 := by
      funext θ
      have h3 := congrFun (h.trans h'.symm) (𝓐.axisReflection θ y)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
      rw [Pi.zero_apply, ← h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hw k θ y]
      ring
    have h4 := linearIndependent_iff'.1 (linearIndependent_character.comp _ neg_injective) F _ h2
      m hm
    have h5 := (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (hz m hm0))
    obtain ⟨θ, hθ⟩ := 𝓐.exists_axisReflection_eq y
    have h6 := hw m θ y
    rw [hθ, h5, mul_zero] at h6
    exact h6
  have h2 : ∀ c : ℤ → ℂ, c 0 = 1 → ∑ m ∈ F, c m • w m = ∑ m ∈ F, w m := fun c hc =>
    Finset.sum_congr rfl fun m hm => by
      by_cases hm0 : m = 0
      · rw [hm0, hc, one_smul]
      · rw [h1 m hm hm0, smul_zero]
  have h3 : A = ∑ m ∈ F, w m := by
    funext y
    obtain ⟨θ, hθ⟩ := 𝓐.exists_axisReflection_eq y
    have h4 := hF θ y
    rw [hθ] at h4
    rw [h4, ← h2 (fun m => character m θ) (by simp [character]), Finset.sum_apply]
    rfl
  rw [h2 _ (zpow_zero z), ← h3] at h
  exact self_eq_neg.1 h

/-- What the zero on all levels gives for one null vector. -/
def HasSymmetricZero (mol : Molecule) (b : ℝ) (ζ : Fin 3 → ℂ) (A : R3 → ℂ) : Prop :=
  ∀ S, IsLevelSymmetry mol ζ S → S A ≠ 0 → ∃ u, IsInLevel mol b u ∧ u 0 = 0 ∧ S u ≠ 0 ∧
    ∀ v, IsWord mol ζ (S u) v → v 0 = 0

section

variable (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse) (hmol : 0 < mol.numNuclei)
  {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {S : R3 → ℂ} {cb : ℕ → ℝ}
  (hE : HasNucleusExpansion mol 𝓕 r V v S w cb)
include hC hO hR hmol hE

/-- **Some leading coefficient of `ξ^m t` is not zero.** -/
theorem exists_leadingMoment_ne_zero (hb : b < 0) (hu : IsInLevel mol b u) (hu0 : u ≠ 0)
    (h : ∀ G, IsWord mol 𝓕.ζ u G → G 0 = 0) {a : Fin mol.numNuclei}
    (ha : 𝓕.ξ (mol.position a) ≠ 0) : WordsVanishBelow mol 𝓕 r (weight 1) u ∧
      ∃ G m, IsWord mol 𝓕.ζ u G ∧ leadingMoment 𝓕 r (weight 1) G m 0 1 0 ≠ 0 := by
  have h1 := WordsVanishBelow.one hC hO hR hmol hE ⟨b, hb, hu⟩ h
  refine ⟨h1, ?_⟩
  by_contra! h2
  refine hu0 (WordsVanishBelow.eq_zero hC hO hR hmol hE ⟨b, hb, hu⟩
    (h1.succ_of_reduced hE ⟨b, hb, hu⟩ one_lt_two rfl fun G hG m j hj => ?_) ha)
  obtain rfl : j = 0 := by omega
  exact h2 G m hG

/-- **The complex reflection takes `A` to `-A`.** -/
theorem complexReflection_eq_neg (hb : b < 0) (hA : HasSymmetricZero mol b 𝓕.ζ A)
    (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
    (h : 𝓕.ξ 𝓐.n ≠ 0) {a : Fin mol.numNuclei} (ha : 𝓕.ξ (mol.position a) ≠ 0)
    {Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ} (hΛ : ∀ m : ℤ, Λ (character m) = 𝓐.axisRatio 𝓕 ^ m) :
    complexReflection 𝓐 Λ A = -A := by
  obtain ⟨hz, hζ, p, hp⟩ := Frame.axisRatio_spec h
  by_contra h0
  have h1 : symmetrization 𝓐 Λ A ≠ 0 := fun h1 => by
    change (1 / 2 : ℂ) • (A + complexReflection 𝓐 Λ A) = 0 at h1
    exact h0 (eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h1).resolve_left (by norm_num)))
  have hS := isLevelSymmetry_symmetrization hO hax hΛ hz hR hζ
  obtain ⟨u, hu, -, hu0, h2⟩ := hA _ hS h1
  have hSu := (hS.level b hb u hu).1
  obtain ⟨h3, G, m, hG, hm⟩ := exists_leadingMoment_ne_zero hC hO hR hmol hE hb hSu hu0 h2 ha
  obtain ⟨b', hb', h4⟩ := h3.isLevelZero hE ⟨b, hb, hSu⟩ hG
  exact hm (leadingMoment_eq_zero_of_symmetric hO hb' hE.expansion hax hΛ hz hζ hp h4
    (hG.complexReflection_eq hO hax hΛ hz hR hζ ⟨b, hb, hSu⟩
      (complexReflection_symmetrization hO hax hΛ hz hb hu)) m)

end

/-- **No function vanishes on all levels.** -/
theorem noZeroOnAllLevels (hC : Continuum) (hO : OneElectronLevels) (hR : ReducedInverse) :
    NoZeroOnAllLevels := by
  rintro mol ⟨a, ha⟩ b hb ⟨𝒪, h𝒪, hne, h⟩
  have hmol : 0 < mol.numNuclei := a.pos
  have hao : a ∈ mol.others := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
  obtain ⟨n, hn, hgen⟩ := mol.exists_generic_normal h𝒪 hne
  obtain ⟨e, f, A, he, hf, hef, hen, hfn, hA, -, hs⟩ := h n hn
  have hn0 : ‖n‖ ≠ 0 := fun h0 => hgen.inner_ne_zero a hao (by
    rw [norm_eq_zero.1 h0, inner_zero_left])
  let 𝓕 : Frame := ⟨e, f, ‖n‖⁻¹ • n, he, hf, by rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hn0], hef, by rw [real_inner_smul_right, hen, mul_zero],
    by rw [real_inner_smul_right, hfn, mul_zero]⟩
  have h𝓕 : HasSymmetricZero mol b 𝓕.ζ A := by
    have h1 := hs 1 (Or.inl rfl)
    simp only [Complex.ofReal_one, one_mul] at h1
    exact h1
  have h𝓕' : HasSymmetricZero mol b 𝓕.conj.ζ A := by
    have h1 := hs (-1) (Or.inr rfl)
    have h2 : 𝓕.conj.ζ = fun a => (e a : ℂ) + (-1 : ℝ) * f a * Complex.I := by
      funext a
      simp [Frame.ζ, Frame.conj, 𝓕]
    rw [h2]
    exact h1
  have ha' : 𝓕.ξ (mol.position a) ≠ 0 := fun h0 =>
    hgen.not_parallel a hao (inner ℝ 𝓕.n (mol.position a) * ‖n‖⁻¹) (by
      rw [mul_smul]
      exact Frame.eq_smul_of_ξ_eq_zero h0)
  obtain ⟨r, -, hexp⟩ := mol.exists_nucleusExpansion
  -- all nuclei lie on one line
  have hline : ∀ a', ∃ s : ℝ, mol.position a' = s • mol.position a := by
    obtain ⟨V, v, S, w, c, hE⟩ := hexp 𝓕
    obtain ⟨u, hu, -, hu0, h2⟩ := h𝓕 _ (isLevelSymmetry_id _) hA.ne_zero
    obtain ⟨h3, G, m, hG, hm⟩ := exists_leadingMoment_ne_zero hC hO hR hmol hE hb hu hu0 h2 ha'
    obtain ⟨c, hc⟩ := h3.exists_ratio hC hO hR hmol hE ⟨b, hb, hu⟩ hG ha' hm
    exact hE.exists_line hgen (inv_ne_zero hn0) rfl hc hao
  have ha0 : ‖mol.position a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  obtain ⟨𝓐, h𝓐⟩ := Frame.exists_n_eq (x := ‖mol.position a‖⁻¹ • mol.position a) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0])
  have hax : ∀ a' θ, 𝓐.axisReflection θ (mol.position a') = mol.position a' := fun a' θ => by
    obtain ⟨s, hs⟩ := hline a'
    have h1 : mol.position a' = (s * ‖mol.position a‖) • 𝓐.n := by
      rw [h𝓐, smul_smul, mul_assoc, mul_inv_cancel₀ ha0, mul_one, hs]
    rw [h1, 𝓐.axisReflection_smul_n]
  have h1 : 𝓕.ξ 𝓐.n ≠ 0 := by
    rw [h𝓐, Frame.ξ, linearForm_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero ha0)) ha'
  have h2 : 𝓕.t 𝓐.n ≠ 0 := by
    rw [h𝓐, 𝓕.t_eq, Complex.ofReal_ne_zero, real_inner_smul_left, real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero hn0) (mul_ne_zero (inv_ne_zero ha0) (hgen.inner_ne_zero a hao))
  have hconj : ∀ y, 𝓕.ξ y ≠ 0 → 𝓕.conj.ξ y ≠ 0 := fun y hy => by
    rwa [Frame.ξ_conj, ne_eq, map_eq_zero]
  obtain ⟨Λ, hΛ⟩ := exists_evaluation (𝓐.axisRatio 𝓕)
  obtain ⟨Λ', hΛ'⟩ := exists_evaluation (𝓐.axisRatio 𝓕.conj)
  obtain ⟨_, _, _, _, _, hE⟩ := hexp 𝓕
  obtain ⟨_, _, _, _, _, hE'⟩ := hexp 𝓕.conj
  exact hA.ne_zero (eq_zero_of_two_reflections hO hb hax hΛ hΛ'
    (fun m hm => Frame.axisRatio_zpow_ne h1 h2 hm) (Or.inr hA)
    (complexReflection_eq_neg hC hO hR hmol hE hb h𝓕 hax h1 ha' hΛ)
    (complexReflection_eq_neg hC hO hR hmol hE' hb h𝓕' hax (hconj _ h1) (hconj _ ha') hΛ'))

end MolecularGround
