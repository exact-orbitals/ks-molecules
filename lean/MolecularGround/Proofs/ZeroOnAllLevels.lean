module

public import MolecularGround.Analysis.LevelChains
public import MolecularGround.Analysis.LevelDerivative

/-!
# From one level to all levels

Let `Π` be a symmetry. For every length `J` the solution of `RootSystems` gives an eigenfunction
`a = Π u ≠ 0` that vanishes at the origin together with its images under all chains of at most `J`
jumps. These `a` form a subspace of the eigenspace, which gets smaller with `J` and has finite
dimension. So one `a` serves all lengths. The words of `a` are multiples of its images under chains.
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b b' : ℝ} {d : ℕ} {ζ : Fin 3 → ℂ}

/-- Every word is a multiple of the image under a chain of jumps. -/
theorem IsWord.exists_chain (hO : OneElectronLevels) {P R : ℝ → expDecaying →ₗ[ℂ] expDecaying}
    (hP : ∀ b < 0, IsReducedPair mol b (P b) (R b)) (hb : b < 0) {a : expDecaying}
    (ha : IsInLevel mol b a.1) {v : R3 → ℂ} (h : IsWord mol ζ a.1 v) :
    ∃ (n : ℕ) (b' : ℝ) (T : expDecaying →ₗ[ℂ] expDecaying) (c : ℂ), IsLevelChain P ζ b n b' T ∧
      b' < 0 ∧ IsInLevel mol b' (T a).1 ∧ v = c • (T a).1 := by
  induction h with
  | base => exact ⟨0, b, _, 1, .base, hb, ha, (one_smul _ _).symm⟩
  | step b₂ u v g hb₂ _ hg hv ih =>
    obtain ⟨n, b₁, T, c, hT, hb₁, hTa, rfl⟩ := ih
    have h1 : v = (P b₂ (((b₁ : ℂ) - b₂) • mulPolynomial (linearFactor ζ) (c • T a))).1 :=
      ((hP b₂ hb₂).isLevelPart_iff hO hb₂).1
        ((IsInLevel.isLevelPart_derivative (u := c • T a) (hTa.smul c) hg ζ).1 hv)
    by_cases hbb : b₂ = b₁
    · refine ⟨n, b₁, T, 0, hT, hb₁, hTa, ?_⟩
      rw [h1, hbb, sub_self, zero_smul, zero_smul, map_zero]
      rfl
    · refine ⟨n + 1, b₂, _, ((b₁ : ℂ) - b₂) * c, hT.step hb₂ hbb, hb₂, (hP b₂ hb₂).isInLevel _, ?_⟩
      rw [h1, map_smul, map_smul, map_smul, smul_smul]
      rfl

/-- The functions `a = Π u` for eigenfunctions `u` that vanish at the origin, such that all images
of `a` under chains of at most `J` jumps vanish at the origin. -/
def chainSpace (mol : Molecule) (P : ℝ → expDecaying →ₗ[ℂ] expDecaying) (ζ : Fin 3 → ℂ) (b : ℝ)
    (S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)) (J : ℕ) : Submodule ℂ expDecaying where
  carrier := {a | (∃ u, IsInLevel mol b u ∧ u 0 = 0 ∧ S u = a.1) ∧
    ∀ n b' T, IsLevelChain P ζ b n b' T → n ≤ J → (T a).1 0 = 0}
  zero_mem' := ⟨⟨0, Or.inl rfl, rfl, map_zero S⟩, fun n b' T _ _ => by rw [map_zero]; rfl⟩
  add_mem' := by
    rintro a a' ⟨⟨u, h1, h2, h3⟩, h4⟩ ⟨⟨u', h1', h2', h3'⟩, h4'⟩
    refine ⟨⟨u + u', h1.add h1', ?_, ?_⟩, fun n b' T hT hn => ?_⟩
    · rw [Pi.add_apply, h2, h2', add_zero]
    · rw [map_add, h3, h3']; rfl
    · rw [map_add]
      exact (congrArg₂ (· + ·) (h4 n b' T hT hn) (h4' n b' T hT hn)).trans (add_zero 0)
  smul_mem' := by
    rintro c a ⟨⟨u, h1, h2, h3⟩, h4⟩
    refine ⟨⟨c • u, h1.smul c, ?_, ?_⟩, fun n b' T hT hn => ?_⟩
    · rw [Pi.smul_apply, h2, smul_zero]
    · rw [map_smul, h3]; rfl
    · rw [map_smul]
      exact (congrArg (c * ·) (h4 n b' T hT hn)).trans (mul_zero c)

/-- The spaces for all lengths have a common nonzero element, if none of them is zero. -/
theorem exists_mem_chainSpace (hO : OneElectronLevels) (hb : b < 0)
    {P : ℝ → expDecaying →ₗ[ℂ] expDecaying} {S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)}
    (hS : IsLevelSymmetry mol ζ S) (h : ∀ J, chainSpace mol P ζ b S J ≠ ⊥) :
    ∃ a ≠ 0, ∀ J, a ∈ chainSpace mol P ζ b S J := by
  let V : Submodule ℂ expDecaying := (levelFunctions mol b).comap expDecaying.subtype
  have := levelFunctions_finiteDimensional hO mol hb
  have hV : FiniteDimensional ℂ V := FiniteDimensional.of_injective
    (expDecaying.subtype.restrict (p := V) (q := levelFunctions mol b) fun _ hx => hx)
    fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) hxy))
  have hle : ∀ J, chainSpace mol P ζ b S J ≤ V := by
    rintro J a ⟨⟨u, h1, -, h3⟩, -⟩
    change IsInLevel mol b a.1
    exact h3 ▸ (hS.level b hb u h1).1
  have hfin : ∀ J, FiniteDimensional ℂ (chainSpace mol P ζ b S J) := fun J =>
    Submodule.finiteDimensional_of_le (hle J)
  have hanti : ∀ {J J'}, J ≤ J' → chainSpace mol P ζ b S J' ≤ chainSpace mol P ζ b S J :=
    fun hJ a ha => ⟨ha.1, fun n b' T hT hn => ha.2 n b' T hT (hn.trans hJ)⟩
  let f : ℕ → ℕ := fun J => Module.finrank ℂ (chainSpace mol P ζ b S J)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h (Function.argmin f))
  refine ⟨a, ha0, fun J => hanti (le_max_right (Function.argmin f) J) ?_⟩
  rwa [Submodule.eq_of_le_of_finrank_le (hanti (le_max_left (Function.argmin f) J))
    (Function.argmin_le f _)]

/-- A solution of the length `J` gives an element. -/
theorem chainSpace_ne_bot (hO : OneElectronLevels) (hJ : OneJump) (hb : b < 0)
    {P R : ℝ → expDecaying →ₗ[ℂ] expDecaying} (hP : ∀ b < 0, IsReducedPair mol b (P b) (R b))
    {S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)} (hS : IsLevelSymmetry mol ζ S) {L : ℕ → LevelOperator d} {c : ℂ}
    (hc : c ≠ 0) (hL : IsLevelOperator L) (hL1 : IsRootOperator mol ζ c (L 1)) {J : ℕ}
    {F : ℕ → LevelSeries d} (hF : IsLevelSolution mol L b b J F)
    (hfin : {r | F 0 r 0 0 0 ≠ 0}.Finite) {t : ℂ} (h : S (∑ᶠ r : ℤ, t ^ r • F 0 r 0 0 0) ≠ 0) :
    chainSpace mol P ζ b S J ≠ ⊥ := by
  have h1 : ∃ r, S (F 0 r 0 0 0) ≠ 0 := by
    by_contra! h1
    refine h ?_
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun r hr => ?_, map_sum]
    · exact Finset.sum_eq_zero fun r _ => by rw [map_smul, h1, smul_zero]
    · rw [Set.Finite.coe_toFinset]
      exact fun h2 => hr (by simp only [h2, smul_zero])
  obtain ⟨r₀, h2, h3⟩ := Set.exists_min_image {r | S (F 0 r 0 0 0) ≠ 0} id
    (hfin.subset fun r hr h2 => hr (by rw [h2, map_zero])) h1
  have h4 : IsInLevel mol b (F 0 r₀ 0 0 0) := (hF.leading r₀ 0).1
  let a : expDecaying := ⟨S (F 0 r₀ 0 0 0),
    fastDecaying_le hb ((hS.level b hb _ h4).1.mem_fastDecaying hO hb)⟩
  refine (Submodule.ne_bot_iff _).2 ⟨a, ⟨⟨_, h4, hF.zero 0 (Nat.zero_le _) _ _ _, rfl⟩,
    fun n b' T hT hn => ?_⟩, fun h5 => h2 (congrArg Subtype.val h5)⟩
  obtain ⟨hb', G, c', hc', hG, -, hGr⟩ := hT.exists_solution hO hJ hb hP hS hc hL hL1 hF
    (fun r hr => not_not.1 fun h5 => (h3 r h5).not_gt hr) (f := a) rfl hn
  have h5 := congrFun hGr 0
  rw [(hS.level b' hb' _ (hG.leading _ 0).1).2, hG.zero 0 (Nat.zero_le _)] at h5
  exact (mul_eq_zero.1 h5.symm).resolve_left hc'

/-- **From one level to all levels.** -/
theorem zeroOnAllLevels (hO : OneElectronLevels) (hR : ReducedInverse) (hS : RootSystems)
    (hJ : OneJump) : ZeroOnAllLevels := by
  intro mol hmol b hb h
  obtain ⟨𝒪, h1, h2, h3⟩ := hS mol hmol b hb h
  refine ⟨𝒪, h1, h2, fun n hn => ?_⟩
  obtain ⟨e, f, A, he, hf, hef, hen, hfn, hA, hA0, h4⟩ := h3 n hn
  refine ⟨e, f, A, he, hf, hef, hen, hfn, hA, hA0, fun s hs S hS hSA => ?_⟩
  choose! P R hP using fun b (hb : b < 0) => exists_isReducedPair hO hR mol hb
  obtain ⟨a, ha, h5⟩ := exists_mem_chainSpace (P := P) hO hb hS fun J => by
    obtain ⟨d, L, F, c, c', t, hc, hc', -, hL, hL1, hF, hfin, ht⟩ := h4 s hs J
    refine chainSpace_ne_bot hO hJ hb hP hS hc hL hL1 hF hfin (t := t) ?_
    rw [ht, map_smul]
    exact smul_ne_zero hc' hSA
  obtain ⟨⟨u, hu, hu0, hua⟩, -⟩ := h5 0
  refine ⟨u, hu, hu0, fun h6 => ha (Subtype.ext (hua.symm.trans h6)), fun v hv => ?_⟩
  rw [hua] at hv
  obtain ⟨n, b', T, c, hT, -, -, rfl⟩ := IsWord.exists_chain hO hP hb
    (hua ▸ (hS.level b hb u hu).1) hv
  exact (congrArg (c * ·) ((h5 n).2 n b' T hT le_rfl)).trans (mul_zero c)

end MolecularGround
