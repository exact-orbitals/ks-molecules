module

public import MolecularGround.Analysis.LevelDerivative
public import MolecularGround.Statements.Levels

/-!
# Chains of jumps between levels

A solution at one level gives solutions at the levels of every chain (`OneJump`). A symmetry `Π`
of the levels commutes with this. The first power of `t` whose coefficient is not killed by `Π` goes
up by one with every jump, and only the first power of `ζ · y` contributes to the new coefficient.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b b' b₀ : ℝ} {d : ℕ} {ζ : Fin 3 → ℂ}

/-- The value of the operator `L 1` in a jump, at `η = 0`. -/
theorem IsRootOperator.transform_eq {c : ℂ} (hc : c ≠ 0) {L : LevelOperator d}
    (hL : IsRootOperator mol ζ c L) {β : ℝ} (hβ : β ≠ 0) : ∃ α κ : ℕ → ℂ, α 1 ≠ 0 ∧
      ∀ (A : LevelSeries d) (r : ℤ) (N : ℕ), (∀ m : ℕ, N ≤ m → A (r - m) 0 0 0 = 0) → ∀ y,
        L.transform β A r 0 y = ∑ m ∈ Finset.range N,
          α m * ((∑ a, ζ a * y a) ^ m - κ m) * A (r - m) 0 0 0 y := by
  classical
  let e : ℕ → OperatorExponents d := fun m => ⟨m, 0, -1 - 2 * m, 0, 0⟩
  have he : Function.Injective e := fun m n h => by
    exact Int.ofNat_inj.1 (congrArg OperatorExponents.tPower h)
  refine ⟨fun m => (β : ℂ) ^ (-((-1 - 2 * m : ℤ) : ℂ) / 2 - 1) /
    Complex.Gamma (-((-1 - 2 * m : ℤ) : ℂ) / 2) * (c * ((m.centralBinom : ℂ) / 4 ^ m)),
    fun m => ∑ a, mol.charge a * (∑ i, ζ i * mol.position a i) ^ m, ?_, fun A r N hN y => ?_⟩
  · refine mul_ne_zero (div_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))) 
      (by simp [hc, Nat.centralBinom_ne_zero])
    exact fun h => hβ (by simpa using ((Complex.cpow_eq_zero_iff _ _).1 h).1)
  · have h0 : (0 : Fin d →₀ ℕ) - 0 = 0 := tsub_self 0
    rw [LevelOperator.transform, finsum_eq_sum_of_support_subset (s := (Finset.range N).image e),
      Finset.sum_image fun _ _ _ _ h => he h]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [ite_eq_left (le_refl (0 : Fin d →₀ ℕ)), hL (e m) rfl,
        ite_eq_left ⟨Int.natCast_nonneg m, rfl, rfl, rfl⟩]
      simp only [e, Int.toNat_natCast, map_mul, map_sub, map_pow, map_sum, MvPolynomial.eval_C,
        MvPolynomial.eval_X, h0]
      ring
    · intro x hx
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have h1 : x.jetPower = 0 := le_antisymm hx1 (zero_le)
      rw [hL x h1] at hx2
      split_ifs at hx2 with h2
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h2.1
        have h3 : e m = x := by
          cases x
          simp_all [e]
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 ?_, h3⟩)
        by_contra h4
        refine hx2 ?_
        rw [h1, h0, hm]
        simp [hN m (not_lt.1 h4)]
      · simp at hx2

/-- The projection to a level is zero on all other levels. -/
theorem IsReducedPair.eq_zero_of_level {P R : expDecaying →ₗ[ℂ] expDecaying}
    (hP : IsReducedPair mol b' P R) (hbb' : b' ≠ b) {u : expDecaying} (hu : IsInLevel mol b u.1) :
    P u = 0 := by
  have h1 : IsWeakSolution mol b' u.1 (((b : ℂ) - b') • u).1 := fun η hη =>
    (isWeakSolution_level hu η hη).trans (integral_congr_ae (ae_of_all _ fun y => by
      change η y • ((0 : ℂ) + b * u.1 y) = η y • (((b : ℂ) - b') * u.1 y + b' * u.1 y)
      ring_nf))
  have h2 := congrArg P ((hP.isWeakSolution_iff _ _).1 h1)
  rw [map_sub, hP.idem, sub_self, map_add, hP.projection_inverse, add_zero, hP.idem, map_smul] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (sub_ne_zero.2 (by exact_mod_cast hbb'.symm))

theorem mulPolynomial_pow (ζ : Fin 3 → ℂ) (m : ℕ) (u : expDecaying) :
    (mulPolynomial (linearFactor ζ ^ m) u).1 = fun y : R3 => (∑ a, ζ a * y a) ^ m * u.1 y :=
  funext fun y => by
    rw [← evalAt_linearFactor]
    exact congrArg (· * u.1 y) (map_pow _ _ _)

/-- A symmetry commutes with multiplication by `ζ · y` between two levels. -/
theorem IsLevelSymmetry.projection {S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)} (hS : IsLevelSymmetry mol ζ S)
    (hO : OneElectronLevels) (hb : b < 0) (hb' : b' < 0) {P R : expDecaying →ₗ[ℂ] expDecaying}
    (hP : IsReducedPair mol b' P R) {u w : expDecaying} (hu : IsInLevel mol b u.1)
    (hw : S u.1 = w.1) (m : ℕ) : S (P (mulPolynomial (linearFactor ζ ^ m) u)).1 =
      (P (mulPolynomial (linearFactor ζ ^ m) w)).1 := by
  refine (hP.isLevelPart_iff hO hb').1 ?_
  rw [mulPolynomial_pow, ← hw]
  refine hS.commutes b hb b' hb' m u.1 _ hu ?_
  rw [← mulPolynomial_pow]
  exact (hP.isLevelPart_iff hO hb').2 rfl

/-- **One jump under a symmetry.** -/
theorem exists_jump (hO : OneElectronLevels) (hJ : OneJump) (hb : b < 0) (hb' : b' < 0)
    (hbb' : b' ≠ b) {P R : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol b' P R)
    {S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)} (hS : IsLevelSymmetry mol ζ S) {L : ℕ → LevelOperator d} {c : ℂ}
    (hc : c ≠ 0) (hL : IsLevelOperator L) (hL1 : IsRootOperator mol ζ c (L 1)) {J : ℕ}
    {F : ℕ → LevelSeries d} (hF : IsLevelSolution mol L b₀ b (J + 1) F) {r₀ : ℤ}
    (h0 : ∀ r < r₀, S (F 0 r 0 0 0) = 0) {f : expDecaying} (hf : S (F 0 r₀ 0 0 0) = f.1) :
    ∃ (G : ℕ → LevelSeries d) (c' : ℂ), c' ≠ 0 ∧ IsLevelSolution mol L b₀ b' J G ∧
      (∀ r < r₀ + 1, S (G 0 r 0 0 0) = 0) ∧
      S (G 0 (r₀ + 1) 0 0 0) = c' • (P (mulPolynomial (linearFactor ζ) f)).1 := by
  obtain ⟨G, c', hc', hG, hGv⟩ := hJ mol d L b₀ b b' J F hb hb' hbb' hL hF
  choose v hv hGv using fun r => hGv r 0 (by simp)
  obtain ⟨α, κ, hα, htr⟩ := hL1.transform_eq hc (sub_ne_zero.2 hbb')
  obtain ⟨N, hN⟩ := hF.bddBelow
  have hmem : ∀ {u}, IsInLevel mol b u → u ∈ expDecaying := fun hu =>
    fastDecaying_le hb (hu.mem_fastDecaying hO hb)
  have hU : ∀ r, IsInLevel mol b (F 0 r 0 0 0) := fun r => (hF.leading r 0).1
  have hW : ∀ r, IsInLevel mol b (S (F 0 r 0 0 0)) := fun r => (hS.level b hb _ (hU r)).1
  let U : ℤ → expDecaying := fun r => ⟨_, hmem (hU r)⟩
  let W : ℤ → expDecaying := fun r => ⟨_, hmem (hW r)⟩
  have h1 : ∀ r, S (v r) = ∑ m ∈ Finset.range ((r - N).toNat + 2),
      α m • (P (mulPolynomial (linearFactor ζ ^ m) (W (r - m)))).1 := fun r => by
    have h2 : v r = (P (∑ m ∈ Finset.range ((r - N).toNat + 2),
        α m • (mulPolynomial (linearFactor ζ ^ m) (U (r - m)) - κ m • U (r - m)))).1 := by
      refine (hP.isLevelPart_iff hO hb').1 ?_
      convert hv r using 1
      funext y
      rw [htr _ r ((r - N).toNat + 2)
        (fun m hm => by rw [hN 0 (Nat.zero_le _) _ (by omega)]; rfl) y]
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      change α m * ((mulPolynomial (linearFactor ζ ^ m) (U (r - m))).1 y -
        κ m * F 0 (r - m) 0 0 0 y) = _
      rw [mulPolynomial_pow]
      ring
    have h3 : ∀ m : ℕ, S (P (mulPolynomial (linearFactor ζ ^ m) (U (r - m)))).1 =
        (P (mulPolynomial (linearFactor ζ ^ m) (W (r - m)))).1 := fun m =>
      hS.projection hO hb hb' hP (hU _) rfl m
    have h5 : ∀ m : ℕ, P (U (r - m)) = 0 := fun m => hP.eq_zero_of_level hbb' (hU _)
    rw [h2]
    simp only [map_sum, map_smul, map_sub, h5, smul_zero, sub_zero, Submodule.coe_sum,
      Submodule.coe_smul, h3]
  have h6 : ∀ r < r₀, W r = 0 := fun r hr => Subtype.ext (h0 r hr)
  have h7 : ∀ r, P (mulPolynomial (linearFactor ζ ^ 0) (W r)) = 0 := fun r => by
    refine hP.eq_zero_of_level hbb' ?_
    rw [mulPolynomial_pow]
    simpa using hW r
  refine ⟨G, c' * α 1, mul_ne_zero hc' hα, hG, fun r hr => ?_, ?_⟩
  · rw [hGv, map_smul, h1, Finset.sum_eq_zero, smul_zero]
    rintro (_ | m) -
    · rw [h7, Submodule.coe_zero, smul_zero]
    · rw [h6 _ (by push_cast; omega)]
      simp
  · have h8 : W (r₀ + 1 - (1 : ℕ)) = f := Subtype.ext (by simp [W, hf])
    rw [hGv, map_smul, h1, Finset.sum_eq_single 1, h8, pow_one, mul_smul]
    · rintro (_ | _ | m) - hm
      · rw [h7, Submodule.coe_zero, smul_zero]
      · exact absurd rfl hm
      · rw [h6 _ (by push_cast; omega)]
        simp
    · exact fun hm => absurd (Finset.mem_range.2 (by omega)) hm

/-- The maps `P_{b_n} (ζ · y) P_{b_{n-1}} ⋯ P_{b_1} (ζ · y)` for a chain of levels that begins at
`b`, where two neighbors are different. The indices are `n` and `b_n`. -/
inductive IsLevelChain (P : ℝ → expDecaying →ₗ[ℂ] expDecaying) (ζ : Fin 3 → ℂ) (b : ℝ) :
    ℕ → ℝ → (expDecaying →ₗ[ℂ] expDecaying) → Prop
  | base : IsLevelChain P ζ b 0 b LinearMap.id
  | step {n : ℕ} {b₁ b₂ : ℝ} {T : expDecaying →ₗ[ℂ] expDecaying} (h : IsLevelChain P ζ b n b₁ T)
      (hb : b₂ < 0) (hne : b₂ ≠ b₁) :
      IsLevelChain P ζ b (n + 1) b₂ (P b₂ ∘ₗ mulPolynomial (linearFactor ζ) ∘ₗ T)

/-- The solutions along a chain. -/
theorem IsLevelChain.exists_solution (hO : OneElectronLevels) (hJ : OneJump) (hb : b < 0)
    {P R : ℝ → expDecaying →ₗ[ℂ] expDecaying} (hP : ∀ b < 0, IsReducedPair mol b (P b) (R b))
    {S : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ)} (hS : IsLevelSymmetry mol ζ S) {L : ℕ → LevelOperator d} {c : ℂ}
    (hc : c ≠ 0) (hL : IsLevelOperator L) (hL1 : IsRootOperator mol ζ c (L 1)) {J : ℕ}
    {F : ℕ → LevelSeries d} (hF : IsLevelSolution mol L b b J F) {r₀ : ℤ}
    (h0 : ∀ r < r₀, S (F 0 r 0 0 0) = 0) {f : expDecaying} (hf : S (F 0 r₀ 0 0 0) = f.1)
    {n : ℕ} {T : expDecaying →ₗ[ℂ] expDecaying} (hT : IsLevelChain P ζ b n b' T) :
    n ≤ J → b' < 0 ∧ ∃ (G : ℕ → LevelSeries d) (c' : ℂ), c' ≠ 0 ∧
      IsLevelSolution mol L b b' (J - n) G ∧ (∀ r < r₀ + n, S (G 0 r 0 0 0) = 0) ∧
      S (G 0 (r₀ + n) 0 0 0) = c' • (T f).1 := by
  induction hT with
  | base => exact fun _ => ⟨hb, F, 1, one_ne_zero, hF, by simpa using h0, by simpa using hf⟩
  | @step n b₁ b₂ T h hb₂ hne ih =>
    intro hn
    obtain ⟨hb₁, G, c', hc', hG, hG0, hGr⟩ := ih (by omega)
    rw [show J - n = J - (n + 1) + 1 by omega] at hG
    obtain ⟨G', c'', hc'', hG', hG0', hGr'⟩ := exists_jump hO hJ hb₁ hb₂ hne (hP b₂ hb₂) hS hc hL
      hL1 hG hG0 (f := c' • T f) hGr
    refine ⟨hb₂, G', c'' * c', mul_ne_zero hc'' hc', hG', ?_, ?_⟩
    · push_cast
      rwa [← add_assoc]
    · push_cast
      rw [← add_assoc, hGr', map_smul, map_smul, mul_smul]
      rfl

end MolecularGround
