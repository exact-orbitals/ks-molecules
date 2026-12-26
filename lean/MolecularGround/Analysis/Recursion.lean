module

public import MolecularGround.Analysis.Expansions

/-!
# The recursion

`T` is an operator with finitely many localized solutions `w j`, given by its graph, with an
estimate off these solutions (`KernelScale`). A family of vectors `I l a` solves

`T (I l a) = D e^{-l} I l (δ a) + Rest l a`,

where the rest is smaller by the factor `e^{-2l}` than `I` itself, up to known expansions. Then `I`
has an expansion down to every exponent (`KernelScale.expansion`). One step of the recursion gains
one exponent. Off the localized solutions the estimate for `T` gives it. The components along the
localized solutions are integrated in `l`, because the derivative of `I l a` is `-I l (δ (ρ a))`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {H : Type*} [AddCommGroup H] [Module ℂ H] {S : WeightScale H}

/-- An operator, given by its graph, with the localized solutions `sol j` and the components
`comp j` along them. Off the localized solutions the operator has an inverse that costs an
arbitrarily small part of the weight. -/
structure KernelScale (S : WeightScale H) where
  graph : Submodule ℂ (H × H)
  size : ℕ
  sol : Fin size → H
  comp : Fin size → H →ₗ[ℂ] ℂ
  weight : ℝ
  weight_pos : 0 < weight
  sol_weight : ∀ j, S.norm weight (sol j) < ⊤
  isScaleMap_comp : ∀ j, IsScaleMap S .scalar (comp j)
  comp_sol : ∀ i j, comp i (sol j) = if i = j then 1 else 0
  sol_mem : ∀ j, (sol j, 0) ∈ graph
  comp_eq_zero : ∀ p ∈ graph, ∀ j, comp j p.2 = 0
  estimate : ∀ w > 0, ∃ w' > 0, ∃ C : NNReal, ∀ p ∈ graph, S.norm w p.1 < ⊤ →
    (∀ j, comp j p.1 = 0) → S.norm w' p.1 ≤ C * S.norm w p.2
  closed : ∀ w > 0, ∀ (p : ℕ → H × H) (x : H),
    (∀ n, p n ∈ graph ∧ S.norm w (p n).1 < ⊤ ∧ ∀ j, comp j (p n).1 = 0) →
    Tendsto (fun n => S.norm w ((p n).2 - x)) atTop (𝓝 0) → ∃ z, (z, x) ∈ graph

namespace KernelScale

variable (T : KernelScale S)

/-- The part of a vector in the space of the localized solutions. -/
def proj : H →ₗ[ℂ] H := ∑ j, (T.comp j).smulRight (T.sol j)

lemma proj_apply (z : H) : T.proj z = ∑ j, T.comp j z • T.sol j := by
  simp [proj]

lemma comp_sub_proj (z : H) (i : Fin T.size) : T.comp i (z - T.proj z) = 0 := by
  rw [map_sub, proj_apply, map_sum]
  simp [T.comp_sol]

lemma proj_eq_zero {z : H} (h : ∀ j, T.comp j z = 0) : T.proj z = 0 := by
  simp [proj_apply, h]

lemma sub_proj_mem {z f : H} (h : (z, f) ∈ T.graph) : (z - T.proj z, f) ∈ T.graph := by
  have h1 : (T.proj z, 0) ∈ T.graph := by
    rw [proj_apply]
    have h2 : (∑ j, T.comp j z • T.sol j, (0 : H)) = ∑ j, T.comp j z • (T.sol j, (0 : H)) := by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    rw [h2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (T.sol_mem j)
  simpa using Submodule.sub_mem _ h h1

lemma norm_sub_proj_lt {w : ℝ} (hw : w ≤ T.weight) {z : H} (hz : S.norm w z < ⊤) :
    S.norm w (z - T.proj z) < ⊤ := by
  rw [sub_eq_add_neg]
  refine (S.add_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hz, (S.neg_le _ _).trans_lt ?_⟩)
  rw [proj_apply]
  refine (S.sum_le _ _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => (S.smul_le _ _ _).trans_lt ?_)
  exact ENNReal.mul_lt_top eNorm_lt_top ((S.mono _ hw).trans_lt (T.sol_weight j))

/-! ## The range -/

/-- The values `T z` for `z` with the weight `w` and without components along the localized
solutions. -/
def range (w : ℝ) : Submodule ℂ H where
  carrier := {f | ∃ z, (z, f) ∈ T.graph ∧ S.norm w z < ⊤ ∧ ∀ j, T.comp j z = 0}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp [S.norm_zero], fun j => map_zero _⟩
  add_mem' := by
    rintro f f' ⟨z, h1, h2, h3⟩ ⟨z', h1', h2', h3'⟩
    refine ⟨z + z', Submodule.add_mem _ h1 h1', (S.add_le _ _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨h2, h2'⟩), fun j => ?_⟩
    rw [map_add, h3, h3', add_zero]
  smul_mem' := by
    rintro c f ⟨z, h1, h2, h3⟩
    refine ⟨c • z, Submodule.smul_mem _ c h1, (S.smul_le _ _ _).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top h2), fun j => ?_⟩
    rw [map_smul, h3, smul_zero]

lemma mem_range {w : ℝ} (hw : w ≤ T.weight) {z f : H} (h : (z, f) ∈ T.graph)
    (hz : S.norm w z < ⊤) : f ∈ T.range w :=
  ⟨_, T.sub_proj_mem h, T.norm_sub_proj_lt hw hz, T.comp_sub_proj z⟩

lemma isClosedFamily_range : S.IsClosedFamily T.range where
  antitone w w' hw := by
    rintro f ⟨z, h1, h2, h3⟩
    exact ⟨z, h1, (S.mono _ hw).trans_lt h2, h3⟩
  closed w hw v x hv h := by
    choose z h1 h2 h3 using hv
    obtain ⟨z', hz'⟩ := T.closed w hw (fun n => (z n, v n)) x (fun n => ⟨h1 n, h2 n, h3 n⟩) h
    obtain ⟨u, hu, hu'⟩ := S.finite z'
    exact ⟨min u T.weight, lt_min hu T.weight_pos, T.mem_range (min_le_right _ _) hz'
      ((S.mono _ (min_le_left _ _)).trans_lt hu')⟩

/-- A linear inverse on the range. -/
lemma exists_inverse : ∃ G : H →ₗ[ℂ] H, ∀ f ∈ ⨆ w : Set.Ioi (0 : ℝ), T.range w,
    (G f, f) ∈ T.graph ∧ ∀ j, T.comp j (G f) = 0 := by
  let N : Submodule ℂ (H × H) := T.graph ⊓ ⨅ j, LinearMap.ker (T.comp j ∘ₗ LinearMap.fst ℂ H H)
  have hN : ∀ p, p ∈ N ↔ p ∈ T.graph ∧ ∀ j, T.comp j p.1 = 0 := fun p => by
    simp [N, Submodule.mem_iInf]
  let P : N →ₗ[ℂ] H := LinearMap.snd ℂ H H ∘ₗ N.subtype
  obtain ⟨g, hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.fst ℂ H H ∘ₗ N.subtype ∘ₗ g', fun f hf => ?_⟩
  have h1 : f ∈ LinearMap.range P := by
    refine (iSup_le fun w => ?_ : ⨆ w : Set.Ioi (0 : ℝ), T.range w ≤ LinearMap.range P) hf
    rintro f ⟨z, h1, -, h3⟩
    exact ⟨⟨(z, f), (hN _).2 ⟨h1, h3⟩⟩, rfl⟩
  have h2 : g' f = g ⟨f, h1⟩ := by
    rw [← hg']
    rfl
  have h3 : ((g ⟨f, h1⟩ : N) : H × H).2 = f := by
    have h4 := congrArg (fun φ : LinearMap.range P →ₗ[ℂ] LinearMap.range P =>
      (φ ⟨f, h1⟩ : H)) hg
    exact h4
  have h5 := (hN _).1 (g ⟨f, h1⟩).2
  simp only [LinearMap.comp_apply, h2, LinearMap.fst_apply, Submodule.subtype_apply]
  refine ⟨?_, h5.2⟩
  have h6 : (((g ⟨f, h1⟩ : N) : H × H).1, f) = ((g ⟨f, h1⟩ : N) : H × H) := Prod.ext rfl h3.symm
  rw [h6]
  exact h5.1

/-! ## Off the localized solutions -/

variable {T}

/-- If `T Z` has the order `σ`, then so has `Z` without its part along the localized solutions. -/
lemma hasOrder_sub_proj {Z F : ℝ → OpenTest 𝒞 → H} {σ σ₀ : ℝ}
    (h : ∀ l ≥ 0, ∀ a, (Z l a, F l a) ∈ T.graph) (hZ : HasOrder S 𝒰 Z σ₀)
    (hF : HasOrder S 𝒰 F σ) : HasOrder S 𝒰 (fun l a => Z l a - T.proj (Z l a)) σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k₁, w₁, C₁, hw₁, hC₁, h1⟩ := hZ K hK hK𝒰 1 one_pos
  obtain ⟨k₂, w₂, C₂, hw₂, hC₂, h2⟩ := hF K hK hK𝒰 κ hκ
  let w := min (min w₁ w₂) T.weight
  obtain ⟨w', hw', C, h3⟩ := T.estimate w (lt_min (lt_min hw₁ hw₂) T.weight_pos)
  refine ⟨max k₁ k₂, w', C * C₂, hw', by positivity, fun a M ha hM l hl => ?_⟩
  have hz : S.norm w (Z l a) < ⊤ := (S.mono _ ((min_le_left _ _).trans (min_le_left _ _))).trans_lt
    ((h1 a M ha (hM.antitone (le_max_left _ _)) l hl).trans_lt ENNReal.ofReal_lt_top)
  refine (h3 _ (T.sub_proj_mem (h l hl a)) (T.norm_sub_proj_lt (min_le_right _ _) hz)
    (T.comp_sub_proj _)).trans ?_
  have h4 : (C : ℝ) * C₂ * M * Real.exp ((σ + κ) * l) = C * (C₂ * M * Real.exp ((σ + κ) * l)) := by
    ring
  rw [h4, ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
  gcongr
  exact (S.mono _ ((min_le_left _ _).trans (min_le_right _ _))).trans
    (h2 a M ha (hM.antitone (le_max_right _ _)) l hl)

/-- If `T Z` has an expansion, then so has `Z` without its part along the localized solutions. -/
lemma hasExpansionTo_sub_proj {Z F : ℝ → OpenTest 𝒞 → H} {τ : ℤ} {σ₀ : ℝ}
    (h : ∀ l ≥ 0, ∀ a, (Z l a, F l a) ∈ T.graph) (hZ : HasOrder S 𝒞 Z σ₀)
    (hF : HasExpansionTo S F τ) : HasExpansionTo S (fun l a => Z l a - T.proj (Z l a)) τ := by
  obtain ⟨Φ, hΦ, h1⟩ := hF
  obtain ⟨G, hG⟩ := T.exists_inverse
  have hmem : ∀ l a, expSum Φ l a ∈ ⨆ w : Set.Ioi (0 : ℝ), T.range w := by
    intro l a
    obtain ⟨k, w, C, hw, -, h2⟩ := hZ (tsupport a) a.isCompact a.2.2 1 one_pos
    obtain ⟨M, hM⟩ := a.exists_derivBound k
    rw [expSum_apply]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    refine HasOrder.mem_of_expansion T.isClosedFamily_range hΦ h1 a.2.2
      (lt_min hw T.weight_pos) (fun l hl => T.mem_range (min_le_right _ _) (h l hl a) ?_) t l
    exact (S.mono _ (min_le_left _ _)).trans_lt
      ((h2 a M a.eq_zero hM l hl).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨Ψ, hΨ⟩ := exists_expSum_map G Φ
  obtain ⟨σ₁, hσ₁⟩ := exists_hasOrder_expSum S Ψ
  have h3 : ∀ l ≥ 0, ∀ a, (Z l a - expSum Ψ l a, F l a - expSum Φ l a) ∈ T.graph := by
    intro l hl a
    rw [hΨ]
    exact Submodule.sub_mem _ (h l hl a) (hG _ (hmem l a)).1
  refine .of_expSum Ψ ((hasOrder_sub_proj h3 ((hZ.mono (le_max_left _ _)).sub
    (hσ₁.mono (le_max_right _ _))) h1).congr fun l _ a => ?_)
  have h4 : T.proj (expSum Ψ l a) = 0 := T.proj_eq_zero (by rw [hΨ]; exact (hG _ (hmem l a)).2)
  rw [map_sub, h4, sub_zero]
  abel

end KernelScale

/-- Multiplication of a fixed vector by scalars. -/
lemma isScaleMap_smul (S : WeightScale H) (v : H) :
    IsScaleMap .scalar S ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v) := by
  obtain ⟨w, hw, h⟩ := S.finite v
  refine fun _ _ => ⟨w, hw, (S.norm w v).toNNReal, fun z => ?_⟩
  rw [ENNReal.coe_toNNReal h.ne, mul_comm]
  exact S.smul_le w z v

/-! ## The recursion -/

/-- The hypotheses for a family `I`: its derivative in `l`, and that limits of its components are
smooth functions of the direction. -/
structure IsAverageFamily (T : KernelScale S) (δ ρ : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞)
    (I : ℝ → OpenTest 𝒞 → H) : Prop where
  δ_op : IsTestOp δ
  ρ_op : IsTestOp ρ
  order : ∀ K ⊆ 𝒞, IsCompact K → ∃ σ : ℝ, HasOrder S K I σ
  deriv : ∀ j a, ∀ l ≥ 0, HasDerivAt (fun l => T.comp j (I l a)) (-T.comp j (I l (δ (ρ a)))) l
  smooth : ∀ (j) (A : OpenTest 𝒞 → ℂ) (Φ : ℤ →₀ regularLog 𝒞 ℂ),
    HasOrder .scalar 𝒞 (fun l a => T.comp j (I l a) - expSum Φ l a - A a) (-1) →
    ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ α 𝒞 ∧ ∀ a : OpenTest 𝒞, A a = ∫ x, a x • α x

namespace IsAverageFamily

variable {T : KernelScale S} {δ ρ : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} {I Rest : ℝ → OpenTest 𝒞 → H}
  {D : ℝ}

omit [DecidableEq ι] in
/-- The components along the localized solutions, from the equation. -/
lemma comp_eq (hD : 0 < D) (heq : ∀ l ≥ 0, ∀ a,
      (I l a, ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a) ∈ T.graph) (j : Fin T.size) :
    ∀ l ≥ 0, ∀ a, -T.comp j (I l (δ a)) =
      ((D : ℂ)⁻¹ * ((Real.exp (((1 : ℤ) : ℝ) * l) * l ^ 0 : ℝ) : ℂ)) • T.comp j (Rest l a) := by
  intro l hl a
  have h1 := T.comp_eq_zero _ (heq l hl a) j
  simp only [map_add, map_smul, smul_eq_mul] at h1
  have h2 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have h3 : ((Real.exp (((1 : ℤ) : ℝ) * l) * l ^ 0 : ℝ) : ℂ) *
      ((D * Real.exp (-l) : ℝ) : ℂ) = D := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Int.cast_one, one_mul, pow_zero, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  rw [eq_neg_of_add_eq_zero_right h1, smul_eq_mul]
  rw [mul_neg, mul_assoc, ← mul_assoc _ _ (T.comp j (I l (δ a))), h3, ← mul_assoc,
    inv_mul_cancel₀ h2, one_mul]

/-- The size of `I`: one step. -/
lemma order_step (hI : IsAverageFamily T δ ρ I) (hD : 0 < D) {g σ : ℝ} (hg : 0 ≤ g) (h𝒰 : 𝒰 ⊆ 𝒞)
    (heq : ∀ l ≥ 0, ∀ a,
      (I l a, ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a) ∈ T.graph)
    (hσ : HasOrder S 𝒰 I σ) (hR : HasOrder S 𝒰 Rest (max (σ - 1) g - 1)) :
    HasOrder S 𝒰 I (max (σ - 1) g) := by
  have h1 : HasOrder S 𝒰 (fun l a => ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a)
      (max (σ - 1) g) := by
    refine HasOrder.add ?_ (hR.mono (by linarith))
    refine (((hσ.comp_testOp hI.δ_op h𝒰).exp_pow_smul (-1) 0 D).mono
      (le_max_left _ _)).congr fun l _ a => ?_
    simp
  have h2 : ∀ j, HasOrder .scalar 𝒰 (fun l a => T.comp j (I l a)) (max (σ - 1) g) := fun j => by
    refine HasOrder.integrate (hg.trans (le_max_right _ _)) (hI.deriv j)
      (hσ.map (T.isScaleMap_comp j)) ?_
    have h3 := ((hR.comp_testOp hI.ρ_op h𝒰).map (T.isScaleMap_comp j)).exp_pow_smul
      ((1 : ℤ) : ℝ) 0 (D : ℂ)⁻¹
    rw [Int.cast_one, sub_add_cancel] at h3
    refine h3.congr fun l hl a => ?_
    rw [comp_eq hD heq j l hl, Int.cast_one]
  refine ((KernelScale.hasOrder_sub_proj heq hσ h1).add
    (HasOrder.sum fun j (_ : j ∈ Finset.univ) => (h2 j).map (isScaleMap_smul S (T.sol j)))).congr
    fun l _ a => ?_
  simp [T.proj_apply]

/-- One step of the recursion. -/
lemma expansion_step (hI : IsAverageFamily T δ ρ I) (hD : 0 < D) {τ : ℤ} {σ : ℝ}
    (hσ : HasOrder S 𝒞 I σ)
    (heq : ∀ l ≥ 0, ∀ a,
      (I l a, ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a) ∈ T.graph)
    (hτ : HasExpansionTo S I τ) (hR : HasExpansionTo S Rest (τ - 2)) :
    HasExpansionTo S I (τ - 1) := by
  have h1 : HasExpansionTo S (fun l a => ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a)
      (τ - 1) := by
    refine HasExpansionTo.add ?_ (hR.mono (by omega))
    refine ((hτ.comp_testOp hI.δ_op).exp_pow_smul (-1) 0 D).congr fun l _ a => ?_
    simp
  have h2 : ∀ j, HasExpansionTo .scalar (fun l a => T.comp j (I l a)) (τ - 1) := fun j => by
    refine HasExpansionTo.integrate (hI.deriv j) (hσ.map (T.isScaleMap_comp j)) ?_ (hI.smooth j)
    have h3 := ((hR.comp_testOp hI.ρ_op).map (T.isScaleMap_comp j)).exp_pow_smul 1 0 (D : ℂ)⁻¹
    rw [show τ - 2 + 1 = τ - 1 by omega] at h3
    exact h3.congr fun l hl a => comp_eq hD heq j l hl (ρ a)
  refine ((KernelScale.hasExpansionTo_sub_proj heq hσ h1).add (HasExpansionTo.sum
    fun j (_ : j ∈ Finset.univ) => (h2 j).map (isScaleMap_smul S (T.sol j)))).congr
    fun l _ a => ?_
  simp [T.proj_apply]

/-- **The recursion.** Let `I` solve its equation up to a rest that is smaller than `I` by the
factor `e^{-2l}`, up to contributions of the order `g - 1`, and that has an expansion as far as `I`
has one. Then `I` has the order `g` and expansions down to every exponent. At the beginning the
order of `I` may depend on the compact set. -/
theorem expansion (hI : IsAverageFamily T δ ρ I) (hD : 0 < D) {g : ℕ}
    (heq : ∀ l ≥ 0, ∀ a,
      (I l a, ((D * Real.exp (-l) : ℝ) : ℂ) • I l (δ a) + Rest l a) ∈ T.graph)
    (hR : ∀ K ⊆ 𝒞, IsCompact K → ∀ σ : ℝ, HasOrder S K I σ →
      HasOrder S K Rest (max (σ - 2) (g - 1)))
    (hE : HasOrder S 𝒞 I g → ∀ τ, HasExpansionTo S I τ → HasExpansionTo S Rest (τ - 2)) :
    HasOrder S 𝒞 I g ∧ ∀ τ, HasExpansionTo S I τ := by
  have h1 : HasOrder S 𝒞 I g := by
    intro K hK hK𝒞
    obtain ⟨σ, hσ⟩ := hI.order K hK𝒞 hK
    have h2 : ∀ n : ℕ, HasOrder S K I (max (σ - n) g) := by
      intro n
      induction n with
      | zero => exact hσ.mono (by simp)
      | succ n ih =>
        have hg : (0 : ℝ) ≤ g := g.cast_nonneg
        refine (hI.order_step hD hg hK𝒞 heq ih ((hR K hK𝒞 hK _ ih).mono ?_)).mono ?_
        · refine max_le ?_ ?_
          · linarith [le_max_left (max (σ - n) (g : ℝ) - 1) (g : ℝ)]
          · linarith [le_max_right (max (σ - n) (g : ℝ) - 1) (g : ℝ)]
        · push_cast
          refine max_le ?_ (le_max_right _ _)
          rw [sub_le_iff_le_add]
          refine max_le ?_ ?_
          · linarith [le_max_left (σ - (n + 1)) (g : ℝ)]
          · linarith [le_max_right (σ - (n + 1)) (g : ℝ)]
    obtain ⟨n, hn⟩ := exists_nat_ge (σ - g)
    exact (h2 n).mono (max_le (by linarith) le_rfl) K hK subset_rfl
  refine ⟨h1, fun τ => ?_⟩
  have h2 : ∀ n : ℕ, HasExpansionTo S I (g - n) := by
    intro n
    induction n with
    | zero => exact .of_hasOrder (by simpa using h1)
    | succ n ih =>
      have h3 := hI.expansion_step hD h1 heq ih (hE h1 _ ih)
      rwa [sub_sub] at h3
  exact (h2 (g - τ).toNat).mono (by omega)

end IsAverageFamily

end MolecularGround
