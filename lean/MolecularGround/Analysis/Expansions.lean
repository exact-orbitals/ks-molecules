module

public import MolecularGround.Analysis.Orders

/-!
# Expansions in exponentials with polynomial coefficients

A family `Z l a` has an expansion down to the exponent `τ` if it is a finite sum of terms
`e^{t l} Φₜ(l)(a)` with integers `t > τ` and `Φₜ` in `regularLog`, up to a remainder of the order
`τ`.

* The coefficients lie in every closed subspace that contains the values of the family
  (`mem_of_expansion`). In particular they are unique (`HasOrder.eq_zero_of_expansion`).
* If the derivative of a scalar family in `l` has an expansion, then the family has one
  (`HasExpansionTo.integrate`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
  {S : WeightScale H} {S' : WeightScale H'}

/-! ## Finite sums -/

/-- The factor `e^{t l}`. -/
def expFactor (𝒞 : Set (EuclideanSpace ℝ ι)) (H : Type*) [AddCommGroup H] [Module ℂ H] (t : ℤ) :
    (ℝ → OpenTest 𝒞 → H) →ₗ[ℂ] (ℝ → OpenTest 𝒞 → H) where
  toFun Φ l a := ((Real.exp (t * l) : ℝ) : ℂ) • Φ l a
  map_add' Φ Ψ := by
    ext l a
    exact smul_add _ _ _
  map_smul' c Φ := by
    ext l a
    exact smul_comm _ _ _

/-- The sum of the terms `e^{t l} Φₜ`. -/
def expSum : (ℤ →₀ regularLog 𝒞 H) →ₗ[ℂ] (ℝ → OpenTest 𝒞 → H) :=
  Finsupp.lsum ℂ fun t => (expFactor 𝒞 H t).comp (regularLog 𝒞 H).subtype

omit [DecidableEq ι] in
lemma expSum_apply (Φ : ℤ →₀ regularLog 𝒞 H) (l : ℝ) (a : OpenTest 𝒞) :
    expSum Φ l a = ∑ t ∈ Φ.support, ((Real.exp (t * l) : ℝ) : ℂ) • (Φ t).1 l a := by
  simp only [expSum, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply]
  rfl

omit [DecidableEq ι] in
@[simp] lemma expSum_single (t : ℤ) (Φ : regularLog 𝒞 H) (l : ℝ) (a : OpenTest 𝒞) :
    expSum (Finsupp.single t Φ) l a = ((Real.exp (t * l) : ℝ) : ℂ) • Φ.1 l a := by
  rw [expSum, Finsupp.lsum_single]
  rfl

omit [DecidableEq ι] in
lemma expSum_add_apply (Φ Ψ : ℤ →₀ regularLog 𝒞 H) (l : ℝ) (a : OpenTest 𝒞) :
    expSum (Φ + Ψ) l a = expSum Φ l a + expSum Ψ l a := by
  rw [map_add]
  rfl

lemma hasOrder_expSum {Φ : ℤ →₀ regularLog 𝒞 H} {σ : ℝ} (h : ∀ t ∈ Φ.support, (t : ℝ) ≤ σ) :
    HasOrder S 𝒞 (expSum Φ) σ := by
  refine (HasOrder.sum (s := Φ.support)
    (Z := fun t l a => ((Real.exp (t * l) : ℝ) : ℂ) • (Φ t).1 l a) fun t ht => ?_).congr
    fun l _ a => expSum_apply Φ l a
  have h1 : HasOrder S 𝒞 _ σ := ((regularLog.hasOrder S (Φ t).2).exp_pow_smul t 0 1).mono
    ((zero_add _).trans_le (h t ht))
  simpa only [one_mul, pow_zero, mul_one] using h1

/-- Every finite sum has some order. -/
lemma exists_hasOrder_expSum (S : WeightScale H) (Φ : ℤ →₀ regularLog 𝒞 H) :
    ∃ σ : ℕ, HasOrder S 𝒞 (expSum Φ) σ := by
  refine ⟨∑ t ∈ Φ.support, t.natAbs, hasOrder_expSum fun t ht => ?_⟩
  have h1 : t.natAbs ≤ ∑ t ∈ Φ.support, t.natAbs :=
    Finset.single_le_sum (f := fun t : ℤ => t.natAbs) (fun _ _ => Nat.zero_le _) ht
  have h2 : t ≤ ((∑ t ∈ Φ.support, t.natAbs : ℕ) : ℤ) :=
    Int.le_natAbs.trans (Int.ofNat_le.2 h1)
  have h3 : (t : ℝ) ≤ (((∑ t ∈ Φ.support, t.natAbs : ℕ) : ℤ) : ℝ) := Int.cast_le.2 h2
  rwa [Int.cast_natCast] at h3

lemma exists_expSum_map (B : H →ₗ[ℂ] H') (Φ : ℤ →₀ regularLog 𝒞 H) :
    ∃ Ψ : ℤ →₀ regularLog 𝒞 H', ∀ l a, expSum Ψ l a = B (expSum Φ l a) := by
  refine Φ.induction_linear ⟨0, fun l a => by simp⟩ (fun Φ Φ' h h' => ?_) fun t Φ => ?_
  · obtain ⟨Ψ, h⟩ := h
    obtain ⟨Ψ', h'⟩ := h'
    exact ⟨Ψ + Ψ', fun l a => by rw [expSum_add_apply, expSum_add_apply, map_add, h, h']⟩
  · refine ⟨Finsupp.single t ⟨_, regularLog.map Φ.2 B⟩, fun l a => ?_⟩
    rw [expSum_single, expSum_single, map_smul]

/-! ## Expansions -/

/-- `Z` is a finite sum of terms `e^{t l} Φₜ` with `t > τ`, up to a remainder of the order `τ`. -/
def HasExpansionTo (S : WeightScale H) (Z : ℝ → OpenTest 𝒞 → H) (τ : ℤ) : Prop :=
  ∃ Φ : ℤ →₀ regularLog 𝒞 H, (∀ t ∈ Φ.support, τ < t) ∧
    HasOrder S 𝒞 (fun l a => Z l a - expSum Φ l a) τ

namespace HasExpansionTo

variable {Z Z' : ℝ → OpenTest 𝒞 → H} {τ τ' : ℤ}

lemma of_hasOrder (h : HasOrder S 𝒞 Z τ) : HasExpansionTo S Z τ :=
  ⟨0, by simp, h.congr fun l _ a => by simp⟩

lemma congr (h : HasExpansionTo S Z τ) (h' : ∀ l ≥ 0, ∀ a, Z' l a = Z l a) :
    HasExpansionTo S Z' τ := by
  obtain ⟨Φ, h1, h2⟩ := h
  exact ⟨Φ, h1, h2.congr fun l hl a => by rw [h' l hl]⟩

/-- Terms of low order may be moved to the remainder. -/
lemma of_expSum (Φ : ℤ →₀ regularLog 𝒞 H)
    (h : HasOrder S 𝒞 (fun l a => Z l a - expSum Φ l a) τ) : HasExpansionTo S Z τ := by
  refine ⟨Φ.filter fun t => τ < t, fun t ht => ?_, ?_⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at ht
    exact ht.2
  · have h1 : HasOrder S 𝒞 (expSum (Φ.filter fun t => ¬τ < t)) τ := hasOrder_expSum fun t ht => by
      rw [Finsupp.support_filter, Finset.mem_filter] at ht
      exact Int.cast_le.2 (not_lt.1 ht.2)
    refine (h.add h1).congr fun l _ a => ?_
    have h2 : expSum Φ l a = expSum (Φ.filter fun t => τ < t) l a +
        expSum (Φ.filter fun t => ¬τ < t) l a := by
      rw [← expSum_add_apply, Finsupp.filter_add_filter_not]
    rw [h2]
    abel

lemma mono (h : HasExpansionTo S Z τ) (hτ : τ ≤ τ') : HasExpansionTo S Z τ' := by
  obtain ⟨Φ, -, h2⟩ := h
  exact of_expSum Φ (h2.mono (by exact_mod_cast hτ))

lemma exists_hasOrder (h : HasExpansionTo S Z τ) : ∃ σ : ℕ, HasOrder S 𝒞 Z σ := by
  obtain ⟨Φ, -, h2⟩ := h
  obtain ⟨σ, h3⟩ := exists_hasOrder_expSum S Φ
  refine ⟨σ + τ.natAbs, ((h2.mono ?_).add (h3.mono ?_)).congr fun l _ a =>
    (sub_add_cancel _ _).symm⟩
  · have h4 : (τ : ℝ) ≤ ((τ.natAbs : ℤ) : ℝ) := Int.cast_le.2 Int.le_natAbs
    rw [Int.cast_natCast] at h4
    rw [Nat.cast_add]
    linarith [σ.cast_nonneg (α := ℝ)]
  · rw [Nat.cast_add]
    linarith [τ.natAbs.cast_nonneg (α := ℝ)]

lemma add (h : HasExpansionTo S Z τ) (h' : HasExpansionTo S Z' τ) :
    HasExpansionTo S (fun l a => Z l a + Z' l a) τ := by
  obtain ⟨Φ, -, h2⟩ := h
  obtain ⟨Φ', -, h2'⟩ := h'
  refine of_expSum (Φ + Φ') ((h2.add h2').congr fun l _ a => ?_)
  rw [expSum_add_apply]
  abel

lemma sum {κ : Type*} {s : Finset κ} {Z : κ → ℝ → OpenTest 𝒞 → H}
    (h : ∀ i ∈ s, HasExpansionTo S (Z i) τ) : HasExpansionTo S (fun l a => ∑ i ∈ s, Z i l a) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_hasOrder (HasOrder.zero τ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A linear map acts on the coefficients. -/
lemma map {B : H →ₗ[ℂ] H'} (hB : IsScaleMap S S' B) (h : HasExpansionTo S Z τ) :
    HasExpansionTo S' (fun l a => B (Z l a)) τ := by
  obtain ⟨Φ, -, h2⟩ := h
  obtain ⟨Ψ, h3⟩ := exists_expSum_map B Φ
  exact of_expSum Ψ ((h2.map hB).congr fun l _ a => by rw [h3, map_sub])

/-- The factor `e^{p l} l^j` moves the exponents by `p`. -/
lemma exp_pow_smul (h : HasExpansionTo S Z τ) (p : ℤ) (j : ℕ) (c : ℂ) :
    HasExpansionTo S (fun l a => (c * ((Real.exp (p * l) * l ^ j : ℝ) : ℂ)) • Z l a) (τ + p) := by
  obtain ⟨Φ, -, h2⟩ := h
  have h3 : ∃ Ψ : ℤ →₀ regularLog 𝒞 H, ∀ l a, expSum Ψ l a =
      (c * ((Real.exp (p * l) * l ^ j : ℝ) : ℂ)) • expSum Φ l a := by
    refine Φ.induction_linear ⟨0, fun l a => by simp⟩ (fun Φ Φ' h h' => ?_) fun t Φ => ?_
    · obtain ⟨Ψ, h⟩ := h
      obtain ⟨Ψ', h'⟩ := h'
      exact ⟨Ψ + Ψ', fun l a => by rw [expSum_add_apply, expSum_add_apply, smul_add, h, h']⟩
    · refine ⟨Finsupp.single (t + p) (c • ⟨_, regularLog.pow_smul Φ.2 j⟩), fun l a => ?_⟩
      rw [expSum_single, expSum_single, Int.cast_add, add_mul, Real.exp_add]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_smul]
      push_cast
      ring_nf
  obtain ⟨Ψ, h3⟩ := h3
  refine of_expSum Ψ ?_
  rw [Int.cast_add]
  exact (h2.exp_pow_smul p j c).congr fun l _ a => by rw [h3, smul_sub]

lemma const_smul (h : HasExpansionTo S Z τ) (c : ℂ) :
    HasExpansionTo S (fun l a => c • Z l a) τ := by
  simpa using h.exp_pow_smul 0 0 c

lemma neg (h : HasExpansionTo S Z τ) : HasExpansionTo S (fun l a => -Z l a) τ := by
  simpa using h.const_smul (-1)

lemma sub (h : HasExpansionTo S Z τ) (h' : HasExpansionTo S Z' τ) :
    HasExpansionTo S (fun l a => Z l a - Z' l a) τ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma comp_testOp {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} (hT : IsTestOp T)
    (h : HasExpansionTo S Z τ) : HasExpansionTo S (fun l a => Z l (T a)) τ := by
  obtain ⟨Φ, -, h2⟩ := h
  have h3 : ∃ Ψ : ℤ →₀ regularLog 𝒞 H, ∀ l a, expSum Ψ l a = expSum Φ l (T a) := by
    refine Φ.induction_linear ⟨0, fun l a => by simp⟩ (fun Φ Φ' h h' => ?_) fun t Φ => ?_
    · obtain ⟨Ψ, h⟩ := h
      obtain ⟨Ψ', h'⟩ := h'
      exact ⟨Ψ + Ψ', fun l a => by rw [expSum_add_apply, expSum_add_apply, h, h']⟩
    · refine ⟨Finsupp.single t ⟨_, regularLog.comp_testOp Φ.2 hT⟩, fun l a => ?_⟩
      rw [expSum_single, expSum_single]
  obtain ⟨Ψ, h3⟩ := h3
  exact of_expSum Ψ ((h2.comp_testOp hT subset_rfl).congr fun l _ a => by rw [h3])

end HasExpansionTo

/-! ## Coefficients in closed subspaces -/

/-- Subspaces for the weights `w > 0` that shrink when `w` grows. The limit of a sequence in one of
them, in the norm with the same weight, lies in another one. -/
structure WeightScale.IsClosedFamily (S : WeightScale H) (𝓡 : ℝ → Submodule ℂ H) : Prop where
  antitone : Antitone 𝓡
  closed : ∀ w > 0, ∀ (v : ℕ → H) (x : H), (∀ n, v n ∈ 𝓡 w) →
    Tendsto (fun n => S.norm w (v n - x)) atTop (𝓝 0) → ∃ w' > 0, x ∈ 𝓡 w'

lemma WeightScale.isClosedFamily_bot (S : WeightScale H) : S.IsClosedFamily fun _ => ⊥ := by
  refine ⟨antitone_const, fun w hw v x hv h => ⟨w, hw, ?_⟩⟩
  have h1 : ∀ n, S.norm w (v n - x) = S.norm w (-x) := fun n => by
    rw [(Submodule.mem_bot ℂ).1 (hv n), zero_sub]
  simp only [h1] at h
  have h2 := S.definite w hw _ (tendsto_nhds_unique tendsto_const_nhds h)
  exact (Submodule.mem_bot ℂ).2 (neg_eq_zero.1 h2)

/-- The quotient of two functions `e^{t l} l^p`, for the lexicographic order of `(t, p)`. -/
lemma tendsto_exp_pow_div {t t₀ : ℝ} {p p₀ : ℕ} (h : t < t₀ ∨ t = t₀ ∧ p < p₀) :
    Tendsto (fun l : ℝ => Real.exp (t * l) * l ^ p / (Real.exp (t₀ * l) * l ^ p₀)) atTop (𝓝 0) := by
  rcases h with h | ⟨rfl, h⟩
  · have h1 : Tendsto (fun l : ℝ => l ^ p * Real.exp (-(t₀ - t) * l)) atTop (𝓝 0) := by
      refine (isLittleO_pow_exp_pos_mul_atTop (k := p) (sub_pos.2 h)).tendsto_div_nhds_zero.congr
        fun l => ?_
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 1] with l hl
      positivity
    · filter_upwards [eventually_ge_atTop 1] with l hl
      rw [div_le_iff₀ (by positivity)]
      have h2 : l ^ p * Real.exp (-(t₀ - t) * l) * (Real.exp (t₀ * l) * l ^ p₀) =
          Real.exp (t * l) * l ^ p * l ^ p₀ := by
        have : Real.exp (t * l) = Real.exp (-(t₀ - t) * l) * Real.exp (t₀ * l) := by
          rw [← Real.exp_add]
          ring_nf
        rw [this]
        ring
      rw [h2]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  · refine (tendsto_pow_div_pow_atTop_zero h).congr fun l => ?_
    rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

lemma mem_of_expansion_aux {𝓡 : ℝ → Submodule ℂ H} (h𝓡 : S.IsClosedFamily 𝓡) {σ C : ℝ}
    (V : ℤ × ℕ → H) (P : Finset (ℤ × ℕ)) :
    ∀ w > 0, ∀ F : ℝ → H, (∀ l ≥ 0, F l ∈ 𝓡 w) → (∀ p ∈ P, S.norm w (V p) < ⊤ ∧ σ < p.1) →
      (∀ l ≥ 0, S.norm w (F l - ∑ p ∈ P, ((Real.exp (p.1 * l) * l ^ p.2 : ℝ) : ℂ) • V p) ≤
        ENNReal.ofReal (C * Real.exp (σ * l))) → ∀ p ∈ P, ∃ w' > 0, V p ∈ 𝓡 w' := by
  induction hn : P.card generalizing P with
  | zero =>
    intro w _ F _ _ _ p hp
    rw [Finset.card_eq_zero.1 hn] at hp
    exact absurd hp (Finset.notMem_empty p)
  | succ n ih =>
    intro w hw F hF hV h
    obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image P (fun p => toLex p)
      (Finset.card_pos.1 (by omega))
    have hlt : ∀ p ∈ P.erase p₀, (p.1 : ℝ) < p₀.1 ∨ (p.1 : ℝ) = p₀.1 ∧ p.2 < p₀.2 := by
      intro p hp
      have h1 : toLex p < toLex p₀ := lt_of_le_of_ne (hmax p (Finset.mem_of_mem_erase hp))
        fun h => Finset.ne_of_mem_erase hp (toLex.injective h)
      rcases Prod.Lex.toLex_lt_toLex.1 h1 with h1 | ⟨h1, h2⟩
      · exact .inl (Int.cast_lt.2 h1)
      · exact .inr ⟨congrArg _ h1, h2⟩
    let g (p : ℤ × ℕ) (l : ℝ) : ℝ := Real.exp (p.1 * l) * l ^ p.2
    have hg : ∀ p, ∀ l > 0, 0 < g p l := fun p l hl => by positivity
    obtain ⟨w₀, hw₀, hmem⟩ : ∃ w' > 0, V p₀ ∈ 𝓡 w' := by
      refine h𝓡.closed w hw (fun n : ℕ => (((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • F (n + 1)) (V p₀)
        (fun n => (𝓡 w).smul_mem _ (hF _ (by positivity))) ?_
      have h1 : ∀ n : ℕ, S.norm w ((((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • F (n + 1) - V p₀) ≤
          ENNReal.ofReal ((g p₀ (n + 1))⁻¹ * (C * Real.exp (σ * (n + 1)))) +
            ∑ p ∈ P.erase p₀, ENNReal.ofReal (g p (n + 1) / g p₀ (n + 1)) * S.norm w (V p) := by
        intro n
        have hn : (0 : ℝ) < n + 1 := by positivity
        have h2 : (((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • F (n + 1) - V p₀ =
            (((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • (F (n + 1) - ∑ p ∈ P, ((g p (n + 1) : ℝ) : ℂ) • V p) +
              ∑ p ∈ P.erase p₀, ((g p (n + 1) / g p₀ (n + 1) : ℝ) : ℂ) • V p := by
          have h3 : (((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • ((g p₀ (n + 1) : ℝ) : ℂ) • V p₀ = V p₀ := by
            rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hg _ _ hn).ne',
              Complex.ofReal_one, one_smul]
          rw [← Finset.add_sum_erase _ _ hp₀, smul_sub, smul_add, h3, Finset.smul_sum]
          have h4 : ∀ p, (((g p₀ (n + 1))⁻¹ : ℝ) : ℂ) • ((g p (n + 1) : ℝ) : ℂ) • V p =
              ((g p (n + 1) / g p₀ (n + 1) : ℝ) : ℂ) • V p := fun p => by
            rw [smul_smul, ← Complex.ofReal_mul, div_eq_inv_mul]
          simp only [h4]
          abel
        have he : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := fun r hr => by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
        rw [h2]
        refine (S.add_le _ _ _).trans (add_le_add ?_ ((S.sum_le _ _ _).trans
          (Finset.sum_le_sum fun p _ => ?_)))
        · refine (S.smul_le _ _ _).trans ?_
          rw [he _ (inv_nonneg.2 (hg _ _ hn).le), ENNReal.ofReal_mul (inv_nonneg.2 (hg _ _ hn).le)]
          gcongr
          exact h _ hn.le
        · refine (S.smul_le _ _ _).trans_eq ?_
          rw [he _ (div_nonneg (hg _ _ hn).le (hg _ _ hn).le)]
      have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h5 : Tendsto (fun n : ℕ => ENNReal.ofReal ((g p₀ (n + 1))⁻¹ *
          (C * Real.exp (σ * (n + 1))))) atTop (𝓝 0) := by
        have h6 := ((tendsto_exp_pow_div (p := 0) (p₀ := p₀.2) (.inl (hV p₀ hp₀).2)).comp
          ht).const_mul C
        rw [mul_zero] at h6
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (h6.congr fun n => ?_)
        simp only [Function.comp_apply, pow_zero, mul_one, g]
        rw [div_eq_inv_mul]
        ring
      have h7 : Tendsto (fun n : ℕ => ∑ p ∈ P.erase p₀,
          ENNReal.ofReal (g p (n + 1) / g p₀ (n + 1)) * S.norm w (V p)) atTop (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := P.erase p₀)]
        refine tendsto_finsetSum _ fun p hp => ?_
        have h8 := ENNReal.tendsto_ofReal ((tendsto_exp_pow_div (hlt p hp)).comp ht)
        rw [ENNReal.ofReal_zero] at h8
        have h9 := ENNReal.Tendsto.mul_const (b := S.norm w (V p)) h8
          (.inr (hV p (Finset.mem_of_mem_erase hp)).1.ne)
        rwa [zero_mul] at h9
      have h10 := h5.add h7
      rw [add_zero] at h10
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h10
        (fun _ => zero_le) h1
    intro p hp
    by_cases hpp : p = p₀
    · exact ⟨w₀, hw₀, hpp ▸ hmem⟩
    · have hm1 := min_le_left w w₀
      refine ih (P.erase p₀) (by rw [Finset.card_erase_of_mem hp₀, hn]; rfl) (min w w₀)
        (lt_min hw hw₀) (fun l => F l - ((g p₀ l : ℝ) : ℂ) • V p₀)
        (fun l hl => Submodule.sub_mem _ (h𝓡.antitone hm1 (hF l hl))
          (Submodule.smul_mem _ _ (h𝓡.antitone (min_le_right _ _) hmem)))
        (fun p hp => ⟨(S.mono _ hm1).trans_lt (hV p (Finset.mem_of_mem_erase hp)).1,
          (hV p (Finset.mem_of_mem_erase hp)).2⟩) (fun l hl => (S.mono _ hm1).trans ?_) p
        (Finset.mem_erase.2 ⟨hpp, hp⟩)
      refine le_of_eq_of_le ?_ (h l hl)
      rw [← Finset.add_sum_erase _ _ hp₀, sub_sub]

/-- If a family with values in closed subspaces has an expansion, then its coefficients lie in the
subspaces. -/
theorem mem_of_expansion {𝓡 : ℝ → Submodule ℂ H} (h𝓡 : S.IsClosedFamily 𝓡) {F : ℝ → H}
    {σ w C : ℝ} {Φ : ℤ →₀ regularLog 𝒞 H} {a : OpenTest 𝒞} (hw : 0 < w)
    (hF : ∀ l ≥ 0, F l ∈ 𝓡 w) (hΦ : ∀ t ∈ Φ.support, σ < t)
    (h : ∀ l ≥ 0, S.norm w (F l - expSum Φ l a) ≤ ENNReal.ofReal (C * Real.exp (σ * l))) :
    ∀ t l, (Φ t).1 l a ∈ ⨆ w : Set.Ioi (0 : ℝ), 𝓡 w := by
  choose N V hV0 hV using fun t => regularLog.exists_coefficients (Φ t).2
  let n := ∑ t ∈ Φ.support, N t
  have hN : ∀ t ∈ Φ.support, ∀ l, (Φ t).1 l a =
      ∑ p ∈ Finset.range n, ((l ^ p : ℝ) : ℂ) • V t p a := by
    intro t ht l
    rw [hV]
    refine Finset.sum_subset (Finset.range_mono
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) ht)) fun p _ hp => ?_
    rw [hV0 t p (by simpa using hp), Pi.zero_apply, smul_zero]
  let P := Φ.support ×ˢ Finset.range n
  have hsum : ∀ l, expSum Φ l a =
      ∑ p ∈ P, ((Real.exp (p.1 * l) * l ^ p.2 : ℝ) : ℂ) • V p.1 p.2 a := by
    intro l
    rw [expSum_apply, Finset.sum_product]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hN t ht, Finset.smul_sum]
    simp only [smul_smul, Complex.ofReal_mul]
  -- a common weight for the remainder and for all coefficients
  choose u hu hu' using fun p : ℤ × ℕ => S.finite (V p.1 p.2 a)
  obtain ⟨w', hw', hw'w, hw'u⟩ : ∃ w' > 0, w' ≤ w ∧ ∀ p ∈ P, w' ≤ u p := by
    rcases P.eq_empty_or_nonempty with hP | hP
    · exact ⟨w, hw, le_rfl, by simp [hP]⟩
    · obtain ⟨p, -, hp⟩ := P.exists_min_image u hP
      exact ⟨min w (u p), lt_min hw (hu p), min_le_left _ _,
        fun q hq => (min_le_right _ _).trans (hp q hq)⟩
  have h1 := mem_of_expansion_aux h𝓡 (fun p : ℤ × ℕ => V p.1 p.2 a) P w' hw' F
    (fun l hl => h𝓡.antitone hw'w (hF l hl)) (σ := σ) (C := C)
    (fun p hp => ⟨(S.mono _ (hw'u p hp)).trans_lt (hu' p),
      hΦ _ (Finset.mem_product.1 hp).1⟩)
    (fun l hl => by rw [← hsum]; exact (S.mono _ hw'w).trans (h l hl))
  intro t l
  by_cases ht : t ∈ Φ.support
  · rw [hN t ht]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    obtain ⟨w₀, hw₀, h2⟩ := h1 (t, p) (Finset.mem_product.2 ⟨ht, hp⟩)
    exact Submodule.mem_iSup_of_mem (⟨w₀, hw₀⟩ : Set.Ioi (0 : ℝ)) h2
  · rw [Finsupp.notMem_support_iff.1 ht]
    exact Submodule.zero_mem _

/-- The same for a family of a given order, for all test functions `a` with support in `𝒰` for which
the values of the family lie in the subspaces. -/
theorem HasOrder.mem_of_expansion {𝓡 : ℝ → Submodule ℂ H} (h𝓡 : S.IsClosedFamily 𝓡)
    {𝒰 : Set (EuclideanSpace ℝ ι)} {Z : ℝ → OpenTest 𝒞 → H} {τ : ℤ} {Φ : ℤ →₀ regularLog 𝒞 H}
    (hΦ : ∀ t ∈ Φ.support, τ < t) (h : HasOrder S 𝒰 (fun l a => Z l a - expSum Φ l a) τ)
    {a : OpenTest 𝒞} (ha : tsupport a ⊆ 𝒰) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hZ : ∀ l ≥ 0, Z l a ∈ 𝓡 w₀) :
    ∀ t l, (Φ t).1 l a ∈ ⨆ w : Set.Ioi (0 : ℝ), 𝓡 w := by
  obtain ⟨k, w, C, hw, -, h1⟩ := h (tsupport a) a.isCompact ha (1 / 2) one_half_pos
  obtain ⟨M, hM⟩ := a.exists_derivBound k
  refine MolecularGround.mem_of_expansion h𝓡 (σ := τ + 1 / 2) (C := C * M) (lt_min hw hw₀)
    (fun l hl => h𝓡.antitone (min_le_right _ _) (hZ l hl)) (fun t ht => ?_)
    (fun l hl => (S.mono _ (min_le_left _ _)).trans (h1 a M a.eq_zero hM l hl))
  have h2 : (τ : ℝ) + 1 ≤ t := by exact_mod_cast hΦ t ht
  linarith

/-- An expansion of zero has the coefficients zero. -/
theorem HasOrder.eq_zero_of_expansion {𝒰 : Set (EuclideanSpace ℝ ι)} {τ : ℤ}
    {Φ : ℤ →₀ regularLog 𝒞 H} (hΦ : ∀ t ∈ Φ.support, τ < t) (h : HasOrder S 𝒰 (expSum Φ) τ)
    {a : OpenTest 𝒞} (ha : tsupport a ⊆ 𝒰) : ∀ t l, (Φ t).1 l a = 0 := fun t l => by
  have h1 := HasOrder.mem_of_expansion (Z := fun _ _ => (0 : H)) S.isClosedFamily_bot hΦ
    (h.neg.congr fun l _ a => by rw [zero_sub]) ha one_pos (fun _ _ => Submodule.zero_mem _) t l
  rwa [iSup_const, Submodule.mem_bot] at h1

/-! ## Integration in the logarithm -/

lemma norm_sub_le_of_deriv {u u' : ℝ → ℂ} {C s : ℝ} (hs : s ≠ 0)
    (h : ∀ l ≥ 0, HasDerivAt u (u' l) l) (hb : ∀ l ≥ 0, ‖u' l‖ ≤ C * Real.exp (s * l)) {l m : ℝ}
    (hl : 0 ≤ l) (hlm : l ≤ m) : ‖u m - u l‖ ≤ C * (Real.exp (s * m) - Real.exp (s * l)) / s := by
  have hB : ∀ x, HasDerivAt (fun x => C * (Real.exp (s * x) - Real.exp (s * l)) / s)
      (C * Real.exp (s * x)) x := fun x => by
    have h1 := ((((hasDerivAt_id x).const_mul s).exp.sub_const (Real.exp (s * l))).const_mul
      C).div_const s
    simp only [id, mul_one] at h1
    convert h1 using 1
    field_simp
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => u x - u l) (f' := u')
    (a := l) (b := m) (fun x hx => ?_) (fun x hx => ?_) ?_ hB (fun x hx => hb x (hl.trans hx.1))
    (Set.right_mem_Icc.2 hlm)
  · exact ((h x (hl.trans hx.1)).sub_const _).continuousAt.continuousWithinAt
  · exact ((h x (hl.trans hx.1)).sub_const _).hasDerivWithinAt
  · simp

/-- A function whose derivative decays exponentially has a limit. -/
lemma exists_limit_of_deriv {u u' : ℝ → ℂ} {C s : ℝ} (hs : s < 0) (hC : 0 ≤ C)
    (h : ∀ l ≥ 0, HasDerivAt u (u' l) l) (hb : ∀ l ≥ 0, ‖u' l‖ ≤ C * Real.exp (s * l)) :
    ∃ A, Tendsto (fun n : ℕ => u n) atTop (𝓝 A) := by
  have h1 : ∀ l m, 0 ≤ l → l ≤ m → ‖u m - u l‖ ≤ C / -s * Real.exp (s * l) := fun l m hl hlm => by
    refine (norm_sub_le_of_deriv hs.ne h hb hl hlm).trans ?_
    rw [div_le_iff_of_neg hs]
    have h2 : C / -s * Real.exp (s * l) * s = -(C * Real.exp (s * l)) := by
      have := hs.ne
      field_simp
    rw [h2]
    nlinarith [mul_nonneg hC (Real.exp_pos (s * m)).le]
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0'
    (fun n : ℕ => C / -s * Real.exp (s * n)) (fun n m hnm => ?_) ?_)
  · rw [dist_comm, dist_eq_norm]
    exact h1 n m n.cast_nonneg (Nat.cast_le.2 hnm)
  · have h3 : Tendsto (fun n : ℕ => s * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hs
    simpa using (Real.tendsto_exp_atBot.comp h3).const_mul (C / -s)

lemma norm_sub_limit_le {u u' : ℝ → ℂ} {C s : ℝ} (hs : s < 0) (hC : 0 ≤ C)
    (h : ∀ l ≥ 0, HasDerivAt u (u' l) l) (hb : ∀ l ≥ 0, ‖u' l‖ ≤ C * Real.exp (s * l)) {A : ℂ}
    (hA : Tendsto (fun n : ℕ => u n) atTop (𝓝 A)) {l : ℝ} (hl : 0 ≤ l) :
    ‖u l - A‖ ≤ C / -s * Real.exp (s * l) := by
  refine le_of_tendsto (tendsto_const_nhds.sub hA).norm ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with n hn
  rw [norm_sub_rev]
  refine (norm_sub_le_of_deriv hs.ne h hb hl hn).trans ?_
  rw [div_le_iff_of_neg hs]
  have h2 : C / -s * Real.exp (s * l) * s = -(C * Real.exp (s * l)) := by
    have := hs.ne
    field_simp
  rw [h2]
  nlinarith [mul_nonneg hC (Real.exp_pos (s * (n : ℝ))).le]

lemma scalar_norm_le {z : ℂ} {x w : ℝ} (hx : 0 ≤ x) :
    WeightScale.scalar.norm w z ≤ ENNReal.ofReal x ↔ ‖z‖ ≤ x := by
  change ‖z‖ₑ ≤ _ ↔ _
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hx]

/-- If the derivative of a scalar family has the order `σ ≥ 0`, then so has the family. -/
lemma HasOrder.integrate {u u' : ℝ → OpenTest 𝒞 → ℂ} {σ σ₀ : ℝ}
    {𝒰 : Set (EuclideanSpace ℝ ι)} (hσ : 0 ≤ σ)
    (hd : ∀ a, ∀ l ≥ 0, HasDerivAt (u · a) (u' l a) l) (hu : HasOrder .scalar 𝒰 u σ₀)
    (hu' : HasOrder .scalar 𝒰 u' σ) : HasOrder .scalar 𝒰 u σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := hu' K hK hK𝒰 κ hκ
  obtain ⟨k', w', C', -, hC', h2⟩ := hu K hK hK𝒰 1 one_pos
  have hs : 0 < σ + κ := add_pos_of_nonneg_of_pos hσ hκ
  refine ⟨max k k', w, C' + C / (σ + κ), hw, by positivity, fun a M ha hM l hl => ?_⟩
  have hM0 := hM.nonneg
  rw [scalar_norm_le (by positivity)]
  have h3 : ‖u 0 a‖ ≤ C' * M := by
    have h4 := h2 a M ha (hM.antitone (le_max_right _ _)) 0 le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h4
    exact (scalar_norm_le (by positivity)).1 h4
  have h5 := norm_sub_le_of_deriv (u := (u · a)) (C := C * M) (s := σ + κ) hs.ne' (hd a)
    (fun l hl => (scalar_norm_le (by positivity)).1
      (h1 a M ha (hM.antitone (le_max_left _ _)) l hl)) le_rfl hl
  rw [mul_zero, Real.exp_zero] at h5
  have h6 : 1 ≤ Real.exp ((σ + κ) * l) := Real.one_le_exp (by positivity)
  calc ‖u l a‖ ≤ ‖u 0 a‖ + ‖u l a - u 0 a‖ := by
        rw [add_comm]
        simpa using norm_add_le (u l a - u 0 a) (u 0 a)
    _ ≤ C' * M * Real.exp ((σ + κ) * l) + C * M * Real.exp ((σ + κ) * l) / (σ + κ) := by
        refine add_le_add (h3.trans (le_mul_of_one_le_right (by positivity) h6)) (h5.trans ?_)
        gcongr
        linarith
    _ = _ := by ring

/-- **Integration.** If the derivative of a scalar family has an expansion, then the family has one.
The last hypothesis says that a limit of the family is a smooth function of the direction. -/
theorem HasExpansionTo.integrate {f g : ℝ → OpenTest 𝒞 → ℂ} {τ : ℤ} {σ : ℝ}
    (hd : ∀ a, ∀ l ≥ 0, HasDerivAt (f · a) (g l a) l) (hf : HasOrder .scalar 𝒞 f σ)
    (hg : HasExpansionTo .scalar g τ)
    (hsm : ∀ (A : OpenTest 𝒞 → ℂ) (Φ : ℤ →₀ regularLog 𝒞 ℂ),
      HasOrder .scalar 𝒞 (fun l a => f l a - expSum Φ l a - A a) (-1) →
      ∃ α : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ α 𝒞 ∧ ∀ a : OpenTest 𝒞, A a = ∫ x, a x • α x) :
    HasExpansionTo .scalar f τ := by
  obtain ⟨Φ, -, hg⟩ := hg
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℤ →₀ regularLog 𝒞 ℂ, ∀ l a,
      HasDerivAt (fun l => expSum Ψ l a) (expSum Φ l a) l := by
    refine Φ.induction_linear ⟨0, fun l a => by simpa using hasDerivAt_const l (0 : ℂ)⟩
      (fun Φ Φ' h h' => ?_) fun t Φ => ?_
    · obtain ⟨Ψ, h⟩ := h
      obtain ⟨Ψ', h'⟩ := h'
      refine ⟨Ψ + Ψ', fun l a => ?_⟩
      simp only [expSum_add_apply]
      exact (h l a).add (h' l a)
    · obtain ⟨Ψ, hΨ, h⟩ := exists_antideriv Φ.2 t
      refine ⟨Finsupp.single t ⟨Ψ, hΨ⟩, fun l a => ?_⟩
      simp only [expSum_single, smul_eq_mul]
      exact h l a
  let u (l : ℝ) (a : OpenTest 𝒞) : ℂ := f l a - expSum Ψ l a
  have hu : ∀ a, ∀ l ≥ 0, HasDerivAt (u · a) (g l a - expSum Φ l a) l :=
    fun a l hl => (hd a l hl).sub (hΨ l a)
  rcases le_or_gt 0 τ with hτ | hτ
  · -- the remainder grows
    obtain ⟨σ', hσ'⟩ := exists_hasOrder_expSum .scalar Ψ
    have hu0 : HasOrder .scalar 𝒞 u (max σ σ') :=
      (hf.mono (le_max_left _ _)).sub (hσ'.mono (le_max_right _ _))
    exact .of_expSum Ψ (hu0.integrate (by exact_mod_cast hτ) hu hg)
  · -- the remainder has a limit
    have hτ1 : (τ : ℝ) ≤ -1 := by
      have h1 : τ ≤ -1 := by omega
      exact_mod_cast h1
    have hlim : ∀ a, ∃ A, Tendsto (fun n : ℕ => u n a) atTop (𝓝 A) := fun a => by
      obtain ⟨k, w, C, -, hC, h1⟩ := hg (tsupport a) a.isCompact a.2.2 (1 / 2) one_half_pos
      obtain ⟨M, hM⟩ := a.exists_derivBound k
      have hM0 := hM.nonneg
      exact exists_limit_of_deriv (u := (u · a)) (s := τ + 1 / 2) (C := C * M) (by linarith)
        (by positivity) (hu a) fun l hl => (scalar_norm_le (by positivity)).1
          (h1 a M a.eq_zero hM l hl)
    choose A hA using hlim
    have h1 : HasOrder .scalar 𝒞 (fun l a => u l a - A a) τ := by
      intro K hK hK𝒞 κ hκ
      obtain ⟨k, w, C, hw, hC, h1⟩ := hg K hK hK𝒞 (min κ (1 / 2)) (lt_min hκ one_half_pos)
      have hs : (τ : ℝ) + min κ (1 / 2) < 0 := by linarith [min_le_right κ (1 / 2)]
      have hs' : 0 < -((τ : ℝ) + min κ (1 / 2)) := by linarith
      refine ⟨k, w, C / -(τ + min κ (1 / 2)), hw, by positivity, fun a M ha hM l hl => ?_⟩
      have hM0 := hM.nonneg
      rw [scalar_norm_le (by positivity)]
      refine (norm_sub_limit_le (u := (u · a)) (C := C * M) hs (by positivity) (hu a)
        (fun l hl => (scalar_norm_le (by positivity)).1 (h1 a M ha hM l hl)) (hA a) hl).trans ?_
      rw [div_mul_eq_mul_div C]
      gcongr
      exact min_le_left _ _
    obtain ⟨α, hα, hAα⟩ := hsm A Ψ (h1.mono hτ1)
    refine .of_expSum (Ψ + Finsupp.single 0 ⟨_, regularLog.logTerm_mem (p := 0) hα (1 : ℂ)⟩)
      (h1.congr fun l _ a => ?_)
    rw [expSum_add_apply, expSum_single, hAα]
    simp only [logTerm, u]
    simp
    ring

end MolecularGround
