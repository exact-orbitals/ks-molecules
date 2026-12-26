module

public import MolecularGround.Analysis.Expansions

/-!
# Asymptotic series

If a family has expansions down to every exponent, then the expansions belong to one series
`∑ₜ e^{t l} Φₜ` over the integers `t` below some bound (`HasSeries`). The series is unique, and it
goes along with linear maps, with operators on the test functions and with factors `e^{kl} lʲ`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
  {S : WeightScale H} {S' : WeightScale H'}

/-- `Z` has the series `∑ₜ e^{t l} Φₜ`. -/
structure HasSeries (S : WeightScale H) (Z : ℝ → OpenTest 𝒞 → H) (Φ : ℤ → ℝ → OpenTest 𝒞 → H) :
    Prop where
  mem : ∀ t, Φ t ∈ regularLog 𝒞 H
  bound : ∃ N : ℤ, ∀ t > N, Φ t = 0
  order : ∀ N τ : ℤ, (∀ t > N, Φ t = 0) → HasOrder S 𝒞 (fun l a => Z l a -
    ∑ t ∈ Finset.Ioc τ N, ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a) τ

omit [DecidableEq ι] in
/-- A finite part of a series as a finitely supported function. -/
lemma exists_expSum_eq {Φ : ℤ → ℝ → OpenTest 𝒞 → H} (hΦ : ∀ t, Φ t ∈ regularLog 𝒞 H)
    (s : Finset ℤ) : ∃ Ψ : ℤ →₀ regularLog 𝒞 H, (∀ t ∈ Ψ.support, t ∈ s) ∧
      (∀ t ∈ s, (Ψ t).1 = Φ t) ∧
      ∀ l a, expSum Ψ l a = ∑ t ∈ s, ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a := by
  classical
  let Ψ : ℤ →₀ regularLog 𝒞 H := ∑ t ∈ s, Finsupp.single t ⟨Φ t, hΦ t⟩
  have h1 : ∀ t, Ψ t = if t ∈ s then ⟨Φ t, hΦ t⟩ else 0 := fun t => by
    simp only [Ψ, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact Finset.sum_ite_eq' s t _
  refine ⟨Ψ, fun t ht => ?_, fun t ht => by rw [h1, ite_eq_left ht], fun l a => ?_⟩
  · by_contra h
    exact Finsupp.mem_support_iff.1 ht (by rw [h1, ite_eq_right h])
  · simp only [Ψ, map_sum, Finset.sum_apply, expSum_single]

/-- A finite sum of the order `τ` has no terms above `τ`. -/
lemma expSum_eq_zero_of_order {Θ : ℤ →₀ regularLog 𝒞 H} {τ : ℤ} (h : HasOrder S 𝒞 (expSum Θ) τ)
    {t : ℤ} (ht : τ < t) : Θ t = 0 := by
  have h1 : HasOrder S 𝒞 (expSum (Θ.filter fun t => ¬τ < t)) τ := hasOrder_expSum fun t ht => by
    rw [Finsupp.support_filter, Finset.mem_filter] at ht
    exact Int.cast_le.2 (not_lt.1 ht.2)
  have h2 : HasOrder S 𝒞 (expSum (Θ.filter fun t => τ < t)) τ := (h.sub h1).congr fun l _ a => by
    rw [eq_sub_iff_add_eq, ← expSum_add_apply, Finsupp.filter_add_filter_not]
  refine Subtype.ext (funext fun l => funext fun a => ?_)
  have h4 := h2.eq_zero_of_expansion (fun t ht => by
    rw [Finsupp.support_filter, Finset.mem_filter] at ht
    exact ht.2) (a := a) a.2.2 t l
  rwa [Finsupp.filter_apply_pos _ _ ht] at h4

namespace HasSeries

variable {Z Z' : ℝ → OpenTest 𝒞 → H} {Φ Φ' : ℤ → ℝ → OpenTest 𝒞 → H}

/-- It is enough to have the bounds of the remainders for one `N`. -/
lemma of_bound (hΦ : ∀ t, Φ t ∈ regularLog 𝒞 H) {N : ℤ} (hN : ∀ t > N, Φ t = 0)
    (h : ∀ τ : ℤ, HasOrder S 𝒞 (fun l a => Z l a -
      ∑ t ∈ Finset.Ioc τ N, ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a) τ) : HasSeries S Z Φ := by
  refine ⟨hΦ, ⟨N, hN⟩, fun N' τ hN' => (h τ).congr fun l _ a => ?_⟩
  have h1 : ∀ N', (∀ t > N', Φ t = 0) →
      ∑ t ∈ Finset.Ioc τ N', ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a =
        ∑ t ∈ Finset.Ioc τ (max N N'), ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a := by
    intro N' hN'
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (le_max_right _ _)) fun t ht ht' => ?_
    rw [Finset.mem_Ioc] at ht ht'
    rw [hN' t (by omega)]
    simp
  have h2 : ∑ t ∈ Finset.Ioc τ N, ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a =
      ∑ t ∈ Finset.Ioc τ (max N N'), ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l a := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (le_max_left _ _)) fun t ht ht' => ?_
    rw [Finset.mem_Ioc] at ht ht'
    rw [hN t (by omega)]
    simp
  rw [h1 N' hN', h2]

lemma congr (h : HasSeries S Z Φ) (h' : ∀ l ≥ 0, ∀ a, Z' l a = Z l a) : HasSeries S Z' Φ :=
  ⟨h.mem, h.bound, fun N τ hN => (h.order N τ hN).congr fun l hl a => by rw [h' l hl]⟩

/-- The terms above the order vanish. -/
lemma eq_zero_of_order (h : HasSeries S Z Φ) {τ : ℤ} (hZ : HasOrder S 𝒞 Z τ) {t : ℤ} (ht : τ < t) :
    Φ t = 0 := by
  obtain ⟨N, hN⟩ := h.bound
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_expSum_eq h.mem (Finset.Ioc τ N)
  by_cases htN : t ≤ N
  · rw [← h2 t (Finset.mem_Ioc.2 ⟨ht, htN⟩),
      expSum_eq_zero_of_order (S := S) (Θ := Ψ) (τ := τ) ?_ ht]
    · rfl
    · refine (hZ.sub (h.order N τ hN)).congr fun l _ a => ?_
      rw [h3]
      abel
  · exact hN t (not_le.1 htN)

/-- A series gives the expansions. -/
lemma hasExpansionTo (h : HasSeries S Z Φ) (τ : ℤ) : HasExpansionTo S Z τ := by
  obtain ⟨N, hN⟩ := h.bound
  obtain ⟨Ψ, -, -, h1⟩ := exists_expSum_eq h.mem (Finset.Ioc τ N)
  exact .of_expSum Ψ ((h.order N τ hN).congr fun l _ a => by rw [h1])

lemma add (h : HasSeries S Z Φ) (h' : HasSeries S Z' Φ') :
    HasSeries S (fun l a => Z l a + Z' l a) fun t l a => Φ t l a + Φ' t l a := by
  obtain ⟨N, hN⟩ := h.bound
  obtain ⟨N', hN'⟩ := h'.bound
  have h1 : ∀ t > max N N', Φ t = 0 := fun t ht => hN t ((le_max_left _ _).trans_lt ht)
  have h2 : ∀ t > max N N', Φ' t = 0 := fun t ht => hN' t ((le_max_right _ _).trans_lt ht)
  refine of_bound (N := max N N') (fun t => Submodule.add_mem _ (h.mem t) (h'.mem t))
    (fun t ht => ?_) fun τ => ((h.order _ τ h1).add (h'.order _ τ h2)).congr fun l _ a => ?_
  · ext l a
    simp [h1 t ht, h2 t ht]
  · simp only [smul_add, Finset.sum_add_distrib]
    abel

lemma zero : HasSeries S (fun _ _ => 0 : ℝ → OpenTest 𝒞 → H) fun _ _ _ => 0 :=
  of_bound (N := 0) (fun _ => Submodule.zero_mem _) (fun _ _ => rfl) fun τ =>
    (HasOrder.zero _).congr fun l _ a => by simp

lemma sum {κ : Type*} {s : Finset κ} {Z : κ → ℝ → OpenTest 𝒞 → H}
    {Φ : κ → ℤ → ℝ → OpenTest 𝒞 → H} (h : ∀ j ∈ s, HasSeries S (Z j) (Φ j)) :
    HasSeries S (fun l a => ∑ j ∈ s, Z j l a) fun t l a => ∑ j ∈ s, Φ j t l a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Linear maps. -/
lemma map {B : H →ₗ[ℂ] H'} (hB : IsScaleMap S S' B) (h : HasSeries S Z Φ) :
    HasSeries S' (fun l a => B (Z l a)) fun t l a => B (Φ t l a) := by
  obtain ⟨N, hN⟩ := h.bound
  refine of_bound (N := N) (fun t => regularLog.map (h.mem t) B) (fun t ht => ?_)
    fun τ => ((h.order N τ hN).map hB).congr fun l _ a => ?_
  · ext l a
    simp [hN t ht]
  · simp only [map_sub, map_sum, map_smul]

/-- Operators on the test functions. -/
lemma comp_testOp {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} (hT : IsTestOp T) (h : HasSeries S Z Φ) :
    HasSeries S (fun l a => Z l (T a)) fun t l a => Φ t l (T a) := by
  obtain ⟨N, hN⟩ := h.bound
  refine of_bound (N := N) (fun t => regularLog.comp_testOp (h.mem t) hT) (fun t ht => ?_)
    fun τ => (h.order N τ hN).comp_testOp hT subset_rfl
  ext l a
  simp [hN t ht]

/-- A factor `c e^{kl} lʲ`. -/
lemma exp_pow_smul (h : HasSeries S Z Φ) (k : ℤ) (j : ℕ) (c : ℂ) :
    HasSeries S (fun l a => (c * ((Real.exp (k * l) * l ^ j : ℝ) : ℂ)) • Z l a)
      fun t l a => (c * ((l ^ j : ℝ) : ℂ)) • Φ (t - k) l a := by
  obtain ⟨N, hN⟩ := h.bound
  refine of_bound (N := N + k) (fun t => ?_) (fun t ht => ?_) fun τ => ?_
  · have h1 := Submodule.smul_mem _ c (regularLog.pow_smul (h.mem (t - k)) j)
    convert h1 using 1
    ext l a
    simp only [Pi.smul_apply, smul_smul]
  · ext l a
    simp [hN (t - k) (by omega)]
  · refine (((h.order N (τ - k) hN).exp_pow_smul k j c).mono (by push_cast; linarith)).congr
      fun l _ a => ?_
    rw [smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_bij' (fun t _ => t - k) (fun t _ => t + k)
      (fun t ht => by rw [Finset.mem_Ioc] at ht ⊢; omega)
      (fun t ht => by rw [Finset.mem_Ioc] at ht ⊢; omega) (fun t _ => by ring) (fun t _ => by ring)
      fun t _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have h1 : Real.exp (t * l) = Real.exp (k * l) * Real.exp (((t - k : ℤ) : ℝ) * l) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    push_cast
    ring

lemma const_smul (h : HasSeries S Z Φ) (c : ℂ) :
    HasSeries S (fun l a => c • Z l a) fun t l a => c • Φ t l a := by
  simpa using h.exp_pow_smul 0 0 c

lemma neg (h : HasSeries S Z Φ) : HasSeries S (fun l a => -Z l a) fun t l a => -Φ t l a := by
  simpa using h.const_smul (-1)

lemma sub (h : HasSeries S Z Φ) (h' : HasSeries S Z' Φ') :
    HasSeries S (fun l a => Z l a - Z' l a) fun t l a => Φ t l a - Φ' t l a := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- **Values in closed subspaces.** -/
lemma mem_of_forall {𝓡 : ℝ → Submodule ℂ H} (h𝓡 : S.IsClosedFamily 𝓡) (h : HasSeries S Z Φ)
    {a : OpenTest 𝒞} {w₀ : ℝ} (hw₀ : 0 < w₀) (hZ : ∀ l ≥ 0, Z l a ∈ 𝓡 w₀) (t : ℤ) (l : ℝ) :
    Φ t l a ∈ ⨆ w : Set.Ioi (0 : ℝ), 𝓡 w := by
  obtain ⟨N, hN⟩ := h.bound
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_expSum_eq h.mem (Finset.Ioc (t - 1) N)
  by_cases htN : t ≤ N
  · rw [← h2 t (Finset.mem_Ioc.2 ⟨by omega, htN⟩)]
    refine HasOrder.mem_of_expansion h𝓡 (τ := t - 1) (Z := Z) (𝒰 := 𝒞)
      (fun t' ht' => (Finset.mem_Ioc.1 (h1 t' ht')).1)
      ((h.order N (t - 1) hN).congr fun l _ a => by rw [h3]) a.2.2 hw₀ hZ t l
  · rw [hN t (not_le.1 htN)]
    exact Submodule.zero_mem _

/-- **A family with expansions down to every exponent has a series.** -/
theorem exists_of_expansions (h : ∀ τ, HasExpansionTo S Z τ) : ∃ Φ, HasSeries S Z Φ := by
  choose Ψ hΨ h1 using h
  have key : ∀ σ τ t, σ ≤ τ → τ < t → Ψ σ t = Ψ τ t := by
    intro σ τ t hστ ht
    have h2 : HasOrder S 𝒞 (expSum (Ψ σ - Ψ τ)) τ :=
      ((h1 τ).sub ((h1 σ).mono (by exact_mod_cast hστ))).congr fun l _ a => by
        have h3 : expSum (Ψ σ) l a = expSum (Ψ σ - Ψ τ) l a + expSum (Ψ τ) l a := by
          rw [← expSum_add_apply]
          exact congrArg (fun Θ => expSum Θ l a) (by ext; simp)
        rw [h3]
        abel
    have h3 := expSum_eq_zero_of_order h2 ht
    rwa [Finsupp.sub_apply, sub_eq_zero] at h3
  obtain ⟨N, hN⟩ := HasExpansionTo.exists_hasOrder ⟨Ψ 0, hΨ 0, h1 0⟩
  have hbig : ∀ τ t : ℤ, (N : ℤ) < t → Ψ τ t = 0 := by
    intro τ t ht
    by_cases hτ : τ < t
    · have h2 : HasOrder S 𝒞 (expSum (Ψ τ)) (max τ N : ℤ) := by
        refine ((hN.mono ?_).sub ((h1 τ).mono ?_)).congr fun l _ a => (sub_sub_cancel _ _).symm
        · exact_mod_cast le_max_right τ (N : ℤ)
        · exact_mod_cast le_max_left τ (N : ℤ)
      exact expSum_eq_zero_of_order h2 (max_lt hτ ht)
    · by_contra h
      exact hτ (hΨ τ t (Finsupp.mem_support_iff.2 h))
  refine ⟨fun t => (Ψ (t - 1) t).1, of_bound (N := N) (fun t => (Ψ (t - 1) t).2)
    (fun t ht => by rw [hbig _ t ht]; rfl) fun τ => (h1 τ).congr fun l _ a => ?_⟩
  rw [expSum_apply]
  congr 1
  symm
  have h4 : ∀ t ∈ Finset.Ioc τ N, (Ψ (t - 1) t).1 = (Ψ τ t).1 := fun t ht => by
    rw [Finset.mem_Ioc] at ht
    rw [← key τ (t - 1) t (by omega) (by omega)]
  refine Eq.trans (b := ∑ t ∈ Finset.Ioc τ (N : ℤ), ((Real.exp (t * l) : ℝ) : ℂ) • (Ψ τ t).1 l a) ?_
    (Finset.sum_congr rfl fun t ht => by rw [h4 t ht])
  refine (Finset.sum_subset (fun t ht => Finset.mem_Ioc.2 ⟨hΨ τ t ht, ?_⟩) fun t _ ht => ?_)
  · by_contra h
    exact Finsupp.mem_support_iff.1 ht (hbig τ t (not_le.1 h))
  · rw [Finsupp.notMem_support_iff.1 ht]
    simp

end HasSeries

end MolecularGround
