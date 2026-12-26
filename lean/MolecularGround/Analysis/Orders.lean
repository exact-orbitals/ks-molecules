module

public import MolecularGround.Analysis.ConeTests

/-!
# Orders of growth

A family `Z l a` of vectors depends on a real number `l`, the logarithm of a distance, and on a test
function `a` on an open set `𝒞`. The vectors have norms with weights (`WeightScale`). `HasOrder`
says that the family grows at most like `e^{(σ + κ) l}` for every `κ > 0`, with finitely many
derivatives of `a`.

`regularLog` is the space of the polynomials in `l` with coefficients `(∫ a c) v`, where `c` is
smooth on `𝒞` and `v` is a vector.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- Norms with weights on a complex vector space. The norm grows with the weight, and every vector
has a finite norm for some positive weight. -/
structure WeightScale (H : Type*) [AddCommGroup H] [Module ℂ H] where
  norm : ℝ → H → ℝ≥0∞
  add_le : ∀ w x y, norm w (x + y) ≤ norm w x + norm w y
  smul_le : ∀ w (c : ℂ) x, norm w (c • x) ≤ ‖c‖ₑ * norm w x
  mono : ∀ x, Monotone (norm · x)
  finite : ∀ x, ∃ w > 0, norm w x < ⊤
  definite : ∀ w > 0, ∀ x, norm w x = 0 → x = 0

namespace WeightScale

variable {H : Type*} [AddCommGroup H] [Module ℂ H] (S : WeightScale H)

lemma norm_zero (w : ℝ) : S.norm w 0 = 0 := by
  have h := S.smul_le w 0 0
  rwa [zero_smul, eNorm_zero, zero_mul, nonpos_iff_eq_zero] at h

lemma sum_le {κ : Type*} (w : ℝ) (s : Finset κ) (f : κ → H) :
    S.norm w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S.norm w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (S.add_le _ _ _).trans (by gcongr)

lemma neg_le (w : ℝ) (x : H) : S.norm w (-x) ≤ S.norm w x := by
  simpa using S.smul_le w (-1) x

/-- The complex numbers with the same norm for all weights. -/
def scalar : WeightScale ℂ where
  norm _ z := ‖z‖ₑ
  add_le _ _ _ := eNorm_add_le _ _
  smul_le _ _ _ := by rw [smul_eq_mul, eNorm_mul]
  mono _ _ _ _ := le_rfl
  finite _ := ⟨1, one_pos, eNorm_lt_top⟩
  definite _ _ _ h := eNorm_eq_zero.1 h

end WeightScale

/-- A linear map that costs an arbitrarily small part of the weight. -/
def IsScaleMap {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
    (S : WeightScale H) (S' : WeightScale H') (B : H →ₗ[ℂ] H') : Prop :=
  ∀ w > 0, ∃ w' > 0, ∃ C : NNReal, ∀ z, S'.norm w' (B z) ≤ C * S.norm w z

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 𝒰 : Set (EuclideanSpace ℝ ι)}
  {H H' : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup H'] [Module ℂ H']
  {S : WeightScale H} {S' : WeightScale H'}

/-! ## Orders -/

/-- The family `Z` has the order `σ` over compact subsets of `𝒰`. -/
def HasOrder (S : WeightScale H) (𝒰 : Set (EuclideanSpace ℝ ι)) (Z : ℝ → OpenTest 𝒞 → H)
    (σ : ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ 𝒰 → ∀ κ > 0, ∃ (k : ℕ) (w C : ℝ), 0 < w ∧ 0 ≤ C ∧
    ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → DerivBound k M a → ∀ l ≥ 0,
      S.norm w (Z l a) ≤ ENNReal.ofReal (C * M * Real.exp ((σ + κ) * l))

/-- A power of `l` is bounded by an exponential. -/
lemma exists_pow_le_exp (j : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, l ^ j ≤ C * Real.exp (κ * l) := by
  refine ⟨j.factorial / κ ^ j, by positivity, fun l hl => ?_⟩
  have h := Real.pow_div_factorial_le_exp (κ * l) (by positivity) j
  rw [mul_pow] at h
  have h1 : (0 : ℝ) < j.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ h1] at h
  linarith

namespace HasOrder

variable {Z Z' : ℝ → OpenTest 𝒞 → H} {σ σ' : ℝ}

lemma congr (h : HasOrder S 𝒰 Z σ) (h' : ∀ l ≥ 0, ∀ a, Z' l a = Z l a) : HasOrder S 𝒰 Z' σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 κ hκ
  exact ⟨k, w, C, hw, hC, fun a M ha hM l hl => by rw [h' l hl]; exact h1 a M ha hM l hl⟩

lemma mono (h : HasOrder S 𝒰 Z σ) (hσ : σ ≤ σ') : HasOrder S 𝒰 Z σ' := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 κ hκ
  refine ⟨k, w, C, hw, hC, fun a M ha hM l hl => (h1 a M ha hM l hl).trans ?_⟩
  have := hM.nonneg
  gcongr

lemma zero (σ : ℝ) : HasOrder S 𝒰 (fun _ _ => 0 : ℝ → OpenTest 𝒞 → H) σ :=
  fun _ _ _ _ _ => ⟨0, 1, 0, one_pos, le_rfl, fun _ _ _ _ _ _ => by simp [S.norm_zero]⟩

lemma add (h : HasOrder S 𝒰 Z σ) (h' : HasOrder S 𝒰 Z' σ) :
    HasOrder S 𝒰 (fun l a => Z l a + Z' l a) σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 κ hκ
  obtain ⟨k', w', C', hw', hC', h1'⟩ := h' K hK hK𝒰 κ hκ
  refine ⟨max k k', min w w', C + C', lt_min hw hw', by positivity, fun a M ha hM l hl => ?_⟩
  have h0 := hM.nonneg
  refine (S.add_le _ _ _).trans ?_
  rw [add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add
    ((S.mono _ (min_le_left _ _)).trans (h1 a M ha (hM.antitone (le_max_left _ _)) l hl))
    ((S.mono _ (min_le_right _ _)).trans (h1' a M ha (hM.antitone (le_max_right _ _)) l hl))

lemma sum {κ : Type*} {s : Finset κ} {Z : κ → ℝ → OpenTest 𝒞 → H}
    (h : ∀ i ∈ s, HasOrder S 𝒰 (Z i) σ) : HasOrder S 𝒰 (fun l a => ∑ i ∈ s, Z i l a) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero σ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A linear map does not change the order. -/
lemma map {B : H →ₗ[ℂ] H'} (hB : IsScaleMap S S' B) (h : HasOrder S 𝒰 Z σ) :
    HasOrder S' 𝒰 (fun l a => B (Z l a)) σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 κ hκ
  obtain ⟨w', hw', C', h2⟩ := hB w hw
  refine ⟨k, w', C' * C, hw', by positivity, fun a M ha hM l hl => (h2 _).trans ?_⟩
  have h3 : (C' : ℝ) * C * M * Real.exp ((σ + κ) * l) = C' * (C * M * Real.exp ((σ + κ) * l)) := by
    ring
  rw [h3, ENNReal.ofReal_mul (NNReal.coe_nonneg C'), ENNReal.ofReal_coe_nnreal]
  gcongr
  exact h1 a M ha hM l hl

/-- The factor `e^{τ l} l^j` raises the order by `τ`. -/
lemma exp_pow_smul (h : HasOrder S 𝒰 Z σ) (τ : ℝ) (j : ℕ) (c : ℂ) :
    HasOrder S 𝒰 (fun l a => (c * ((Real.exp (τ * l) * l ^ j : ℝ) : ℂ)) • Z l a) (σ + τ) := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 (κ / 2) (by positivity)
  obtain ⟨C', hC', h2⟩ := exists_pow_le_exp j (half_pos hκ)
  refine ⟨k, w, ‖c‖ * C' * C, hw, by positivity, fun a M ha hM l hl => (S.smul_le _ _ _).trans ?_⟩
  have h0 := hM.nonneg
  have h3 : ‖c * ((Real.exp (τ * l) * l ^ j : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal (‖c‖ * (Real.exp (τ * l) * l ^ j)) := by
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h3]
  refine (mul_le_mul_right (h1 a M ha hM l hl) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖c‖ * (Real.exp (τ * l) * l ^ j) * (C * M * Real.exp ((σ + κ / 2) * l))
      ≤ ‖c‖ * (Real.exp (τ * l) * (C' * Real.exp (κ / 2 * l))) *
          (C * M * Real.exp ((σ + κ / 2) * l)) := by
        gcongr
        exact h2 l hl
    _ = ‖c‖ * C' * C * M *
          (Real.exp (τ * l) * Real.exp (κ / 2 * l) * Real.exp ((σ + κ / 2) * l)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

lemma const_smul (h : HasOrder S 𝒰 Z σ) (c : ℂ) : HasOrder S 𝒰 (fun l a => c • Z l a) σ := by
  simpa using h.exp_pow_smul 0 0 c

lemma neg (h : HasOrder S 𝒰 Z σ) : HasOrder S 𝒰 (fun l a => -Z l a) σ := by
  simpa using h.const_smul (-1)

lemma sub (h : HasOrder S 𝒰 Z σ) (h' : HasOrder S 𝒰 Z' σ) :
    HasOrder S 𝒰 (fun l a => Z l a - Z' l a) σ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- A differential operator on the test functions does not change the order. -/
lemma comp_testOp {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} (hT : IsTestOp T) (h𝒰 : 𝒰 ⊆ 𝒞)
    (h : HasOrder S 𝒰 Z σ) : HasOrder S 𝒰 (fun l a => Z l (T a)) σ := by
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, C, hw, hC, h1⟩ := h K hK hK𝒰 κ hκ
  obtain ⟨k', C', hC', h2⟩ := hT.bound K hK (hK𝒰.trans h𝒰) k
  refine ⟨k', w, C * C', hw, by positivity, fun a M ha hM l hl => ?_⟩
  obtain ⟨h3, h4⟩ := h2 a M ha hM
  rw [mul_assoc C]
  exact h1 _ _ h3 h4 l hl

end HasOrder

/-! ## Polynomials in the logarithm -/

/-- The family `l^p (∫ a c) v`. -/
def logTerm (𝒞 : Set (EuclideanSpace ℝ ι)) (p : ℕ) (c : EuclideanSpace ℝ ι → ℂ) (v : H) (l : ℝ)
    (a : OpenTest 𝒞) : H :=
  ((l ^ p : ℝ) * ∫ x, a x • c x : ℂ) • v

/-- The polynomials in `l` with coefficients `(∫ a c) v`, with `c` smooth on `𝒞`. -/
def regularLog (𝒞 : Set (EuclideanSpace ℝ ι)) (H : Type*) [AddCommGroup H] [Module ℂ H] :
    Submodule ℂ (ℝ → OpenTest 𝒞 → H) :=
  Submodule.span ℂ {Φ | ∃ p c v, ContDiffOn ℝ ∞ c 𝒞 ∧ Φ = logTerm 𝒞 p c v}

namespace regularLog

omit [DecidableEq ι] in
lemma logTerm_mem {p : ℕ} {c : EuclideanSpace ℝ ι → ℂ} (hc : ContDiffOn ℝ ∞ c 𝒞) (v : H) :
    logTerm 𝒞 p c v ∈ regularLog 𝒞 H := Submodule.subset_span ⟨p, c, v, hc, rfl⟩

omit [DecidableEq ι] in
/-- To prove a property of all elements, prove it for the terms and for sums. -/
lemma induction {P : (ℝ → OpenTest 𝒞 → H) → Prop}
    (term : ∀ p c v, ContDiffOn ℝ ∞ c 𝒞 → P (logTerm 𝒞 p c v)) (zero : P 0)
    (add : ∀ Φ Ψ, P Φ → P Ψ → P (Φ + Ψ)) {Φ : ℝ → OpenTest 𝒞 → H} (h : Φ ∈ regularLog 𝒞 H) :
    P Φ := by
  refine Submodule.closure_induction (p := fun Φ _ => P Φ) zero (fun Φ Ψ _ _ => add Φ Ψ) ?_ h
  rintro r _ ⟨p, c, v, hc, rfl⟩
  have h1 : r • logTerm 𝒞 p c v = logTerm 𝒞 p c (r • v) := by
    ext l a
    simp only [Pi.smul_apply, logTerm]
    rw [smul_comm]
  rw [h1]
  exact term p c (r • v) hc

variable {Φ : ℝ → OpenTest 𝒞 → H}

omit [DecidableEq ι] in
lemma map (h : Φ ∈ regularLog 𝒞 H) (B : H →ₗ[ℂ] H') :
    (fun l a => B (Φ l a)) ∈ regularLog 𝒞 H' := by
  refine induction (P := fun Φ => (fun l a => B (Φ l a)) ∈ regularLog 𝒞 H')
    (fun p c v hc => ?_) ?_ (fun Φ Ψ h1 h2 => ?_) h
  · simp only [logTerm, map_smul]
    exact logTerm_mem hc (B v)
  · simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  · simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ h1 h2

omit [DecidableEq ι] in
lemma pow_smul (h : Φ ∈ regularLog 𝒞 H) (j : ℕ) :
    (fun l a => ((l ^ j : ℝ) : ℂ) • Φ l a) ∈ regularLog 𝒞 H := by
  refine induction (P := fun Φ => (fun l a => ((l ^ j : ℝ) : ℂ) • Φ l a) ∈ regularLog 𝒞 H)
    (fun p c v hc => ?_) ?_ (fun Φ Ψ h1 h2 => ?_) h
  · have h1 : (fun l a => ((l ^ j : ℝ) : ℂ) • logTerm 𝒞 p c v l a) = logTerm 𝒞 (j + p) c v := by
      ext l a
      simp only [logTerm, smul_smul, pow_add, Complex.ofReal_mul, mul_assoc]
    rw [h1]
    exact logTerm_mem hc v
  · simp only [Pi.zero_apply, smul_zero]
    exact Submodule.zero_mem _
  · simp only [Pi.add_apply, smul_add]
    exact Submodule.add_mem _ h1 h2

lemma comp_testOp (h : Φ ∈ regularLog 𝒞 H) {T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞} (hT : IsTestOp T) :
    (fun l a => Φ l (T a)) ∈ regularLog 𝒞 H := by
  refine induction (P := fun Φ => (fun l a => Φ l (T a)) ∈ regularLog 𝒞 H)
    (fun p c v hc => ?_) ?_ (fun Φ Ψ h1 h2 => ?_) h
  · obtain ⟨c', hc', h1⟩ := hT.adjoint c hc
    have h2 : (fun l a => logTerm 𝒞 p c v l (T a)) = logTerm 𝒞 p c' v := by
      ext l a
      simp only [logTerm, h1]
    rw [h2]
    exact logTerm_mem hc' v
  · exact Submodule.zero_mem _
  · exact Submodule.add_mem _ h1 h2

/-- The elements are of the order zero. -/
lemma hasOrder (S : WeightScale H) (h : Φ ∈ regularLog 𝒞 H) : HasOrder S 𝒞 Φ 0 := by
  refine induction (P := fun Φ => HasOrder S 𝒞 Φ 0) (fun p c v hc => ?_) (HasOrder.zero 0)
    (fun Φ Ψ h1 h2 => h1.add h2) h
  intro K hK hK𝒞 κ hκ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hK𝒞)
  obtain ⟨w, hw, hv⟩ := S.finite v
  obtain ⟨C, hC, h1⟩ := exists_pow_le_exp p hκ
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨0, w, C * (max B 0 * volume.real K) * (S.norm w v).toReal, hw, by positivity,
    fun a M ha hM l hl => (S.smul_le _ _ _).trans ?_⟩
  have hM0 := hM.nonneg
  have h2 : ‖∫ x, a x • c x‖ ≤ M * max B 0 * volume.real K := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx => by rw [ha x hx, zero_smul])]
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_
    rw [norm_smul]
    exact mul_le_mul (hM x) ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _) hM0
  conv_lhs => rw [← ENNReal.ofReal_toReal hv.ne, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), zero_add]
  calc l ^ p * ‖∫ x, a x • c x‖ * (S.norm w v).toReal
      ≤ C * Real.exp (κ * l) * (M * max B 0 * volume.real K) * (S.norm w v).toReal := by
        gcongr
        exact h1 l hl
    _ = _ := by ring

omit [DecidableEq ι] in
/-- The coefficients of the powers of `l`. -/
lemma exists_coefficients (h : Φ ∈ regularLog 𝒞 H) : ∃ (N : ℕ) (V : ℕ → OpenTest 𝒞 → H),
    (∀ p ≥ N, V p = 0) ∧ ∀ l a, Φ l a = ∑ p ∈ Finset.range N, ((l ^ p : ℝ) : ℂ) • V p a := by
  refine induction (P := fun Φ => ∃ (N : ℕ) (V : ℕ → OpenTest 𝒞 → H), (∀ p ≥ N, V p = 0) ∧
    ∀ l a, Φ l a = ∑ p ∈ Finset.range N, ((l ^ p : ℝ) : ℂ) • V p a)
    (fun p c v hc => ?_) ⟨0, 0, fun _ _ => rfl, fun _ _ => rfl⟩ (fun Φ Ψ h1 h2 => ?_) h
  · refine ⟨p + 1, fun q a => if q = p then (∫ x, a x • c x) • v else 0, fun q hq => ?_,
      fun l a => ?_⟩
    · ext a
      have h1 : q ≠ p := by omega
      simp [h1]
    · rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq])
        (fun hp => absurd (Finset.mem_range.2 (Nat.lt_succ_self p)) hp)]
      simp only [ite_true, smul_smul]
      rfl
  · obtain ⟨N, V, hV, h1⟩ := h1
    obtain ⟨N', V', hV', h2⟩ := h2
    refine ⟨max N N', V + V', fun p hp => ?_, fun l a => ?_⟩
    · rw [Pi.add_apply, hV p ((le_max_left _ _).trans hp), hV' p ((le_max_right _ _).trans hp),
        add_zero]
    · have h3 : ∀ (N N' : ℕ) (V : ℕ → OpenTest 𝒞 → H), N ≤ N' → (∀ p ≥ N, V p = 0) →
          ∑ p ∈ Finset.range N, ((l ^ p : ℝ) : ℂ) • V p a =
            ∑ p ∈ Finset.range N', ((l ^ p : ℝ) : ℂ) • V p a := fun N N' V hN hV =>
        Finset.sum_subset (Finset.range_mono hN) fun p _ hp => by
          rw [hV p (by simpa using hp), Pi.zero_apply, smul_zero]
      rw [Pi.add_apply, Pi.add_apply, h1, h2, h3 N _ V (le_max_left _ _) hV,
        h3 N' _ V' (le_max_right _ _) hV', ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, smul_add]

end regularLog

omit [DecidableEq ι] in
/-- A solution of `(∂ₗ + t) Ψ = Φ`. -/
lemma exists_antideriv {Φ : ℝ → OpenTest 𝒞 → ℂ} (h : Φ ∈ regularLog 𝒞 ℂ) (t : ℝ) :
    ∃ Ψ ∈ regularLog 𝒞 ℂ, ∀ l a, HasDerivAt (fun l => ((Real.exp (t * l) : ℝ) : ℂ) * Ψ l a)
      (((Real.exp (t * l) : ℝ) : ℂ) * Φ l a) l := by
  refine regularLog.induction (P := fun Φ => ∃ Ψ ∈ regularLog 𝒞 ℂ,
    ∀ l a, HasDerivAt (fun l => ((Real.exp (t * l) : ℝ) : ℂ) * Ψ l a)
      (((Real.exp (t * l) : ℝ) : ℂ) * Φ l a) l) (fun p c v hc => ?_)
    ⟨0, Submodule.zero_mem _, fun l a => by simpa using hasDerivAt_const l (0 : ℂ)⟩
    (fun Φ Φ' h1 h2 => ?_) h
  · have hpow : ∀ (p : ℕ) (l : ℝ), HasDerivAt (fun l : ℝ => ((l ^ p : ℝ) : ℂ))
        ((p * l ^ (p - 1) : ℝ) : ℂ) l := fun p l => (hasDerivAt_pow p l).ofReal_comp
    by_cases ht : t = 0
    · refine ⟨((p + 1 : ℂ)⁻¹) • logTerm 𝒞 (p + 1) c v,
        Submodule.smul_mem _ _ (regularLog.logTerm_mem hc v), fun l a => ?_⟩
      have h1 := ((hpow (p + 1) l).mul_const (∫ x, a x • c x)).mul_const v |>.const_mul
        ((p + 1 : ℂ)⁻¹)
      have h2 : (p + 1 : ℂ) ≠ 0 := by exact_mod_cast p.succ_ne_zero
      simp only [ht, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, Pi.smul_apply, logTerm,
        smul_eq_mul]
      convert h1 using 1
      push_cast
      field_simp
    · have hexp : ∀ l : ℝ, HasDerivAt (fun l : ℝ => ((Real.exp (t * l) : ℝ) : ℂ))
          ((Real.exp (t * l) * t : ℝ) : ℂ) l := fun l => by
        have := ((hasDerivAt_id l).const_mul t).exp.ofReal_comp
        simpa using this
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      induction p with
      | zero =>
        refine ⟨((t : ℂ)⁻¹) • logTerm 𝒞 0 c v,
          Submodule.smul_mem _ _ (regularLog.logTerm_mem hc v), fun l a => ?_⟩
        have h1 := (hexp l).mul_const ((t : ℂ)⁻¹ * ((∫ x, a x • c x) * v))
        simp only [Pi.smul_apply, logTerm, smul_eq_mul, pow_zero, Complex.ofReal_one, one_mul]
        convert h1 using 1
        push_cast
        field_simp
      | succ p ih =>
        obtain ⟨Ψ, hΨ, h1⟩ := ih
        refine ⟨((t : ℂ)⁻¹) • logTerm 𝒞 (p + 1) c v - ((p + 1 : ℂ) / t) • Ψ,
          Submodule.sub_mem _ (Submodule.smul_mem _ _ (regularLog.logTerm_mem hc v))
            (Submodule.smul_mem _ _ hΨ), fun l a => ?_⟩
        have h2 := ((hexp l).mul ((hpow (p + 1) l).mul_const
          ((t : ℂ)⁻¹ * ((∫ x, a x • c x) * v)))).sub ((h1 l a).const_mul ((p + 1 : ℂ) / t))
        simp only [Pi.sub_apply, Pi.smul_apply, logTerm, smul_eq_mul]
        convert h2 using 1
        · ext l
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring
        · simp only [logTerm, smul_eq_mul, Nat.add_sub_cancel]
          push_cast
          field_simp
          ring
  · obtain ⟨Ψ, hΨ, h1⟩ := h1
    obtain ⟨Ψ', hΨ', h2⟩ := h2
    refine ⟨Ψ + Ψ', Submodule.add_mem _ hΨ hΨ', fun l a => ?_⟩
    simp only [Pi.add_apply, mul_add]
    exact (h1 l a).add (h2 l a)

end MolecularGround
