module

public import MolecularGround.Analysis.LeavingRotations
public import MolecularGround.Analysis.Multipoles

/-!
# Factors with bounded difference quotients

A family of functions `σ s` is a symbol of degree `p` and order `k` if `|σ s x| ≤ C |X|^p` for small
`s` and `x` near the direction `ν`, and if the same holds for the first `k` families of difference
quotients along a rotation of the electrons that leave. Products and sums of symbols are symbols.
The Coulomb energy of the electrons that leave is a symbol of degree `-1` and of every order
(`isSymbol_tagEnergy`), and a smooth homogeneous function of `X` is a symbol of its degree
(`isSymbol_of_hasDegree`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

namespace Division

variable (e : Division n m q) {a b : Fin m × Fin 3} (h : a ≠ b) (ν : Config m)

/-- The family is at most of the order `|X|^p`. -/
def IsBoundedSymbol (p : ℝ) (σ : ℝ → Config n → ℝ) : Prop :=
  (∀ s, Measurable (σ s)) ∧ ∃ t > 0, ∃ C : ℝ, ∀ s ∈ Set.Ioc 0 t, ∀ x ∈ e.patch ν t,
    |σ s x| ≤ C * ‖e.leaving x‖ ^ p

/-- The family and its first `k` difference quotients are at most of the order `|X|^p`. -/
def IsSymbol (p : ℝ) : ℕ → (ℝ → Config n → ℝ) → Prop
  | 0, σ => e.IsBoundedSymbol ν p σ
  | k + 1, σ => e.IsBoundedSymbol ν p σ ∧ IsSymbol p k (e.turnDiff h σ)

/-- Two families agree for small `s` near the direction `ν`. -/
def AgreeNear (σ τ : ℝ → Config n → ℝ) : Prop :=
  ∃ t > 0, ∀ s ∈ Set.Ioc 0 t, ∀ x ∈ e.patch ν t, σ s x = τ s x

variable {e h ν} {p p' : ℝ} {k : ℕ} {σ τ : ℝ → Config n → ℝ}

lemma measurable_turned (hσ : ∀ s, Measurable (σ s)) (s : ℝ) : Measurable (e.turned h σ s) :=
  (hσ s).comp (e.continuous_turn h s).measurable

lemma measurable_turnDiff (hσ : ∀ s, Measurable (σ s)) (s : ℝ) :
    Measurable (e.turnDiff h σ s) :=
  ((measurable_turned (h := h) hσ s).sub (hσ s)).const_smul s⁻¹

lemma AgreeNear.turnDiff (hν : ‖ν‖ = 1) (h1 : e.AgreeNear ν σ τ) :
    e.AgreeNear ν (e.turnDiff h σ) (e.turnDiff h τ) := by
  obtain ⟨t, ht, h2⟩ := h1
  refine ⟨t / 2, by positivity, fun s hs x hx => ?_⟩
  have hs' : s ∈ Set.Ioc 0 t := ⟨hs.1, hs.2.trans (by linarith)⟩
  rw [Division.turnDiff, Division.turnDiff,
    h2 s hs' x (e.patch_mono (by positivity) (by linarith) hx),
    h2 s hs' _ (e.turn_mem_patch h hν ht hx (by rw [abs_of_pos hs.1]; exact hs.2))]

lemma IsBoundedSymbol.congr (h1 : e.IsBoundedSymbol ν p σ) (h2 : e.AgreeNear ν σ τ)
    (hτ : ∀ s, Measurable (τ s)) : e.IsBoundedSymbol ν p τ := by
  obtain ⟨-, t, ht, C, h3⟩ := h1
  obtain ⟨t', ht', h4⟩ := h2
  refine ⟨hτ, min t t', by positivity, C, fun s hs x hx => ?_⟩
  rw [← h4 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x
    (e.patch_mono (by positivity) (min_le_right _ _) hx)]
  exact h3 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x
    (e.patch_mono (by positivity) (min_le_left _ _) hx)

lemma IsBoundedSymbol.turned (hν : ‖ν‖ = 1) (h1 : e.IsBoundedSymbol ν p σ) :
    e.IsBoundedSymbol ν p (e.turned h σ) := by
  obtain ⟨h0, t, ht, C, h2⟩ := h1
  refine ⟨measurable_turned h0, t / 2, by positivity, C, fun s hs x hx => ?_⟩
  have h3 := h2 s ⟨hs.1, hs.2.trans (by linarith)⟩ _
    (e.turn_mem_patch h hν ht hx (by rw [abs_of_pos hs.1]; exact hs.2))
  rwa [norm_leaving_turn] at h3

lemma IsBoundedSymbol.add (h1 : e.IsBoundedSymbol ν p σ) (h2 : e.IsBoundedSymbol ν p τ) :
    e.IsBoundedSymbol ν p fun s x => σ s x + τ s x := by
  obtain ⟨m1, t, ht, C, h1⟩ := h1
  obtain ⟨m2, t', ht', C', h2⟩ := h2
  refine ⟨fun s => (m1 s).add (m2 s), min t t', by positivity, C + C', fun s hs x hx => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x
      (e.patch_mono (by positivity) (min_le_left _ _) hx))
    (h2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ x
      (e.patch_mono (by positivity) (min_le_right _ _) hx))

lemma IsBoundedSymbol.mul (hν : ‖ν‖ = 1) (h1 : e.IsBoundedSymbol ν p σ)
    (h2 : e.IsBoundedSymbol ν p' τ) : e.IsBoundedSymbol ν (p + p') fun s x => σ s x * τ s x := by
  obtain ⟨m1, t, ht, C, h1⟩ := h1
  obtain ⟨m2, t', ht', C', h2⟩ := h2
  refine ⟨fun s => (m1 s).mul (m2 s), min (min t t') (1 / 2), by positivity, C * C',
    fun s hs x hx => ?_⟩
  have h3 : (0 : ℝ) < min (min t t') (1 / 2) := by positivity
  have h4 := e.patch_geometry hν h3 (min_le_right _ _) hx
  have h5 := h1 s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ x
    (e.patch_mono h3 ((min_le_left _ _).trans (min_le_left _ _)) hx)
  have h6 := h2 s ⟨hs.1, hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ x
    (e.patch_mono h3 ((min_le_left _ _).trans (min_le_right _ _)) hx)
  rw [abs_mul, Real.rpow_add (by linarith [h4.1])]
  refine (mul_le_mul h5 h6 (abs_nonneg _) ((abs_nonneg _).trans h5)).trans (le_of_eq (by ring))

lemma IsBoundedSymbol.weaken (hν : ‖ν‖ = 1) (h1 : e.IsBoundedSymbol ν p σ) (hp : p ≤ p') :
    e.IsBoundedSymbol ν p' σ := by
  obtain ⟨m1, t, ht, C, h1⟩ := h1
  refine ⟨m1, min t (1 / 2), by positivity, |C|, fun s hs x hx => ?_⟩
  have h4 := e.patch_geometry hν (by positivity) (min_le_right _ _) hx
  have h5 := h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ x
    (e.patch_mono (by positivity) (min_le_left _ _) hx)
  have h6 := Real.rpow_nonneg (norm_nonneg (e.leaving x)) p
  exact h5.trans (mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le h4.1 hp) h6
    (abs_nonneg C))

/-! ## Rules for symbols -/

lemma IsSymbol.of_succ (h1 : e.IsSymbol h ν p (k + 1) σ) : e.IsSymbol h ν p k σ := by
  induction k generalizing σ with
  | zero => exact h1.1
  | succ k ih => exact ⟨h1.1, ih h1.2⟩

lemma IsSymbol.congr (hν : ‖ν‖ = 1) (h1 : e.IsSymbol h ν p k σ) (h2 : e.AgreeNear ν σ τ)
    (hτ : ∀ s, Measurable (τ s)) : e.IsSymbol h ν p k τ := by
  induction k generalizing σ τ with
  | zero => exact h1.congr h2 hτ
  | succ k ih => exact ⟨h1.1.congr h2 hτ, ih h1.2 (h2.turnDiff hν) (measurable_turnDiff hτ)⟩

lemma IsSymbol.turned (hν : ‖ν‖ = 1) (h1 : e.IsSymbol h ν p k σ) :
    e.IsSymbol h ν p k (e.turned h σ) := by
  induction k generalizing σ with
  | zero => exact IsBoundedSymbol.turned hν h1
  | succ k ih => exact ⟨h1.1.turned hν, ih h1.2⟩

lemma IsSymbol.add (h1 : e.IsSymbol h ν p k σ) (h2 : e.IsSymbol h ν p k τ) :
    e.IsSymbol h ν p k fun s x => σ s x + τ s x := by
  induction k generalizing σ τ with
  | zero => exact IsBoundedSymbol.add h1 h2
  | succ k ih =>
    refine ⟨h1.1.add h2.1, ?_⟩
    rw [e.turnDiff_add]
    exact ih h1.2 h2.2

lemma IsSymbol.mul (hν : ‖ν‖ = 1) (h1 : e.IsSymbol h ν p k σ) (h2 : e.IsSymbol h ν p' k τ) :
    e.IsSymbol h ν (p + p') k fun s x => σ s x * τ s x := by
  induction k generalizing σ τ with
  | zero => exact IsBoundedSymbol.mul hν h1 h2
  | succ k ih =>
    refine ⟨h1.1.mul hν h2.1, ?_⟩
    have h3 := e.turnDiff_smul h σ τ
    simp only [smul_eq_mul] at h3
    rw [h3]
    exact (ih h1.2 (h2.of_succ.turned hν)).add (ih h1.of_succ h2.2)

lemma IsSymbol.weaken (hν : ‖ν‖ = 1) (h1 : e.IsSymbol h ν p k σ) (hp : p ≤ p') :
    e.IsSymbol h ν p' k σ := by
  induction k generalizing σ with
  | zero => exact IsBoundedSymbol.weaken hν h1 hp
  | succ k ih => exact ⟨h1.1.weaken hν hp, ih h1.2⟩

lemma isSymbol_zero : e.IsSymbol h ν p k fun _ _ => 0 := by
  have h0 : e.IsBoundedSymbol ν p fun _ _ => 0 :=
    ⟨fun _ => measurable_const, 1, one_pos, 0, fun s _ x _ => by simp⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    refine ⟨h0, ?_⟩
    have h1 : e.turnDiff h (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
      funext s x
      simp [Division.turnDiff]
    rwa [h1]

lemma isSymbol_const (c : ℝ) : e.IsSymbol h ν 0 k fun _ _ => c := by
  have h0 : e.IsBoundedSymbol ν 0 fun _ _ => c :=
    ⟨fun _ => measurable_const, 1, one_pos, |c|, fun s _ x _ => by simp⟩
  cases k with
  | zero => exact h0
  | succ k =>
    refine ⟨h0, ?_⟩
    have h1 : e.turnDiff h (fun _ _ => c) = fun _ _ => 0 := by
      funext s x
      simp [Division.turnDiff]
    rw [h1]
    exact isSymbol_zero

lemma IsSymbol.const_mul (hν : ‖ν‖ = 1) (h1 : e.IsSymbol h ν p k σ) (c : ℝ) :
    e.IsSymbol h ν p k fun s x => c * σ s x := by
  simpa only [zero_add] using (isSymbol_const c).mul hν h1

lemma isSymbol_sum {ι : Type*} {s : Finset ι} {σ : ι → ℝ → Config n → ℝ}
    (h1 : ∀ i ∈ s, e.IsSymbol h ν p k (σ i)) :
    e.IsSymbol h ν p k fun t x => ∑ i ∈ s, σ i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSymbol_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h1 i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h1 j (Finset.mem_insert_of_mem hj))

/-! ## Examples -/

/-- Bounded families of linear functions. -/
lemma isSymbol_linear (hν : ‖ν‖ = 1) {C : ℝ} {ℓ : ℝ → Config n →L[ℝ] ℝ} (hℓ : ∀ s, ‖ℓ s‖ ≤ C) :
    e.IsSymbol h ν 1 k fun s x => ℓ s x := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hℓ 0)
  have h0 : ∀ ℓ : ℝ → Config n →L[ℝ] ℝ, (∀ s, ‖ℓ s‖ ≤ C) →
      e.IsBoundedSymbol ν 1 fun s x => ℓ s x := fun ℓ hℓ => by
    refine ⟨fun s => (ℓ s).continuous.measurable, 1 / 2, by positivity, C * 2, fun s _ x hx => ?_⟩
    have h1 := (e.patch_geometry hν (by positivity) le_rfl hx).2.1
    rw [Real.rpow_one, mul_assoc, ← Real.norm_eq_abs]
    exact ((ℓ s).le_of_opNorm_le (hℓ s) x).trans (mul_le_mul_of_nonneg_left h1 hC)
  induction k generalizing ℓ with
  | zero => exact h0 ℓ hℓ
  | succ k ih =>
    refine ⟨h0 ℓ hℓ, ?_⟩
    have h1 : e.turnDiff h (fun s x => ℓ s x) = fun s x => (s⁻¹ • ((ℓ s).comp
        ((e.turn h s).toContinuousLinearEquiv : Config n →L[ℝ] Config n) - ℓ s)) x := by
      funext s x
      simp [Division.turnDiff]
    rw [h1]
    refine ih fun s => ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
    have h2 : (s⁻¹ • ((ℓ s).comp ((e.turn h s).toContinuousLinearEquiv : Config n →L[ℝ] Config n)
        - ℓ s)) x = s⁻¹ * ℓ s (e.turn h s x - x) := by
      simp
    rw [h2, norm_mul, norm_inv, Real.norm_eq_abs s]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using mul_nonneg hC (norm_nonneg x)
    · rw [inv_mul_le_iff₀ (abs_pos.2 hs)]
      refine ((ℓ s).le_of_opNorm_le (hℓ s) _).trans ?_
      refine (mul_le_mul_of_nonneg_left (e.norm_turn_sub_le h s x) hC).trans (le_of_eq (by ring))

/-- The square of a distance. -/
lemma isSymbol_dist_sq (hν : ‖ν‖ = 1) (L : Config n →L[ℝ] R3) (c : R3) :
    e.IsSymbol h ν 2 k fun _ x => ‖L x - c‖ ^ 2 := by
  have h1 : ∀ i, e.IsSymbol h ν 1 k fun _ x => (L x - c) i := fun i => by
    have h2 : e.IsSymbol h ν 1 k fun _ x => ((EuclideanSpace.proj i).comp L) x :=
      isSymbol_linear hν (C := ‖(EuclideanSpace.proj i : R3 →L[ℝ] ℝ).comp L‖) fun _ => le_rfl
    refine (h2.add ((isSymbol_const (-(c i))).weaken hν zero_le_one)).congr hν
      ⟨1, one_pos, fun s _ x _ => ?_⟩ fun s => ?_
    · simp [sub_eq_add_neg]
    · fun_prop
  have h2 := isSymbol_sum (s := Finset.univ) fun i _ => (h1 i).mul hν (h1 i)
  rw [one_add_one_eq_two] at h2
  convert h2 using 3 with s x
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- The inverse of a distance of the order `|X|`. -/
lemma isSymbol_inv_dist (hν : ‖ν‖ = 1) (L : Config n →L[ℝ] R3) (c : R3) {C t : ℝ} (hC : 0 < C)
    (ht : 0 < t) (h1 : ∀ x ∈ e.patch ν t, C * ‖e.leaving x‖ ≤ ‖L x - c‖) :
    e.IsSymbol h ν (-1) k fun _ x => ‖L x - c‖⁻¹ := by
  set ρ : Config n → ℝ := fun x => ‖L x - c‖ with hρ
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => norm_nonneg _
  have hρm : Measurable ρ := by fun_prop
  set t₀ := min t (1 / 2) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  have hlow : ∀ x ∈ e.patch ν t₀, 0 < C * ‖e.leaving x‖ ∧ C * ‖e.leaving x‖ ≤ ρ x := fun x hx => by
    have h2 := (e.patch_geometry hν ht₀0 (min_le_right _ _) hx).1
    exact ⟨by positivity, h1 x (e.patch_mono ht₀0 (min_le_left _ _) hx)⟩
  have hinv : ∀ x : Config n, 0 < C * ‖e.leaving x‖ →
      (C * ‖e.leaving x‖)⁻¹ = C⁻¹ * ‖e.leaving x‖ ^ (-1 : ℝ) := fun x _ => by
    rw [mul_inv, Real.rpow_neg_one]
  -- The inverse of the sum of the two distances.
  set τ : ℝ → Config n → ℝ := fun s x => (ρ x + ρ (e.turn h s x))⁻¹ with hτ
  set σ : ℝ → Config n → ℝ := fun _ x => (ρ x)⁻¹ with hσ
  have hσm : ∀ s, Measurable (σ s) := fun s => hρm.inv
  have hτm : ∀ s, Measurable (τ s) := fun s =>
    (hρm.add (hρm.comp (e.continuous_turn h s).measurable)).inv
  have bσ : e.IsBoundedSymbol ν (-1) σ := by
    refine ⟨hσm, t₀, ht₀0, C⁻¹, fun s _ x hx => ?_⟩
    obtain ⟨h2, h3⟩ := hlow x hx
    rw [abs_of_nonneg (inv_nonneg.2 (hρ0 x)), ← hinv x h2]
    exact inv_anti₀ h2 h3
  have bτ : e.IsBoundedSymbol ν (-1) τ := by
    refine ⟨hτm, t₀, ht₀0, C⁻¹, fun s _ x hx => ?_⟩
    obtain ⟨h2, h3⟩ := hlow x hx
    rw [abs_of_nonneg (inv_nonneg.2 (add_nonneg (hρ0 _) (hρ0 _))), ← hinv x h2]
    exact inv_anti₀ h2 (h3.trans (le_add_of_nonneg_right (hρ0 _)))
  set A : ℝ → Config n → ℝ := e.turnDiff h fun _ x => ρ x ^ 2 with hA
  have sA : ∀ k, e.IsSymbol h ν 2 k A := fun k => (isSymbol_dist_sq (k := k + 1) hν L c).2
  have hAm : ∀ s, Measurable (A s) := fun s => (sA 0).1 s
  -- The difference quotients of both.
  have dσ : e.AgreeNear ν (fun s x => -1 * (A s x * (τ s x * (σ s x * e.turned h σ s x))))
      (e.turnDiff h σ) := by
    refine ⟨t₀ / 2, by positivity, fun s hs x hx => ?_⟩
    have h2 := hlow x (e.patch_mono (by positivity) (by linarith) hx)
    have h3 := hlow _ (e.turn_mem_patch h hν ht₀0 hx (by rw [abs_of_pos hs.1]; exact hs.2))
    have h4 : 0 < ρ x := h2.1.trans_le h2.2
    have h5 : 0 < ρ (e.turn h s x) := h3.1.trans_le h3.2
    simp only [hA, hτ, hσ, Division.turnDiff, Division.turned, smul_eq_mul]
    field_simp
    ring
  have dτ : e.AgreeNear ν (fun s x => -1 *
      ((A s x * τ s x + e.turned h (fun s x => A s x * τ s x) s x) * (τ s x * e.turned h τ s x)))
      (e.turnDiff h τ) := by
    refine ⟨t₀ / 4, by positivity, fun s hs x hx => ?_⟩
    have hs' : |s| ≤ t₀ / 2 / 2 := by
      rw [abs_of_pos hs.1]
      linarith [hs.2]
    have hx' : x ∈ e.patch ν (t₀ / 2 / 2) := by
      convert hx using 2
      ring
    have h2 := hlow x (e.patch_mono (by positivity) (by linarith) hx)
    have h6 := e.turn_mem_patch h hν (by positivity) hx' hs'
    have h3 := hlow _ (e.patch_mono (by positivity) (by linarith) h6)
    have h7 := hlow _ (e.turn_mem_patch h hν ht₀0 h6 (hs'.trans (by linarith)))
    have h4 : 0 < ρ x := h2.1.trans_le h2.2
    have h5 : 0 < ρ (e.turn h s x) := h3.1.trans_le h3.2
    have h8 : 0 < ρ (e.turn h s (e.turn h s x)) := h7.1.trans_le h7.2
    simp only [hA, hτ, Division.turnDiff, Division.turned, smul_eq_mul]
    field_simp
    ring
  have key : ∀ k, e.IsSymbol h ν (-1) k σ ∧ e.IsSymbol h ν (-1) k τ := by
    intro k
    induction k with
    | zero => exact ⟨bσ, bτ⟩
    | succ k ih =>
      obtain ⟨h2, h3⟩ := ih
      have h4 := ((sA k).mul hν h3)
      refine ⟨⟨bσ, ?_⟩, bτ, ?_⟩
      · have h5 := ((sA k).mul hν (h3.mul hν (h2.mul hν (h2.turned hν)))).const_mul hν (-1)
        rw [show (2 : ℝ) + (-1 + (-1 + -1)) = -1 by norm_num] at h5
        exact h5.congr hν dσ (measurable_turnDiff hσm)
      · have h5 := ((h4.add (h4.turned hν)).mul hν (h3.mul hν (h3.turned hν))).const_mul hν (-1)
        rw [show (2 : ℝ) + -1 + (-1 + -1) = -1 by norm_num] at h5
        exact h5.congr hν dτ (measurable_turnDiff hτm)
  exact (key k).1

end Division

end MolecularGround
