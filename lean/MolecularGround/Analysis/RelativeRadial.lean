module

public import MolecularGround.Analysis.Coulomb

/-!
# Functions of the length of a relative position

Let `y = ℓ x - c` be a relative position, such as the position of an electron relative to a nucleus
or to another electron. The coordinates move `y` with the total rate `s`: `ℓ ℓᵀ = s`
(`HasRate`), with `s = 1` for a nucleus and `s = 2` for two electrons.

* `softInv ℓ c ε = (|y|² + ε²)^(-1/2)` is a smooth version of `1/|y|`. Its Laplacian is
  `-3 s ε² softInv⁵`, which is at most `-(s/4) ε⁻³` for `|y| < ε`.
* `cusp κ ℓ c ε = 1 + κ (1 - exp(-√(|y|² + ε²)))` is smooth for `ε ≠ 0`. For `ε = 0` its Laplacian
  is `κ s e^{-|y|} (2/|y| - 1)`, so `Δ cusp - (2 κ s / |y|) cusp` is bounded.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {s : ℝ} {c : R3}

/-- The vector by which the coordinate `q` moves the relative position. -/
def moveBy (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (q : ι) : R3 := ℓ (EuclideanSpace.single q 1)

/-- `ℓ ℓᵀ = s`. -/
def HasRate (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (s : ℝ) : Prop :=
  ∀ y : R3, ∑ q, ⟪moveBy ℓ q, y⟫_ℝ ^ 2 = s * ‖y‖ ^ 2

lemma HasRate.sum_norm_sq (h : HasRate ℓ s) : ∑ q, ‖moveBy ℓ q‖ ^ 2 = 3 * s := by
  have h1 : ∀ q, ‖moveBy ℓ q‖ ^ 2 = ∑ a, ⟪moveBy ℓ q, EuclideanSpace.single a (1 : ℝ)⟫_ℝ ^ 2 :=
    fun q => by simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_right]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h _]
  simp

lemma HasRate.norm_moveBy_sq_le (h : HasRate ℓ s) (q : ι) : ‖moveBy ℓ q‖ ^ 2 ≤ 3 * s :=
  h.sum_norm_sq ▸ Finset.single_le_sum (f := fun q => ‖moveBy ℓ q‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ q)

lemma HasRate.nonneg (h : HasRate ℓ s) : 0 ≤ s := by
  have h1 := h.sum_norm_sq
  have h2 : 0 ≤ ∑ q, ‖moveBy ℓ q‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

section Electrons

variable {n : ℕ}

lemma moveBy_posL (j : Fin n) (q : Fin n × Fin 3) :
    moveBy (posL j) q = if q.1 = j then EuclideanSpace.single q.2 1 else 0 := by
  obtain ⟨k, a⟩ := q
  ext b
  by_cases hk : k = j
  · subst hk
    simp [moveBy, pos]
  · simp [moveBy, pos, hk]

/-- The derivatives of a function of the position of one electron. -/
lemma partialDeriv_comp_pos {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (j : Fin n) (q : Fin n × Fin 3) :
    (partialDeriv q fun x : Config n => η (pos x j)) =
      fun x => if q.1 = j then partialDeriv q.2 η (pos x j) else 0 := by
  funext x
  have h1 := ((hη.differentiable (by simp)) (pos x j)).hasFDerivAt.comp x (posL j).hasFDerivAt
  refine (congrArg (· (EuclideanSpace.single q 1)) h1.fderiv).trans ?_
  change fderiv ℝ η (pos x j) (moveBy (posL j) q) = _
  rw [moveBy_posL]
  split_ifs
  · rfl
  · exact map_zero _

lemma hasRate_posL (j : Fin n) : HasRate (posL j) 1 := by
  intro y
  simp only [moveBy_posL, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.norm_sq_eq]

lemma hasRate_sub {j k : Fin n} (h : j ≠ k) : HasRate (posL j - posL k) 2 := by
  intro y
  have h1 : ∀ q, ⟪moveBy (posL j - posL k) q, y⟫_ℝ ^ 2 =
      ⟪moveBy (posL j) q, y⟫_ℝ ^ 2 + ⟪moveBy (posL k) q, y⟫_ℝ ^ 2 := by
    intro q
    have h2 : moveBy (posL j - posL k) q = moveBy (posL j) q - moveBy (posL k) q := rfl
    have h3 : ⟪moveBy (posL j) q, y⟫_ℝ * ⟪moveBy (posL k) q, y⟫_ℝ = 0 := by
      rw [moveBy_posL, moveBy_posL]
      by_cases hq : q.1 = j
      · simp [show q.1 ≠ k from hq ▸ h]
      · simp [hq]
    rw [h2, inner_sub_left]
    linear_combination -2 * h3
  simp only [h1, Finset.sum_add_distrib, hasRate_posL _ y]
  ring

end Electrons

/-! ## Derivatives of functions of `|y|²` -/

/-- The gradient of a function of `|y|²`. -/
lemma partialDeriv_radial {ψ : ℝ → ℝ} {ψ' : ℝ} {x : EuclideanSpace ℝ ι}
    (h : HasDerivAt ψ ψ' (‖ℓ x - c‖ ^ 2)) (q : ι) :
    partialDeriv q (fun x => ψ (‖ℓ x - c‖ ^ 2)) x = 2 * ψ' * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ := by
  rw [partialDeriv, (hasFDerivAt_normSq_comp h).fderiv, real_inner_comm]
  rfl

/-- The second derivatives of a function of `|y|²`. -/
lemma partialDeriv_partialDeriv_radial {ψ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : ∀ x : EuclideanSpace ℝ ι, HasDerivAt ψ (ψ₁ (‖ℓ x - c‖ ^ 2)) (‖ℓ x - c‖ ^ 2))
    (h2 : ∀ x : EuclideanSpace ℝ ι, HasDerivAt ψ₁ (ψ₂ (‖ℓ x - c‖ ^ 2)) (‖ℓ x - c‖ ^ 2))
    (q : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv q (partialDeriv q fun x => ψ (‖ℓ x - c‖ ^ 2)) x =
      4 * ψ₂ (‖ℓ x - c‖ ^ 2) * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ ^ 2 +
        2 * ψ₁ (‖ℓ x - c‖ ^ 2) * ‖moveBy ℓ q‖ ^ 2 := by
  have e1 : (partialDeriv q fun x : EuclideanSpace ℝ ι => ψ (‖ℓ x - c‖ ^ 2)) = fun x =>
      2 * ψ₁ (‖ℓ x - c‖ ^ 2) * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ :=
    funext fun x => partialDeriv_radial (h1 x) q
  have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => ⟪moveBy ℓ q, ℓ x - c⟫_ℝ)
      ((innerSL ℝ (moveBy ℓ q)).comp ℓ) x :=
    (innerSL ℝ (moveBy ℓ q)).hasFDerivAt.comp x (ℓ.hasFDerivAt.sub_const c)
  have h4 : partialDeriv q (fun x : EuclideanSpace ℝ ι => ⟪moveBy ℓ q, ℓ x - c⟫_ℝ) x =
      ‖moveBy ℓ q‖ ^ 2 := by
    rw [partialDeriv, h3.fderiv, ← real_inner_self_eq_norm_sq]
    rfl
  have h5 := partialDeriv_radial (ψ := fun t => 2 * ψ₁ t) ((h2 x).const_mul 2) q
  have h6 := (hasFDerivAt_normSq_comp (ℓ := ℓ) (c := c) ((h2 x).const_mul 2)).differentiableAt
  rw [e1, partialDeriv_mul h6 h3.differentiableAt, h4, h5]
  ring

/-- The Laplacian of a function of `|y|²`. -/
lemma sum_partialDeriv_radial (hs : HasRate ℓ s) {ψ ψ₁ ψ₂ : ℝ → ℝ}
    (h1 : ∀ x : EuclideanSpace ℝ ι, HasDerivAt ψ (ψ₁ (‖ℓ x - c‖ ^ 2)) (‖ℓ x - c‖ ^ 2))
    (h2 : ∀ x : EuclideanSpace ℝ ι, HasDerivAt ψ₁ (ψ₂ (‖ℓ x - c‖ ^ 2)) (‖ℓ x - c‖ ^ 2))
    (x : EuclideanSpace ℝ ι) :
    ∑ q, partialDeriv q (partialDeriv q fun x => ψ (‖ℓ x - c‖ ^ 2)) x =
      s * (4 * ‖ℓ x - c‖ ^ 2 * ψ₂ (‖ℓ x - c‖ ^ 2) + 6 * ψ₁ (‖ℓ x - c‖ ^ 2)) := by
  simp only [partialDeriv_partialDeriv_radial h1 h2, Finset.sum_add_distrib, ← Finset.mul_sum,
    hs _, hs.sum_norm_sq]
  ring

/-! ## The regular length `√(|y|² + ε²)` -/

/-- `√(|y|² + ε²)`. -/
def softLen {ι : Type*} (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (c : R3) (ε : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  √(‖ℓ x - c‖ ^ 2 + ε ^ 2)

section Soft

variable {ι : Type*} {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {c : R3} {ε : ℝ}

lemma softLen_sq (x : EuclideanSpace ℝ ι) : softLen ℓ c ε x ^ 2 = ‖ℓ x - c‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma softLen_zero (x : EuclideanSpace ℝ ι) : softLen ℓ c 0 x = ‖ℓ x - c‖ := by
  simp [softLen]

lemma softLen_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ softLen ℓ c ε x := Real.sqrt_nonneg _

lemma norm_le_softLen (x : EuclideanSpace ℝ ι) : ‖ℓ x - c‖ ≤ softLen ℓ c ε x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma softLen_pos (hε : 0 < ε) (x : EuclideanSpace ℝ ι) : 0 < softLen ℓ c ε x :=
  Real.sqrt_pos.2 (by positivity)

lemma softLen_inv_le (hε : 0 < ε) (x : EuclideanSpace ℝ ι) : (softLen ℓ c ε x)⁻¹ ≤ ε⁻¹ :=
  inv_anti₀ hε (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

lemma softLen_inv_le_inv {x : EuclideanSpace ℝ ι} (hx : ℓ x - c ≠ 0) :
    (softLen ℓ c ε x)⁻¹ ≤ ‖ℓ x - c‖⁻¹ :=
  inv_anti₀ (norm_pos_iff.2 hx) (norm_le_softLen x)

lemma softLen_inv_mul_le (x : EuclideanSpace ℝ ι) : (softLen ℓ c ε x)⁻¹ * ‖ℓ x - c‖ ≤ 1 := by
  rw [mul_comm]
  exact mul_inv_le_one_of_le₀ (norm_le_softLen x) (softLen_nonneg x)

lemma contDiff_softLen [Fintype ι] (hε : 0 < ε) : ContDiff ℝ ∞ (softLen ℓ c ε) :=
  (contDiff_normSq_sub.add contDiff_const).sqrt fun x => by positivity

lemma hasDerivAt_softLen (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => √(t + ε ^ 2)) (1 / 2 * (softLen ℓ c ε x)⁻¹) (‖ℓ x - c‖ ^ 2) := by
  have h1 := ((hasDerivAt_id (‖ℓ x - c‖ ^ 2)).add_const (ε ^ 2)).sqrt
    (by simp only [id]; positivity)
  refine h1.congr_deriv ?_
  simp only [id, softLen]
  field_simp

lemma hasDerivAt_softLen_inv (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => (√(t + ε ^ 2))⁻¹) (-(1 / 2) * (softLen ℓ c ε x)⁻¹ ^ 3)
      (‖ℓ x - c‖ ^ 2) := by
  refine ((hasDerivAt_softLen hε x).fun_inv (softLen_pos (ℓ := ℓ) hε x).ne').congr_deriv ?_
  change _ / softLen ℓ c ε x ^ 2 = _
  have h1 := (softLen_pos (ℓ := ℓ) (c := c) hε x).ne'
  field_simp

end Soft

lemma abs_inner_moveBy_le (hs : HasRate ℓ s) (q : ι) (y : R3) :
    |⟪moveBy ℓ q, y⟫_ℝ| ≤ √s * ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul hs.nonneg]
  refine Real.abs_le_sqrt ?_
  rw [← hs y]
  exact Finset.single_le_sum (f := fun q => ⟪moveBy ℓ q, y⟫_ℝ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ q)

/-! ## The regular version of `1/|y|` -/

/-- `(|y|² + ε²)^(-1/2)`. -/
def softInv (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (c : R3) (ε : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (softLen ℓ c ε x)⁻¹

section SoftInv

variable {ε : ℝ}

omit [DecidableEq ι] [Fintype ι] in
lemma softInv_pos (hε : 0 < ε) (x : EuclideanSpace ℝ ι) : 0 < softInv ℓ c ε x :=
  inv_pos.2 (softLen_pos hε x)

omit [DecidableEq ι] in
lemma contDiff_softInv (hε : 0 < ε) : ContDiff ℝ ∞ (softInv ℓ c ε) :=
  (contDiff_softLen hε).inv fun x => (softLen_pos hε x).ne'

omit [DecidableEq ι] [Fintype ι] in
private lemma hasDerivAt_softInv₁ (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => -(1 / 2) * (√(t + ε ^ 2))⁻¹ ^ 3)
      (3 / 4 * (softLen ℓ c ε x)⁻¹ ^ 5) (‖ℓ x - c‖ ^ 2) := by
  refine (((hasDerivAt_softLen_inv hε x).fun_pow 3).const_mul _).congr_deriv ?_
  change -(1 / 2) * (_ * (softLen ℓ c ε x)⁻¹ ^ (3 - 1) * _) = _
  push_cast
  ring

lemma partialDeriv_softInv (hε : 0 < ε) (q : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv q (softInv ℓ c ε) x = -(softInv ℓ c ε x ^ 3 * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ) := by
  refine (partialDeriv_radial (hasDerivAt_softLen_inv hε x) q).trans ?_
  rw [softInv]
  ring

lemma partialDeriv_partialDeriv_softInv (hε : 0 < ε) (q : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv q (partialDeriv q (softInv ℓ c ε)) x =
      3 * softInv ℓ c ε x ^ 5 * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ ^ 2 -
        softInv ℓ c ε x ^ 3 * ‖moveBy ℓ q‖ ^ 2 := by
  refine (partialDeriv_partialDeriv_radial (ψ₁ := fun t => -(1 / 2) * (√(t + ε ^ 2))⁻¹ ^ 3)
    (ψ₂ := fun t => 3 / 4 * (√(t + ε ^ 2))⁻¹ ^ 5) (hasDerivAt_softLen_inv hε)
    (hasDerivAt_softInv₁ hε) q x).trans ?_
  rw [softInv, softLen]
  ring

lemma sum_partialDeriv_softInv (hs : HasRate ℓ s) (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    ∑ q, partialDeriv q (partialDeriv q (softInv ℓ c ε)) x =
      -(3 * s * ε ^ 2 * softInv ℓ c ε x ^ 5) := by
  refine (sum_partialDeriv_radial hs (ψ₁ := fun t => -(1 / 2) * (√(t + ε ^ 2))⁻¹ ^ 3)
    (ψ₂ := fun t => 3 / 4 * (√(t + ε ^ 2))⁻¹ ^ 5) (hasDerivAt_softLen_inv hε)
    (hasDerivAt_softInv₁ hε) x).trans ?_
  have h1 : softInv ℓ c ε x ^ 2 * (‖ℓ x - c‖ ^ 2 + ε ^ 2) = 1 := by
    rw [← softLen_sq, softInv, ← mul_pow, inv_mul_cancel₀ (softLen_pos hε x).ne', one_pow]
  change s * (4 * ‖ℓ x - c‖ ^ 2 * (3 / 4 * softInv ℓ c ε x ^ 5) +
    6 * (-(1 / 2) * softInv ℓ c ε x ^ 3)) = _
  linear_combination 3 * s * softInv ℓ c ε x ^ 3 * h1

lemma abs_partialDeriv_softInv_le (hs : HasRate ℓ s) (hε : 0 < ε) (q : ι)
    (x : EuclideanSpace ℝ ι) : |partialDeriv q (softInv ℓ c ε) x| ≤ √s * softInv ℓ c ε x ^ 2 := by
  have h0 := softInv_pos (ℓ := ℓ) (c := c) hε x
  rw [partialDeriv_softInv hε, abs_neg, abs_mul, abs_of_pos (pow_pos h0 3)]
  calc _ ≤ softInv ℓ c ε x ^ 3 * (√s * ‖ℓ x - c‖) :=
        mul_le_mul_of_nonneg_left (abs_inner_moveBy_le hs q _) (by positivity)
    _ = √s * softInv ℓ c ε x ^ 2 * (softInv ℓ c ε x * ‖ℓ x - c‖) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (softLen_inv_mul_le x)

lemma abs_partialDeriv_partialDeriv_softInv_le (hs : HasRate ℓ s) (hε : 0 < ε) (q : ι)
    (x : EuclideanSpace ℝ ι) :
    |partialDeriv q (partialDeriv q (softInv ℓ c ε)) x| ≤ 3 * s * softInv ℓ c ε x ^ 3 := by
  have h0 := softInv_pos (ℓ := ℓ) (c := c) hε x
  have h3 : 0 < softInv ℓ c ε x ^ 3 := by positivity
  have h1 : (softInv ℓ c ε x * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ) ^ 2 ≤ s := by
    rw [← sq_abs, abs_mul, abs_of_pos h0, ← Real.sq_sqrt hs.nonneg]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ softInv ℓ c ε x * (√s * ‖ℓ x - c‖) :=
          mul_le_mul_of_nonneg_left (abs_inner_moveBy_le hs q _) h0.le
      _ = √s * (softInv ℓ c ε x * ‖ℓ x - c‖) := by ring
      _ ≤ √s := mul_le_of_le_one_right (by positivity) (softLen_inv_mul_le x)
  have h2 : 3 * softInv ℓ c ε x ^ 5 * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ ^ 2 =
      3 * softInv ℓ c ε x ^ 3 * (softInv ℓ c ε x * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ) ^ 2 := by ring
  rw [partialDeriv_partialDeriv_softInv hε, h2, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_nonneg h3.le (sq_nonneg
    (softInv ℓ c ε x * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ)), mul_nonneg h3.le (sq_nonneg ‖moveBy ℓ q‖),
    mul_le_mul_of_nonneg_left (hs.norm_moveBy_sq_le q) h3.le]

omit [DecidableEq ι] [Fintype ι] in
/-- In the ball of radius `ε` the Laplacian is large. -/
lemma le_softInv_of_lt (hε : 0 < ε) {x : EuclideanSpace ℝ ι} (hx : ‖ℓ x - c‖ < ε) :
    1 / 4 * (ε ^ 3)⁻¹ ≤ 3 * ε ^ 2 * softInv ℓ c ε x ^ 5 := by
  have h0 := softInv_pos (ℓ := ℓ) (c := c) hε x
  have h1 : softInv ℓ c ε x ^ 2 * (‖ℓ x - c‖ ^ 2 + ε ^ 2) = 1 := by
    rw [← softLen_sq, softInv, ← mul_pow, inv_mul_cancel₀ (softLen_pos hε x).ne', one_pow]
  have h2 : ‖ℓ x - c‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
  have h3 : 2⁻¹ ≤ (softInv ℓ c ε x * ε) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (softInv ℓ c ε x))]
  set t := softInv ℓ c ε x * ε with ht
  have t0 : 0 < t := mul_pos h0 hε
  have h4 : 2⁻¹ ≤ t := by nlinarith
  have h5 : 1 / 12 ≤ t ^ 5 := by
    have h6 : (2⁻¹ : ℝ) ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
    nlinarith [mul_le_mul h6 h4 (by norm_num) (by positivity)]
  have h6 : 3 * ε ^ 2 * softInv ℓ c ε x ^ 5 = 3 * t ^ 5 * (ε ^ 3)⁻¹ := by
    rw [ht]
    field_simp
  rw [h6]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SoftInv

/-! ## The factor that removes a pole -/

/-- `1 + κ (1 - exp(-√(|y|² + ε²)))`. -/
def cusp (κ : ℝ) (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (c : R3) (ε : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  1 + κ * (1 - Real.exp (-softLen ℓ c ε x))

/-- The gradient of `cusp`. -/
def cuspGrad (κ : ℝ) (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (c : R3) (ε : ℝ) (q : ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  κ * Real.exp (-softLen ℓ c ε x) * (softLen ℓ c ε x)⁻¹ * ⟪moveBy ℓ q, ℓ x - c⟫_ℝ

/-- The Laplacian of `cusp`. -/
def cuspLaplacian (κ s : ℝ) (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (c : R3) (ε : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  κ * s * Real.exp (-softLen ℓ c ε x) * (3 * (softLen ℓ c ε x)⁻¹ -
    ‖ℓ x - c‖ ^ 2 * ((softLen ℓ c ε x)⁻¹ ^ 2 + (softLen ℓ c ε x)⁻¹ ^ 3))

section Cusp

variable {κ ε : ℝ}

omit [DecidableEq ι] in
lemma contDiff_cusp (hε : 0 < ε) : ContDiff ℝ ∞ (cusp κ ℓ c ε) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    (Real.contDiff_exp.comp (contDiff_softLen hε).neg)))

omit [DecidableEq ι] [Fintype ι] in
private lemma hasDerivAt_cusp (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => 1 + κ * (1 - Real.exp (-√(t + ε ^ 2))))
      (κ / 2 * Real.exp (-softLen ℓ c ε x) * (softLen ℓ c ε x)⁻¹) (‖ℓ x - c‖ ^ 2) := by
  refine (((((hasDerivAt_softLen hε x).fun_neg.exp).const_sub 1).const_mul κ).const_add
    1).congr_deriv ?_
  change κ * -(Real.exp (-softLen ℓ c ε x) * _) = _
  ring

omit [DecidableEq ι] [Fintype ι] in
private lemma hasDerivAt_cusp₁ (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => κ / 2 * Real.exp (-√(t + ε ^ 2)) * (√(t + ε ^ 2))⁻¹)
      (-(κ / 4) * Real.exp (-softLen ℓ c ε x) * ((softLen ℓ c ε x)⁻¹ ^ 2 +
        (softLen ℓ c ε x)⁻¹ ^ 3)) (‖ℓ x - c‖ ^ 2) := by
  refine ((((hasDerivAt_softLen hε x).fun_neg.exp).const_mul (κ / 2)).mul
    (hasDerivAt_softLen_inv hε x)).congr_deriv ?_
  change κ / 2 * (Real.exp (-softLen ℓ c ε x) * _) * (softLen ℓ c ε x)⁻¹ +
    κ / 2 * Real.exp (-softLen ℓ c ε x) * _ = _
  ring

lemma partialDeriv_cusp (hε : 0 < ε) (q : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv q (cusp κ ℓ c ε) x = cuspGrad κ ℓ c ε q x := by
  refine (partialDeriv_radial (hasDerivAt_cusp hε x) q).trans ?_
  rw [cuspGrad]
  ring

lemma laplacian_cusp (hs : HasRate ℓ s) (hε : 0 < ε) (x : EuclideanSpace ℝ ι) :
    Δ (cusp κ ℓ c ε) x = cuspLaplacian κ s ℓ c ε x := by
  rw [laplacian_eq_sum_partialDeriv (contDiff_cusp hε)]
  refine (sum_partialDeriv_radial hs
    (ψ₁ := fun t => κ / 2 * Real.exp (-√(t + ε ^ 2)) * (√(t + ε ^ 2))⁻¹)
    (ψ₂ := fun t => -(κ / 4) * Real.exp (-√(t + ε ^ 2)) * ((√(t + ε ^ 2))⁻¹ ^ 2 +
      (√(t + ε ^ 2))⁻¹ ^ 3)) (hasDerivAt_cusp hε) (hasDerivAt_cusp₁ hε) x).trans ?_
  rw [cuspLaplacian, softLen]
  ring

omit [DecidableEq ι] [Fintype ι] in
private lemma exp_neg_softLen (x : EuclideanSpace ℝ ι) :
    0 < Real.exp (-softLen ℓ c ε x) ∧ Real.exp (-softLen ℓ c ε x) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (softLen_nonneg x))⟩

omit [DecidableEq ι] [Fintype ι] in
lemma abs_cusp_le (x : EuclideanSpace ℝ ι) : |cusp κ ℓ c ε x| ≤ 1 + |κ| := by
  obtain ⟨h1, h2⟩ := exp_neg_softLen (ℓ := ℓ) (c := c) (ε := ε) x
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
  have h3 : 1 - Real.exp (-softLen ℓ c ε x) ≤ 1 := by linarith
  linarith [mul_le_of_le_one_right (abs_nonneg κ) h3]

omit [DecidableEq ι] [Fintype ι] in
lemma min_le_cusp (x : EuclideanSpace ℝ ι) : min 1 (1 + κ) ≤ cusp κ ℓ c ε x := by
  obtain ⟨h1, h2⟩ := exp_neg_softLen (ℓ := ℓ) (c := c) (ε := ε) x
  rw [cusp]
  rcases le_total 0 κ with h | h
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.2 h2)))
  · refine (min_le_right _ _).trans ?_
    nlinarith

lemma abs_cuspGrad_le (hs : HasRate ℓ s) (q : ι) (x : EuclideanSpace ℝ ι) :
    |cuspGrad κ ℓ c ε q x| ≤ |κ| * √s := by
  obtain ⟨h1, h2⟩ := exp_neg_softLen (ℓ := ℓ) (c := c) (ε := ε) x
  have h3 : 0 ≤ (softLen ℓ c ε x)⁻¹ := inv_nonneg.2 (softLen_nonneg x)
  rw [cuspGrad, abs_mul, abs_mul, abs_mul, abs_of_pos h1, abs_of_nonneg h3]
  calc _ ≤ |κ| * 1 * (softLen ℓ c ε x)⁻¹ * (√s * ‖ℓ x - c‖) := by
        gcongr
        exact abs_inner_moveBy_le hs q _
    _ = |κ| * √s * ((softLen ℓ c ε x)⁻¹ * ‖ℓ x - c‖) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (softLen_inv_mul_le x)

omit [DecidableEq ι] [Fintype ι] in
lemma abs_cuspLaplacian_le (hs : 0 ≤ s) (x : EuclideanSpace ℝ ι) :
    |cuspLaplacian κ s ℓ c ε x| ≤ |κ| * s * (1 + 3 * (softLen ℓ c ε x)⁻¹) := by
  obtain ⟨h1, h2⟩ := exp_neg_softLen (ℓ := ℓ) (c := c) (ε := ε) x
  have h3 : 0 ≤ (softLen ℓ c ε x)⁻¹ := inv_nonneg.2 (softLen_nonneg x)
  set L := (softLen ℓ c ε x)⁻¹
  have h4 : (L * ‖ℓ x - c‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (softLen_inv_mul_le x)
  have h5 := mul_le_mul_of_nonneg_left h4 h3
  rw [cuspLaplacian, abs_mul, abs_mul, abs_mul, abs_of_pos h1, abs_of_nonneg hs]
  have h6 : |3 * L - ‖ℓ x - c‖ ^ 2 * (L ^ 2 + L ^ 3)| ≤ 1 + 3 * L := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h3 (sq_nonneg (L * ‖ℓ x - c‖)),
      sq_nonneg (L * ‖ℓ x - c‖)]
  calc _ ≤ |κ| * s * 1 * (1 + 3 * L) := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] [Fintype ι] in
/-- The factor removes the pole. -/
lemma abs_cuspLaplacian_sub_le (hs : 0 ≤ s) {x : EuclideanSpace ℝ ι} (hx : ℓ x - c ≠ 0) :
    |cuspLaplacian κ s ℓ c 0 x - 2 * κ * s * ‖ℓ x - c‖⁻¹ * cusp κ ℓ c 0 x| ≤
      |κ| * s * (3 + 2 * |κ|) := by
  rw [cuspLaplacian, cusp, softLen_zero]
  set r := ‖ℓ x - c‖
  have hr : 0 < r := norm_pos_iff.2 hx
  set e := Real.exp (-r)
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e2 : 1 - e ≤ r := by linarith [Real.add_one_le_exp (-r)]
  set t := (1 - e) * r⁻¹
  have t0 : 0 ≤ t := mul_nonneg (by linarith) (by positivity)
  have t1 : t ≤ 1 := mul_inv_le_one_of_le₀ e2 hr.le
  have h1 : κ * s * e * (3 * r⁻¹ - r ^ 2 * (r⁻¹ ^ 2 + r⁻¹ ^ 3)) -
      2 * κ * s * r⁻¹ * (1 + κ * (1 - e)) = κ * s * -(2 * t + e + 2 * κ * t) := by
    simp only [t]
    field_simp
    ring
  rw [h1, abs_mul, abs_mul, abs_neg, abs_of_nonneg hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg t0, abs_two]
  nlinarith [mul_le_of_le_one_right (abs_nonneg κ) t1]

end Cusp

end MolecularGround
