module

public import MolecularGround.Analysis.SoftNorm
public import MolecularGround.Analysis.WeightedInequality

/-!
# The Hessian of the smooth norm

`softQuad x v` is `softNorm x` times the second derivative of `softNorm` along `v`. It is
nonnegative (`softQuad_nonneg`), small along the gradient of `softNorm` (`softQuad_softUnit_le`),
and for a fixed vector `c` it is bounded below far away in directions that are not close to `±c`
(`exists_le_softQuad`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- `softNorm x` times the second derivative of `softNorm` along `v`. -/
def softQuad (x : Config n) (v : Fin n × Fin 3 → ℝ) : ℝ :=
  ∑ p, ∑ q, (softForm q p x - softUnit p x * softUnit q x) * (v p * v q)

/-- The component of `v` along the position of electron `j`. -/
def satDot (x : Config n) (v : Fin n × Fin 3 → ℝ) (j : Fin n) : ℝ := ∑ p, sat j p x * v p

lemma satDot_eq (x : Config n) (v : Fin n × Fin 3 → ℝ) (j : Fin n) :
    satDot x v j = ∑ a, sat j (j, a) x * v (j, a) := by
  rw [satDot, Fintype.sum_prod_type, Finset.sum_eq_single j ?_ (by simp)]
  intro i _ hi
  exact Finset.sum_eq_zero fun a _ => by simp [sat, coordAt, hi]

lemma satDot_sq_le (x : Config n) (v : Fin n × Fin 3 → ℝ) (j : Fin n) :
    satDot x v j ^ 2 ≤ ∑ a, v (j, a) ^ 2 := by
  rw [satDot_eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [sum_sat_sq]
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by linarith [sq_nonneg (powerAt j (-1 / 2) x)])

lemma sum_softForm (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    ∑ p, ∑ q, softForm q p x * (v p * v q) = ∑ j, ((1 - powerAt j (-1 / 2) x) *
      ∑ a, v (j, a) ^ 2 + powerAt j (-1 / 2) x * satDot x v j ^ 2) := by
  have h1 : ∀ q, ∑ p, softForm q p x * (v p * v q) = (1 - powerAt q.1 (-1 / 2) x) * v q ^ 2 +
      powerAt q.1 (-1 / 2) x * satDot x v q.1 * (sat q.1 q x * v q) := by
    intro q
    simp only [softForm, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single q (fun p _ hp => by simp [hp.symm]) (by simp),
        ite_eq_left rfl]
      ring
    · rw [satDot, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.sum_comm]
  simp only [h1, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum, ← satDot_eq]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma softNorm_mul_dot (x : Config n) (v : Fin n × Fin 3 → ℝ) : softNorm x *
    ∑ p, softUnit p x * v p = ∑ j, (powerAt j (1 / 2) x - 1) * satDot x v j := by
  simp only [satDot_eq, Finset.mul_sum, ← Fintype.sum_prod_type (f := fun p : Fin n × Fin 3 =>
    (powerAt p.1 (1 / 2) x - 1) * (sat p.1 p x * v p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [softUnit, sub_sat_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (softNorm_pos x).ne']
  ring

lemma dot_sq_le_sum_satDot (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    (∑ p, softUnit p x * v p) ^ 2 ≤ ∑ j, satDot x v j ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => powerAt j (1 / 2) x - 1)
    (satDot x v)
  rw [← softNorm_mul_dot, mul_pow] at h1
  have h2 : ∑ j, (powerAt j (1 / 2) x - 1) ^ 2 ≤ softNorm x ^ 2 := by
    rw [softNorm_sq]
    linarith
  have h3 : 0 ≤ ∑ j, satDot x v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_mul_le_mul_left (h1.trans (mul_le_mul_of_nonneg_right h2 h3))
    (pow_pos (softNorm_pos x) 2)

lemma dot_sq_le (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    (∑ p, softUnit p x * v p) ^ 2 ≤ ∑ p, v p ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sum_softUnit_sq_le x)

lemma softQuad_eq (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    softQuad x v = ∑ j, ((1 - powerAt j (-1 / 2) x) * ∑ a, v (j, a) ^ 2 +
      powerAt j (-1 / 2) x * satDot x v j ^ 2) - (∑ p, softUnit p x * v p) ^ 2 := by
  rw [← sum_softForm, pow_two, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma le_softQuad (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    ∑ j, (1 - powerAt j (-1 / 2) x) * ∑ a, v (j, a) ^ 2 - (∑ p, softUnit p x * v p) ^ 2 ≤
      softQuad x v := by
  rw [softQuad_eq]
  refine sub_le_sub_right (Finset.sum_le_sum fun j _ => ?_) _
  exact le_add_of_nonneg_right (mul_nonneg (inv_mem j x).1.le (sq_nonneg _))

/-- `softNorm` is convex. -/
lemma softQuad_nonneg (x : Config n) (v : Fin n × Fin 3 → ℝ) : 0 ≤ softQuad x v := by
  have h1 := dot_sq_le_sum_satDot x v
  have h2 : ∑ j, satDot x v j ^ 2 ≤ ∑ j, ((1 - powerAt j (-1 / 2) x) * ∑ a, v (j, a) ^ 2 +
      powerAt j (-1 / 2) x * satDot x v j ^ 2) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (satDot_sq_le x v j)
      (sub_nonneg.2 (inv_mem j x).2)
    linarith
  rw [softQuad_eq]
  linarith

/-- The second derivative along the gradient is small far away. -/
lemma softQuad_softUnit_le (x : Config n) :
    softNorm x ^ 2 * softQuad x (fun p => softUnit p x) ≤ 1 + (n : ℝ) := by
  set A := ∑ p, softUnit p x ^ 2 with hA
  have h1 : softQuad x (fun p => softUnit p x) ≤ A - A ^ 2 := by
    rw [softQuad_eq]
    have h2 : ∑ p, softUnit p x * softUnit p x = A :=
      Finset.sum_congr rfl fun p _ => (pow_two _).symm
    rw [h2]
    refine sub_le_sub_right ?_ _
    rw [hA, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (satDot_sq_le x (fun p => softUnit p x) j)
      (inv_mem j x).1.le
    linarith
  have h2 : A ≤ 1 := sum_softUnit_sq_le x
  have h3 : A - A ^ 2 ≤ 1 - A := by nlinarith [sq_nonneg (1 - A)]
  have h4 : ∑ j : Fin n, (1 - powerAt j (-1 / 2) x) ^ 2 ≤ (n : ℝ) := by
    calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          obtain ⟨h5, h6⟩ := inv_mem j x
          nlinarith
      _ = n := by simp
  calc _ ≤ softNorm x ^ 2 * (1 - A) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg _)
    _ = _ := sum_softUnit_sq x
    _ ≤ _ := by linarith

lemma le_softQuad_add (x : Config n) (c w : Fin n × Fin 3 → ℝ) :
    1 / 2 * softQuad x c - softQuad x w ≤ softQuad x fun p => c p + w p := by
  have h1 : (softQuad x fun p => c p + w p) - (1 / 2 * softQuad x c - softQuad x w) =
      1 / 2 * softQuad x fun p => c p + 2 * w p := by
    simp only [softQuad, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have h2 := softQuad_nonneg x fun p => c p + 2 * w p
  linarith

lemma softQuad_const_mul (x : Config n) (e : ℝ) (v : Fin n × Fin 3 → ℝ) :
    (softQuad x fun p => e * v p) = e ^ 2 * softQuad x v := by
  simp only [softQuad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-! ## Comparison with the length -/

lemma norm_pos_le_half (x : Config n) (j : Fin n) : ‖pos x j‖ ≤ powerAt j (1 / 2) x := by
  rw [powerAt, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma half_sub_one_le (x : Config n) (j : Fin n) :
    0 ≤ powerAt j (1 / 2) x - 1 ∧ powerAt j (1 / 2) x - 1 ≤ softNorm x := by
  have h1 : 1 ≤ powerAt j (1 / 2) x :=
    (powerAt_zero j x).symm.trans_le (powerAt_le j (by norm_num) x)
  refine ⟨by linarith, abs_le_of_sq_le_sq' ?_ (softNorm_pos x).le |>.2⟩
  rw [softNorm_sq]
  have := Finset.single_le_sum (f := fun j => (powerAt j (1 / 2) x - 1) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  linarith

lemma sum_norm_pos_sq (x : Config n) : ∑ j, ‖pos x j‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq x, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => EuclideanSpace.real_norm_sq_eq _

lemma norm_le_softNorm (x : Config n) : ‖x‖ ≤ softNorm x + n := by
  have hN := (softNorm_pos x).le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 : ∀ j, ‖pos x j‖ ^ 2 ≤ (powerAt j (1 / 2) x - 1) ^ 2 + 2 * softNorm x + 1 := by
    intro j
    obtain ⟨h2, h3⟩ := half_sub_one_le x j
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le_half x j) 2
    nlinarith
  have h2 : ‖x‖ ^ 2 ≤ ∑ j, ((powerAt j (1 / 2) x - 1) ^ 2 + 2 * softNorm x + 1) := by
    rw [← sum_norm_pos_sq]
    exact Finset.sum_le_sum fun j _ => h1 j
  have h3 : ∑ j, ((powerAt j (1 / 2) x - 1) ^ 2 + 2 * softNorm x + 1) =
      softNorm x ^ 2 - 1 + n * (2 * softNorm x + 1) := by
    simp only [add_assoc, Finset.sum_add_distrib, softNorm_sq]
    simp
    ring
  have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  nlinarith

lemma softNorm_le (x : Config n) : softNorm x ≤ ‖x‖ + 1 := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 : ∑ j, (powerAt j (1 / 2) x - 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sum_norm_pos_sq]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 : powerAt j (1 / 2) x ^ 2 = 1 + ‖pos x j‖ ^ 2 := by
      rw [pow_two, powerAt_mul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, powerAt_one]
    nlinarith [(half_sub_one_le x j).1]
  rw [softNorm_sq]
  nlinarith [norm_nonneg x]

lemma inv_mul_norm_le (x : Config n) (j : Fin n) : powerAt j (-1 / 2) x * ‖pos x j‖ ≤ 1 := by
  refine le_of_le_of_eq ?_ (powerAt_half_mul j x)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_pos_le_half x j) (inv_mem j x).1.le

/-- **Lower bound in directions away from `±c`.** -/
lemma exists_le_softQuad (c : Config n) {κ : ℝ} (hκ : 0 < κ) : ∃ Y, 0 < Y ∧ ∀ x : Config n,
    Y ≤ ‖x‖ → ⟪c, x⟫_ℝ ^ 2 ≤ (‖c‖ ^ 2 - κ) * ‖x‖ ^ 2 →
    (∀ j, pos c j ≠ 0 → κ * ‖x‖ ≤ ‖pos x j‖) → κ / 2 ≤ softQuad x fun p => c p := by
  set K := ∑ p, |c p| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set m := ‖c‖ ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg _
  refine ⟨1 + 4 / κ * (2 * K * ‖c‖ + K ^ 2 + 2 * n * m) + 4 * m / κ ^ 2, by positivity,
    fun x hx h1 h2 => ?_⟩
  set r := ‖x‖ with hr
  have hY1 : 0 ≤ 4 / κ * (2 * K * ‖c‖ + K ^ 2 + 2 * n * m) := by positivity
  have hY2 : 0 ≤ 4 * m / κ ^ 2 := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr2 : 2 * K * ‖c‖ + K ^ 2 + 2 * n * m ≤ κ / 4 * r := by
    have h3 : 4 / κ * (2 * K * ‖c‖ + K ^ 2 + 2 * n * m) ≤ r := by linarith
    calc _ = κ / 4 * (4 / κ * (2 * K * ‖c‖ + K ^ 2 + 2 * n * m)) := by field_simp
      _ ≤ _ := by gcongr
  have hr3 : m ≤ κ / 4 * (κ * r) := by
    have h3 : 4 * m / κ ^ 2 ≤ r := by linarith
    calc m = κ ^ 2 / 4 * (4 * m / κ ^ 2) := by field_simp
      _ ≤ κ ^ 2 / 4 * r := by gcongr
      _ = _ := by ring
  have hmκ : κ ≤ m := by nlinarith [sq_nonneg ⟪c, x⟫_ℝ, pow_pos (zero_lt_one.trans_le hr1) 2]
  -- The blocks.
  have h3 : ∑ j, (1 - powerAt j (-1 / 2) x) * ∑ a, c (j, a) ^ 2 ≥ m - κ / 4 := by
    have h4 : ∀ j, ∑ a, c (j, a) ^ 2 = ‖pos c j‖ ^ 2 := fun j =>
      (EuclideanSpace.real_norm_sq_eq (pos c j)).symm
    have h5 : ∑ j, powerAt j (-1 / 2) x * ‖pos c j‖ ^ 2 * (κ * r) ≤ m := by
      rw [hm, ← sum_norm_pos_sq]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : pos c j = 0
      · simp [hj]
      · have h6 := mul_le_mul_of_nonneg_left (h2 j hj) (inv_mem j x).1.le
        have h7 := h6.trans (inv_mul_norm_le x j)
        calc _ = powerAt j (-1 / 2) x * (κ * r) * ‖pos c j‖ ^ 2 := by ring
          _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) h7
    rw [← Finset.sum_mul] at h5
    have h6 : ∑ j, powerAt j (-1 / 2) x * ‖pos c j‖ ^ 2 ≤ κ / 4 :=
      le_of_mul_le_mul_right (h5.trans hr3) (by positivity)
    simp only [h4, sub_mul, one_mul, Finset.sum_sub_distrib, sum_norm_pos_sq]
    linarith
  -- The component along the gradient.
  have h4 : (∑ p, softUnit p x * c p) ^ 2 ≤ m - 3 * κ / 4 := by
    have h5 : softNorm x * ∑ p, softUnit p x * c p = ⟪c, x⟫_ℝ - ∑ p, sat p.1 p x * c p := by
      rw [PiLp.inner_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [softUnit, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (softNorm_pos x).ne']
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have h6 : |∑ p, sat p.1 p x * c p| ≤ K := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sat_le _ p x)
    have h7 : |⟪c, x⟫_ℝ| ≤ ‖c‖ * r := abs_real_inner_le_norm c x
    have h8 : softNorm x ^ 2 * (∑ p, softUnit p x * c p) ^ 2 ≤
        (m - κ) * r ^ 2 + 2 * K * (‖c‖ * r) + K ^ 2 := by
      rw [← mul_pow, h5]
      have h9 := abs_le.1 h6
      have h10 := abs_le.1 h7
      have h11 : (∑ p, sat p.1 p x * c p) ^ 2 ≤ K ^ 2 := sq_le_sq' h9.1 h9.2
      have h12 : -(⟪c, x⟫_ℝ * ∑ p, sat p.1 p x * c p) ≤ ‖c‖ * r * K := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul h7 h6 (abs_nonneg _) (by positivity)
      nlinarith
    have h9 : r ^ 2 - 2 * n * r ≤ softNorm x ^ 2 := by
      have h10 := norm_le_softNorm x
      have h11 := (softNorm_pos x).le
      by_cases h12 : (n : ℝ) ≤ r
      · have h13 : (r - n) ^ 2 ≤ softNorm x ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [sq_nonneg (n : ℝ)]
      · push Not at h12
        nlinarith [sq_nonneg (softNorm x)]
    have h10 : softNorm x ^ 2 * (∑ p, softUnit p x * c p) ^ 2 ≤
        softNorm x ^ 2 * (m - 3 * κ / 4) := by
      refine h8.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h9 (by linarith)))
      have h11 := mul_le_mul_of_nonneg_right hr2 (zero_le_one.trans hr1)
      have h12 : K ^ 2 ≤ K ^ 2 * r := le_mul_of_one_le_right (sq_nonneg _) hr1
      have h13 : 0 ≤ (n : ℝ) * r * κ := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h10 (pow_pos (softNorm_pos x) 2)
  have h5 := le_softQuad x fun p => c p
  linarith

end MolecularGround
