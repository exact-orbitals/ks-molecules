module

public import MolecularGround.Analysis.Exchange
public import MolecularGround.Analysis.PowerWeight

/-!
# A convex weight for one electron

The weight `λ f` with `f = q^(1/2) - q^(1/4)`, `q = 1 + |xⱼ|²`, is convex and has a bounded
gradient. For large `λ` and `|xⱼ|` its own term `F''[∇F, ∇F]` in the weighted inequality is larger
than its bilaplacian and the force of the nuclei (`exists_oneWeight_bound`). In the proofs
`s = q^(-1/4)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} (j : Fin n)

/-- The weight `λ (q^(1/2) - q^(1/4))` with `q = 1 + |xⱼ|²`. -/
def oneWeight (lam : ℝ) (x : Config n) : ℝ :=
  lam * (powerAt j (1 / 2) x + -1 * powerAt j (1 / 4) x)

/-- The radial slope of `oneWeight`, divided by the radius. -/
def oneSlope (x : Config n) : ℝ := powerAt j (-1 / 2) x - 1 / 2 * powerAt j (-3 / 4) x

/-- The second coefficient of the Hessian of `oneWeight`. -/
def oneCurvature (x : Config n) : ℝ := -powerAt j (-3 / 2) x + 3 / 4 * powerAt j (-7 / 4) x

lemma exists_isTameWeight_oneWeight (lam : ℝ) :
    ∃ M, IsTameWeight (oneWeight j lam : Config n → ℝ) M := by
  obtain ⟨M, h1⟩ := exists_isTameWeight_powerAt (n := n) j (p := 1 / 2) le_rfl
  obtain ⟨M', h2⟩ := exists_isTameWeight_powerAt (n := n) j (p := 1 / 4) (by norm_num)
  exact ⟨_, (h1.add (h2.const_mul (-1))).const_mul lam⟩

variable {j}

lemma smooth_aux :
    ContDiff ℝ ∞ fun x : Config n => powerAt j (1 / 2) x + -1 * powerAt j (1 / 4) x :=
  (contDiff_powerAt j _).add (contDiff_const.mul (contDiff_powerAt j _))

lemma partialDeriv_oneWeight (lam : ℝ) (i : Fin n × Fin 3) (x : Config n) :
    partialDeriv i (oneWeight j lam) x = lam * oneSlope j x * coordAt j i x := by
  have h1 := contDiff_powerAt (n := n) j (1 / 2)
  have h2 := contDiff_powerAt (n := n) j (1 / 4)
  unfold oneWeight
  rw [partialDeriv_const_mul smooth_aux, partialDeriv_add (h1.differentiable (by simp) x)
    ((contDiff_const.mul h2).differentiable (by simp) x), partialDeriv_const_mul h2,
    partialDeriv_powerAt, partialDeriv_powerAt, oneSlope,
    show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num, show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num]
  ring

lemma hessian_oneWeight (lam : ℝ) (i k : Fin n × Fin 3) (x : Config n) :
    hessian (oneWeight j lam) i k x = lam * (oneSlope j x * (if k = i ∧ k.1 = j then 1 else 0) +
      oneCurvature j x * (coordAt j i x * coordAt j k x)) := by
  have h1 := contDiff_powerAt (n := n) j (1 / 2)
  have h2 := contDiff_powerAt (n := n) j (1 / 4)
  unfold oneWeight
  rw [hessian_const_mul smooth_aux, hessian_add h1 (contDiff_const.mul h2), hessian_const_mul h2,
    hessian_powerAt, hessian_powerAt, oneSlope, oneCurvature,
    show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num, show (1 / 4 - 1 : ℝ) = -3 / 4 by norm_num,
    show (1 / 2 - 2 : ℝ) = -3 / 2 by norm_num, show (1 / 4 - 2 : ℝ) = -7 / 4 by norm_num]
  ring

/-- The numbers in the two coefficients, with `s = q^(-1/4)`. -/
lemma oneWeight_coefficients (x : Config n) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    oneSlope j x = s ^ 2 - 1 / 2 * s ^ 3 ∧ oneCurvature j x = -s ^ 6 + 3 / 4 * s ^ 7 ∧
    ‖pos x j‖ ^ 2 * s ^ 4 = 1 - s ^ 4 ∧ powerAt j (-3 / 4) x = s ^ 3 := by
  have h1 : ∀ k : ℕ, powerAt j (-1 / 4) x ^ k = powerAt j (-(k : ℝ) / 4) x := by
    intro k
    rw [powerAt, ← Real.rpow_mul_natCast (by linarith [one_le_base j x])]
    congr 1
    ring
  have h4 := powerAt_mul j 1 (-1) x
  rw [powerAt_one, show (1 + -1 : ℝ) = 0 by norm_num, powerAt_zero] at h4
  refine ⟨powerAt j (-1 / 4) x, powerAt_pos j _ x, (powerAt_le j (by norm_num) x).trans_eq
    (powerAt_zero j x), ?_, ?_, ?_, ?_⟩
  · rw [h1, h1, oneSlope]
    norm_num
  · rw [h1, h1, oneCurvature]
    norm_num
  · rw [h1]
    norm_num
    linarith
  · rw [h1]
    norm_num

lemma oneSlope_pos (x : Config n) : 0 < oneSlope j x := by
  obtain ⟨s, h0, h1, h2, -⟩ := oneWeight_coefficients (j := j) x
  rw [h2]
  nlinarith [pow_pos h0 2]

/-- `|xⱼ|` times the slope is at most `1`. -/
lemma norm_mul_oneSlope_le (x : Config n) : ‖pos x j‖ * oneSlope j x ≤ 1 := by
  obtain ⟨s, h0, h1, h2, -, h3, -⟩ := oneWeight_coefficients (j := j) x
  have h4 : ‖pos x j‖ * s ^ 2 ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    nlinarith [pow_pos h0 4]
  rw [h2]
  nlinarith [mul_nonneg (norm_nonneg (pos x j)) (pow_pos h0 3).le]

/-- The weight is convex. -/
lemma hessianForm_oneWeight_nonneg {lam : ℝ} (hl : 0 ≤ lam) (x : Config n)
    (v : Fin n × Fin 3 → ℂ) : 0 ≤ hessianForm (oneWeight j lam) x v := by
  obtain ⟨s, h0, h1, h2, h3, h4, -⟩ := oneWeight_coefficients (j := j) x
  set V : ℝ := ∑ i : Fin n × Fin 3, (if i.1 = j then ‖v i‖ else 0) ^ 2 with hV
  have e1 : hessianForm (oneWeight j lam) x v = lam * (oneSlope j x * V +
      oneCurvature j x * ‖∑ i, coordAt j i x • v i‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hessianForm,
      hessian_oneWeight, hV, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e2 : lam * (oneSlope j x * (if i.1 = j then ‖v i‖ else 0) ^ 2) =
        ∑ k, lam * (oneSlope j x * ((if k = i ∧ k.1 = j then 1 else 0) * ⟪v i, v k⟫_ℝ)) := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      by_cases h : i.1 = j <;> simp [h]
    rw [mul_add, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e3 : ‖∑ i, coordAt j i x • v i‖ ^ 2 ≤ ‖pos x j‖ ^ 2 * V := by
    have e4 : ‖∑ i, coordAt j i x • v i‖ ≤
        ∑ i, |coordAt j i x| * (if i.1 = j then ‖v i‖ else 0) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      by_cases h : i.1 = j <;> simp [h, coordAt]
    refine (pow_le_pow_left₀ (norm_nonneg _) e4 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    simp only [sq_abs, norm_pos_sq, hV]
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : oneCurvature j x ≤ 0 := by
    rw [h3]
    nlinarith [pow_pos h0 6]
  rw [e1]
  refine mul_nonneg hl ?_
  have h6 : 0 ≤ oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2 := by
    have h7 : oneCurvature j x * ‖pos x j‖ ^ 2 = (-s ^ 2 + 3 / 4 * s ^ 3) * (1 - s ^ 4) := by
      rw [h3, ← h4]
      ring
    rw [h7, h2]
    have h8 : s ^ 7 ≤ s ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    nlinarith [pow_pos h0 3, pow_pos h0 6]
  have h9 := mul_le_mul_of_nonpos_left e3 h5
  nlinarith [mul_nonneg h6 hV0]

/-- The gradient of the weight points along the position of electron `j`. -/
lemma pos_gradient_oneWeight (lam : ℝ) (x : Config n) (i : Fin n) :
    pos (∇ (oneWeight j lam) x) i = if i = j then (lam * oneSlope j x) • pos x j else 0 := by
  ext a
  simp only [pos, gradient_apply, partialDeriv_oneWeight, coordAt]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

lemma nuclearForce_oneWeight_le (mol : Molecule) {lam : ℝ} (hl : 0 ≤ lam) (x : Config n) :
    nuclearForce mol (oneWeight j lam) x ≤
      lam * ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2 := by
  rw [nuclearForce, Finset.sum_eq_single j (fun i _ hi => by simp [pos_gradient_oneWeight, hi])
    (by simp), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [pos_gradient_oneWeight, ite_eq_left rfl, mul_left_comm lam]
  refine mul_le_mul_of_nonneg_left ?_ (mol.charge_pos a).le
  set y := pos x j - mol.position a
  rw [real_inner_smul_right]
  have h1 : ⟪y, pos x j⟫_ℝ ≤ ‖y‖ * ‖pos x j‖ := real_inner_le_norm _ _
  have h2 := norm_mul_oneSlope_le (j := j) x
  have h3 := (oneSlope_pos (j := j) x).le
  have h4 : lam * oneSlope j x * ⟪y, pos x j⟫_ℝ ≤ lam * ‖y‖ := by
    calc _ ≤ lam * oneSlope j x * (‖y‖ * ‖pos x j‖) := by gcongr
      _ = lam * ‖y‖ * (‖pos x j‖ * oneSlope j x) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  rcases eq_or_ne ‖y‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The value of `F''[∇F, ∇F]`. -/
lemma weightPotential_oneWeight (lam : ℝ) (x : Config n) :
    weightPotential (oneWeight j lam) x = lam ^ 3 * (oneSlope j x ^ 2 * (‖pos x j‖ ^ 2 *
      (oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2))) -
        1 / 4 * Δ (Δ (oneWeight j lam)) x := by
  rw [weightPotential]
  congr 1
  simp only [hessian_oneWeight, partialDeriv_oneWeight]
  have h1 : ∀ i, ∑ k, lam * (oneSlope j x * (if k = i ∧ k.1 = j then 1 else 0) +
      oneCurvature j x * (coordAt j i x * coordAt j k x)) * (lam * oneSlope j x * coordAt j i x) *
        (lam * oneSlope j x * coordAt j k x) = lam ^ 3 * oneSlope j x ^ 2 *
          (oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2) * coordAt j i x ^ 2 := by
    intro i
    have h2 : ∀ k, lam * (oneSlope j x * (if k = i ∧ k.1 = j then 1 else 0) +
      oneCurvature j x * (coordAt j i x * coordAt j k x)) * (lam * oneSlope j x * coordAt j i x) *
        (lam * oneSlope j x * coordAt j k x) = lam ^ 3 * oneSlope j x ^ 3 * coordAt j i x *
          ((if k = i ∧ k.1 = j then 1 else 0) * coordAt j k x) +
          lam ^ 3 * oneSlope j x ^ 2 * oneCurvature j x * coordAt j i x ^ 2 * coordAt j k x ^ 2 :=
      fun k => by ring
    have h3 : ∑ k, (if k = i ∧ k.1 = j then (1 : ℝ) else 0) * coordAt j k x = coordAt j i x := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      by_cases h : i.1 = j <;> simp [h, coordAt]
    simp only [h2]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, ← norm_pos_sq]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, ← norm_pos_sq]
  ring

lemma abs_bilaplacian_oneWeight_le (j : Fin n) : ∃ C, 0 ≤ C ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ x : Config n,
    |Δ (Δ (oneWeight j lam)) x| ≤ lam * (C * powerAt j (-3 / 4) x) := by
  obtain ⟨C, hC⟩ := abs_bilaplacian_powerAt_le (n := n) j (1 / 2)
  obtain ⟨C', hC'⟩ := abs_bilaplacian_powerAt_le (n := n) j (1 / 4)
  have h1 := contDiff_powerAt (n := n) j (1 / 2)
  have h2 := contDiff_powerAt (n := n) j (1 / 4)
  refine ⟨|C| + |C'|, by positivity, fun lam hl x => ?_⟩
  unfold oneWeight
  rw [laplacian_const_mul_fun smooth_aux, laplacian_const_mul_fun (contDiff_laplacian smooth_aux),
    abs_mul, abs_of_nonneg hl, laplacian_add_fun h1 (contDiff_const.mul h2),
    laplacian_const_mul_fun h2, laplacian_add_fun (contDiff_laplacian h1)
      (contDiff_const.mul (contDiff_laplacian h2)), laplacian_const_mul_fun (contDiff_laplacian h2)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hl
  simp only [add_mul, neg_one_mul, abs_neg]
  refine add_le_add ((hC x).trans ?_) ((hC' x).trans ?_)
  · exact mul_le_mul (le_abs_self C) (powerAt_le j (by norm_num) x) (powerAt_pos j _ x).le
      (abs_nonneg _)
  · exact mul_le_mul (le_abs_self C') (powerAt_le j (by norm_num) x) (powerAt_pos j _ x).le
      (abs_nonneg _)

/-- The value of the weight at the radius `R`. -/
def oneValue (R : ℝ) : ℝ := (1 + R ^ 2) ^ (1 / 2 : ℝ) + -1 * (1 + R ^ 2) ^ (1 / 4 : ℝ)

lemma oneWeight_eq (lam : ℝ) (x : Config n) : oneWeight j lam x = lam * oneValue ‖pos x j‖ := rfl

lemma oneValue_mono {R R' : ℝ} (h0 : 0 ≤ R) (h : R ≤ R') : oneValue R ≤ oneValue R' := by
  have e0 : 1 ≤ 1 + R ^ 2 := by linarith [sq_nonneg R]
  have e1 : 1 + R ^ 2 ≤ 1 + R' ^ 2 := by gcongr
  have e2 : (1 + R ^ 2) ^ (1 / 4 : ℝ) ≤ (1 + R' ^ 2) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) e1 (by norm_num)
  have e3 : 1 ≤ (1 + R ^ 2) ^ (1 / 4 : ℝ) := Real.one_le_rpow e0 (by norm_num)
  have e4 : ∀ q : ℝ, 0 ≤ q → q ^ (1 / 2 : ℝ) = (q ^ (1 / 4 : ℝ)) ^ 2 := fun q hq => by
    rw [← Real.rpow_mul_natCast hq]
    norm_num
  rw [oneValue, oneValue, e4 _ (by linarith), e4 _ (by linarith)]
  nlinarith

lemma oneWeight_mono {lam : ℝ} (hl : 0 ≤ lam) {x x' : Config n} (h : ‖pos x j‖ ≤ ‖pos x' j‖) :
    oneWeight j lam x ≤ oneWeight j lam x' :=
  mul_le_mul_of_nonneg_left (oneValue_mono (norm_nonneg _) h) hl

lemma oneSlope_mul_norm_mono {x x' : Config n} (h : ‖pos x j‖ ≤ ‖pos x' j‖) :
    oneSlope j x * ‖pos x j‖ ≤ oneSlope j x' * ‖pos x' j‖ := by
  have h1 : 1 + ‖pos x j‖ ^ 2 ≤ 1 + ‖pos x' j‖ ^ 2 := by gcongr
  have h2 : ∀ x : Config n, oneSlope j x =
      powerAt j (-1 / 2) x * (1 - 1 / 2 * powerAt j (-1 / 4) x) := fun x => by
    rw [mul_sub, mul_one, mul_left_comm, powerAt_mul, oneSlope]
    norm_num
  have h3 : powerAt j (-1 / 4) x' ≤ powerAt j (-1 / 4) x :=
    Real.rpow_le_rpow_of_nonpos (by linarith [one_le_base j x]) h1 (by norm_num)
  have h4 : ∀ x : Config n, powerAt j (-1 / 4) x ≤ 1 := fun x =>
    (powerAt_le j (by norm_num) x).trans_eq (powerAt_zero j x)
  have h5 : powerAt j (-1 / 2) x * ‖pos x j‖ ≤ powerAt j (-1 / 2) x' * ‖pos x' j‖ := by
    have e : ∀ x : Config n, (powerAt j (-1 / 2) x * ‖pos x j‖) ^ 2 = 1 - powerAt j (-1) x := by
      intro x
      have e1 := powerAt_mul j (-1) 1 x
      rw [powerAt_one, show (-1 + 1 : ℝ) = 0 by norm_num, powerAt_zero] at e1
      have e2 := powerAt_mul j (-1 / 2) (-1 / 2) x
      rw [show (-1 / 2 + -1 / 2 : ℝ) = -1 by norm_num] at e2
      rw [mul_pow, pow_two (powerAt j (-1 / 2) x), e2]
      linarith
    have e3 : powerAt j (-1) x' ≤ powerAt j (-1) x :=
      Real.rpow_le_rpow_of_nonpos (by linarith [one_le_base j x]) h1 (by norm_num)
    refine (pow_le_pow_iff_left₀ (mul_nonneg (powerAt_pos j _ x).le (norm_nonneg _))
      (mul_nonneg (powerAt_pos j _ x').le (norm_nonneg _)) two_ne_zero).1 ?_
    rw [e, e]
    linarith
  rw [h2, h2, mul_right_comm, mul_right_comm (powerAt j (-1 / 2) x')]
  exact mul_le_mul h5 (by linarith) (by linarith [h4 x])
    (mul_nonneg (powerAt_pos j _ x').le (norm_nonneg _))

/-- The average of the repulsion over the exchange of two electrons has the right sign. -/
lemma pairPush_oneWeight_nonneg {lam : ℝ} (hl : 0 ≤ lam) (i k : Fin n) (x : Config n)
    (hik : i ≠ k) : 0 ≤ Real.exp (oneWeight j lam x) ^ 2 * pairPush (oneWeight j lam) i k x +
      Real.exp (oneWeight j lam (permute (Equiv.swap i k) x)) ^ 2 *
        pairPush (oneWeight j lam) i k (permute (Equiv.swap i k) x) := by
  have key : ∀ x x' : Config n, 0 ≤ ⟪pos x j - pos x' j,
      (Real.exp (oneWeight j lam x) ^ 2 * (lam * oneSlope j x)) • pos x j -
        (Real.exp (oneWeight j lam x') ^ 2 * (lam * oneSlope j x')) • pos x' j⟫_ℝ := by
    have mono : ∀ x x' : Config n, ‖pos x j‖ ≤ ‖pos x' j‖ →
        Real.exp (oneWeight j lam x) ^ 2 * (lam * oneSlope j x) * ‖pos x j‖ ≤
          Real.exp (oneWeight j lam x') ^ 2 * (lam * oneSlope j x') * ‖pos x' j‖ := by
      intro x x' h
      have h1 := oneWeight_mono hl h
      have h2 := oneSlope_mul_norm_mono h
      have h3 := (oneSlope_pos (j := j) x).le
      have h4 : 0 ≤ lam * (oneSlope j x * ‖pos x j‖) := by positivity
      calc _ = Real.exp (oneWeight j lam x) ^ 2 * (lam * (oneSlope j x * ‖pos x j‖)) := by ring
        _ ≤ Real.exp (oneWeight j lam x') ^ 2 * (lam * (oneSlope j x' * ‖pos x' j‖)) := by gcongr
        _ = _ := by ring
    intro x x'
    have h3 := (oneSlope_pos (j := j) x).le
    have h4 := (oneSlope_pos (j := j) x').le
    exact radial_inner_nonneg (by positivity) (by positivity) (mono x' x) (mono x x')
  set x' := permute (Equiv.swap i k) x with hx'
  have hi : pos x' i = pos x k := by rw [hx', pos_permute, Equiv.swap_apply_left]
  have hk : pos x' k = pos x i := by rw [hx', pos_permute, Equiv.swap_apply_right]
  simp only [pairPush, pos_gradient_oneWeight]
  by_cases h1 : i = j
  · subst h1
    have h2 := key x x'
    simp only [ite_true, hik.symm, ite_false, sub_zero]
    rw [hi] at h2 ⊢
    rw [hk]
    refine h2.trans_eq ?_
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right]
    ring
  · by_cases h2 : k = j
    · subst h2
      have h3 := key x x'
      simp only [ite_true, hik, ite_false, zero_sub]
      rw [hk] at h3 ⊢
      rw [hi]
      refine h3.trans_eq ?_
      simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_smul_right]
      ring
    · simp [h1, h2]

/-- A lower bound of the term `F''[∇F, ∇F]`. -/
lemma le_oneWeight_main {lam : ℝ} (hl : 0 ≤ lam) (x : Config n) :
    0 ≤ lam ^ 3 * (oneSlope j x ^ 2 * (‖pos x j‖ ^ 2 *
      (oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2))) ∧
    (1 ≤ ‖pos x j‖ → lam ^ 3 / 32 * powerAt j (-3 / 4) x ≤ lam ^ 3 * (oneSlope j x ^ 2 *
      (‖pos x j‖ ^ 2 * (oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2)))) := by
  obtain ⟨s, h0, h1, h2, h3, h4, h5⟩ := oneWeight_coefficients (j := j) x
  have e1 : lam ^ 3 * (oneSlope j x ^ 2 * (‖pos x j‖ ^ 2 * (oneSlope j x +
      oneCurvature j x * ‖pos x j‖ ^ 2))) = lam ^ 3 * ((1 - s ^ 4) * (1 - 1 / 2 * s) ^ 2 *
        (1 / 4 * s ^ 3 + s ^ 6 - 3 / 4 * s ^ 7)) := by
    rw [h2, h3, ← h4]
    have e2 : s ^ 2 - 1 / 2 * s ^ 3 + (-s ^ 6 + 3 / 4 * s ^ 7) * ‖pos x j‖ ^ 2 =
        1 / 4 * s ^ 3 + s ^ 6 - 3 / 4 * s ^ 7 := by
      linear_combination (-s ^ 2 + 3 / 4 * s ^ 3) * h4
    rw [e2]
    ring
  have e3 : 0 ≤ 1 - s ^ 4 := by linarith [pow_le_one₀ (n := 4) h0.le h1]
  have e4 : (1 / 4 : ℝ) ≤ (1 - 1 / 2 * s) ^ 2 := by nlinarith
  have e5 : 1 / 4 * s ^ 3 ≤ 1 / 4 * s ^ 3 + s ^ 6 - 3 / 4 * s ^ 7 := by
    have : s ^ 7 ≤ s ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    linarith [pow_pos h0 6]
  have main : lam ^ 3 * ((1 - s ^ 4) * (1 / 4) * (1 / 4 * s ^ 3)) ≤ lam ^ 3 * ((1 - s ^ 4) *
      (1 - 1 / 2 * s) ^ 2 * (1 / 4 * s ^ 3 + s ^ 6 - 3 / 4 * s ^ 7)) := by gcongr
  rw [e1, h5]
  refine ⟨le_trans (by positivity) main, fun hx => le_trans ?_ main⟩
  have hs4 : 1 / 2 ≤ 1 - s ^ 4 := by nlinarith [pow_pos h0 4, one_le_pow₀ hx (n := 2)]
  calc lam ^ 3 / 32 * s ^ 3 = lam ^ 3 * (1 / 2 * (1 / 4) * (1 / 4 * s ^ 3)) := by ring
    _ ≤ _ := by gcongr

/-- Far from the nuclei their force is small. -/
lemma nuclear_sum_le (mol : Molecule) (x : Config n)
    (hx : 1 + 2 * ∑ a, ‖mol.position a‖ ≤ ‖pos x j‖) :
    ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2 ≤
      (∑ a, mol.charge a) * (8 * powerAt j (-3 / 4) x) := by
  obtain ⟨s, h0, h1, h2, h3, h4, h5⟩ := oneWeight_coefficients (j := j) x
  have hA0 : 0 ≤ ∑ a, ‖mol.position a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hy1 : 1 ≤ ‖pos x j‖ := le_trans (by linarith) hx
  have hs4 : s ^ 4 ≤ 1 / 2 := by nlinarith [pow_pos h0 4, one_le_pow₀ hy1 (n := 2)]
  rw [h5, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mol.charge_pos a).le
  have ha : ‖mol.position a‖ ≤ ∑ a, ‖mol.position a‖ :=
    Finset.single_le_sum (f := fun a => ‖mol.position a‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
  have h6 : ‖pos x j‖ / 2 ≤ ‖pos x j - mol.position a‖ := by
    linarith [norm_sub_norm_le (pos x j) (mol.position a)]
  have h7 : 0 < ‖pos x j - mol.position a‖ := by linarith
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  have h8 : (‖pos x j‖ / 2) ^ 2 ≤ ‖pos x j - mol.position a‖ ^ 2 := by gcongr
  have h9 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  calc (1 : ℝ) ≤ 8 * s ^ 4 * (‖pos x j‖ / 2) ^ 2 := by nlinarith
    _ ≤ _ := by gcongr

/-- **The bound for large `λ`.** Far from the nuclei the term `F''[∇F, ∇F]` wins. -/
lemma exists_oneWeight_bound (mol : Molecule) (j : Fin n) : ∃ (R₁ C lam₀ f₁ : ℝ), 0 < lam₀ ∧
    ∀ lam, lam₀ ≤ lam → ∀ x : Config n,
      Real.exp (lam * f₁) ^ 2 * (lam ^ 3 / 64 *
        (if R₁ ≤ ‖pos x j‖ then powerAt j (-3 / 4) x else 0) -
          lam * (C + ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2)) ≤
      (weightPotential (oneWeight j lam) x - nuclearForce mol (oneWeight j lam) x) *
        Real.exp (oneWeight j lam x) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := abs_bilaplacian_oneWeight_le (n := n) j
  set Z := ∑ a, mol.charge a with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  set A := ∑ a, ‖mol.position a‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ => norm_nonneg _
  refine ⟨1 + 2 * A, C, 1 + 64 * (C + 8 * Z), oneValue (1 + 2 * A), by positivity,
    fun lam hlam x => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (by linarith) hlam
  have hl : 0 ≤ lam := by linarith
  have hS0 : 0 ≤ ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (mol.charge_pos a).le (by positivity)
  have hp0 := (powerAt_pos j (-3 / 4) x).le
  have hbx := (le_abs_self _).trans (hb lam hl x)
  have hnf := nuclearForce_oneWeight_le (j := j) mol hl x
  obtain ⟨hm0, hm1⟩ := le_oneWeight_main (j := j) hl x
  have hsum := nuclear_sum_le (j := j) mol x
  have hp1 : powerAt j (-3 / 4) x ≤ 1 :=
    (powerAt_le j (by norm_num) x).trans_eq (powerAt_zero j x)
  rw [weightPotential_oneWeight, oneWeight_eq]
  generalize ∑ a, mol.charge a * ‖pos x j - mol.position a‖⁻¹ ^ 2 = S at *
  generalize lam ^ 3 * (oneSlope j x ^ 2 * (‖pos x j‖ ^ 2 *
    (oneSlope j x + oneCurvature j x * ‖pos x j‖ ^ 2))) = m at *
  generalize Δ (Δ (oneWeight j lam)) x = b at *
  generalize nuclearForce mol (oneWeight j lam) x = f at *
  generalize powerAt j (-3 / 4) x = p at *
  have hB : 0 ≤ lam * (C + S) := by positivity
  by_cases hx : 1 + 2 * A ≤ ‖pos x j‖
  · -- Far from the nuclei.
    have h1 := hm1 (le_trans (by linarith) hx)
    have h2 := mul_le_mul_of_nonneg_left (hsum hx) hl
    have h3 : 64 * (C + 8 * Z) ≤ lam ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hl hp0)
    have h5 : 0 ≤ lam * (C * p) := by positivity
    have h6 : lam ^ 3 / 64 * p ≤ m - 1 / 4 * b - f := by linarith
    have h7 : lam * oneValue (1 + 2 * A) ≤ lam * oneValue ‖pos x j‖ :=
      mul_le_mul_of_nonneg_left (oneValue_mono (by positivity) hx) hl
    rw [ite_eq_left hx]
    calc _ ≤ Real.exp (lam * oneValue (1 + 2 * A)) ^ 2 * (lam ^ 3 / 64 * p) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ Real.exp (lam * oneValue ‖pos x j‖) ^ 2 * (lam ^ 3 / 64 * p) := by gcongr
      _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
  · -- Near the nuclei.
    rw [ite_eq_right hx]
    push Not at hx
    have h2 : lam * (C * p) ≤ lam * C :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC hp1) hl
    have h3 : 0 ≤ lam * C := by positivity
    have h6 : -(lam * (C + S)) ≤ m - 1 / 4 * b - f := by linarith
    have h7 : lam * oneValue ‖pos x j‖ ≤ lam * oneValue (1 + 2 * A) :=
      mul_le_mul_of_nonneg_left (oneValue_mono (norm_nonneg _) hx.le) hl
    have h8 : Real.exp (lam * oneValue ‖pos x j‖) ^ 2 ≤
        Real.exp (lam * oneValue (1 + 2 * A)) ^ 2 := by gcongr
    calc _ = -(lam * (C + S)) * Real.exp (lam * oneValue (1 + 2 * A)) ^ 2 := by ring
      _ ≤ -(lam * (C + S)) * Real.exp (lam * oneValue ‖pos x j‖) ^ 2 :=
          mul_le_mul_of_nonpos_left h8 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)

end MolecularGround
