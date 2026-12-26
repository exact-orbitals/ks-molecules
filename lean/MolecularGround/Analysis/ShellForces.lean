module

public import MolecularGround.Analysis.CurveCoulomb
public import MolecularGround.Analysis.ShellLength

/-!
# The Coulomb forces along the gradient of the length

The gradient of `shellLength` has a length between `1/2` and a constant
(`half_le_norm_gradient_shellLength`, `norm_gradient_shellLength_le`). For a weight whose gradient
is a multiple of it, the repulsion of the electrons helps up to an error, and the attraction by the
nuclei is an error, since an electron near a nucleus hardly enters
(`ae_fderiv_coulombEnergy_shell_le`).
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

lemma smooth_shellLength : ContDiff ℝ ∞ (shellLength (n := n)) := hasDerivOrder_shellLength.smooth

lemma pos_gradient_shellLength (x : Config n) (j : Fin n) :
    pos (∇ shellLength x) j = shellSlope j x • pos x j := by
  ext a
  have h1 : pos (∇ shellLength x) j a = fderiv ℝ shellLength x (EuclideanSpace.single (j, a) 1) :=
    gradient_apply shellLength x (j, a)
  rw [h1, fderiv_shellLength, Finset.sum_eq_single j]
  · have h2 : pos (EuclideanSpace.single (j, a) (1 : ℝ)) j = EuclideanSpace.single a 1 := by
      ext b
      simp [pos]
    rw [h2, EuclideanSpace.inner_single_right]
    simp
  · intro k _ hk
    have h2 : pos (EuclideanSpace.single (j, a) (1 : ℝ)) k = 0 := by
      ext b
      simp [pos, hk]
    rw [h2, inner_zero_right, mul_zero]
  · simp

lemma abs_shellSlope_le (j : Fin n) (x : Config n) :
    |shellSlope j x| ≤ shellShare j x / shellScale x ^ 3 + 2 * n / shellScale x ^ 5 := by
  have hs := shellScale_pos x
  have h0 : 0 ≤ shellShare j x / shellScale x ^ 3 :=
    div_nonneg (shellShare_nonneg j x) (by positivity)
  refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg h0).le (abs_shellDrift_le x))

lemma norm_gradient_shellLength_le (x : Config n) : ‖∇ shellLength x‖ ≤ 1 + 2 * n := by
  have hs := shellScale_pos x
  have hs1 := one_le_shellScale x
  have h1 : ∀ j, |shellSlope j x| ≤ (1 + 2 * n) / shellScale x ^ 3 := by
    intro j
    refine (abs_shellSlope_le j x).trans ?_
    rw [add_div]
    gcongr
    · exact shellShare_le_one j x
    · norm_num
  have h2 : ‖∇ shellLength x‖ ^ 2 ≤ (1 + 2 * n : ℝ) ^ 2 := by
    rw [← sum_norm_pos_sq]
    have h3 : ∀ j, ‖pos (∇ shellLength x) j‖ ^ 2 ≤
        ((1 + 2 * n) / shellScale x ^ 3) ^ 2 * ‖pos x j‖ ^ 2 := by
      intro j
      rw [pos_gradient_shellLength, norm_smul, mul_pow, Real.norm_eq_abs]
      have := h1 j
      gcongr
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [← Finset.mul_sum, sum_norm_pos_sq, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      ← pow_mul, shellScale_pow_six]
    gcongr
    linarith
  exact le_of_sq_le_sq h2 (by positivity)

/-- The gradient is not small far out. -/
lemma half_le_norm_gradient_shellLength {x : Config n} (h : 12 * n + 2 ≤ shellScale x) :
    1 / 2 ≤ ‖∇ shellLength x‖ := by
  have hs := shellScale_pos x
  have h6 := shellScale_pow_six x
  set s := shellScale x with hsd
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs2 : 2 ≤ s := by linarith
  -- The derivative along `x`.
  have h1 : s ^ 3 / 2 ≤ fderiv ℝ shellLength x x := by
    have h2 : ∀ j, (‖pos x j‖ ^ 2 - s ^ 4 / 4) / s ^ 3 ≤
        shellShare j x / s ^ 3 * ‖pos x j‖ ^ 2 := by
      intro j
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hT := shellBase_pos j x
      have h3 : s ^ 8 * (shellBase j x ^ 2)⁻¹ * ‖pos x j‖ ^ 2 ≤ s ^ 4 / 4 := by
        rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (by positivity), shellBase, ← hsd]
        nlinarith [mul_nonneg (pow_pos hs 4).le (sq_nonneg (s ^ 4 - ‖pos x j‖ ^ 2))]
      rw [shellShare, ← hsd]
      linarith
    have h3 : fderiv ℝ shellLength x x =
        ∑ j, shellShare j x / s ^ 3 * ‖pos x j‖ ^ 2 + shellDrift x * ‖x‖ ^ 2 := by
      rw [fderiv_shellLength, ← sum_norm_pos_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_self_eq_norm_sq, shellSlope, add_mul]
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_norm_pos_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : -(2 * n * s) ≤ shellDrift x * ‖x‖ ^ 2 := by
      have h7 := (abs_le.1 (abs_shellDrift_le x)).1
      rw [← hsd] at h7
      have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖x‖)
      have h9 : 2 * n / s ^ 5 * ‖x‖ ^ 2 ≤ 2 * n * s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : ‖x‖ ^ 2 ≤ s ^ 6 := by linarith
        calc _ ≤ 2 * (n : ℝ) * s ^ 6 := by gcongr
          _ = _ := by ring
      linarith
    have h7 : (‖x‖ ^ 2 - n * (s ^ 4 / 4)) / s ^ 3 = s ^ 3 - 1 / s ^ 3 - n * s / 4 := by
      rw [show ‖x‖ ^ 2 = s ^ 6 - 1 by linarith]
      field_simp
    have h8 : 1 / s ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have h9 : (12 * n + 2) * s * 2 ≤ s ^ 3 := by
      nlinarith [mul_le_mul h hs2 (by norm_num) hs.le]
    rw [h3]
    nlinarith [mul_nonneg hn hs.le]
  have h2 : fderiv ℝ shellLength x x ≤ ‖∇ shellLength x‖ * ‖x‖ := by
    rw [← inner_gradient_left]
    exact real_inner_le_norm _ _
  have h3 : ‖x‖ ≤ s ^ 3 := norm_le_shellScale_pow_three x
  have h4 : s ^ 3 * (1 / 2) ≤ s ^ 3 * ‖∇ shellLength x‖ := by
    have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (∇ shellLength x))
    linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-! ## The forces -/

lemma inv_norm_pos_sub_position_le_nearness (mol : Molecule) (x : Config n) (j : Fin n)
    (a : Fin mol.numNuclei) : ‖pos x j - mol.position a‖⁻¹ ≤ mol.nearness x := by
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => by split_ifs <;> positivity))
  exact (Finset.single_le_sum (f := fun b => ‖pos x j - mol.position b‖⁻¹)
    (fun b _ => by positivity) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun j => ∑ b, ‖pos x j - mol.position b‖⁻¹)
        (fun j _ => by positivity) (Finset.mem_univ j))

lemma inv_norm_pos_sub_pos_le_nearness (mol : Molecule) (x : Config n) {j k : Fin n}
    (hjk : j < k) : ‖pos x j - pos x k‖⁻¹ ≤ mol.nearness x := by
  have h1 : ∀ j k : Fin n, 0 ≤ if j < k then ‖pos x j - pos x k‖⁻¹ else 0 := fun j k => by
    split_ifs <;> positivity
  have h2 := Finset.single_le_sum (fun k _ => h1 j k) (Finset.mem_univ k)
  rw [ite_eq_left hjk] at h2
  exact h2.trans ((Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => h1 j k)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by positivity)))

/-- Two vectors with factors that grow with the length. -/
lemma inner_sub_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ‖x‖ ≤ ‖y‖ → a ≤ b) (h2 : ‖y‖ ≤ ‖x‖ → b ≤ a) :
    0 ≤ ⟪x - y, a • x - b • y⟫_ℝ := by
  have h3 : ⟪x - y, a • x - b • y⟫_ℝ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a + b) * ⟪x, y⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  have h4 := mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (add_nonneg ha hb)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  rw [h3]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (mul_le_mul (h1 h) h hx hb))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (mul_le_mul (h2 h) h hy ha))]

variable {F : Config n → ℝ} {x : Config n} {p D : ℝ}

lemma pos_gradient_of_eq (hF : ∇ F x = p • ∇ shellLength x) (j : Fin n) :
    pos (∇ F x) j = (p * shellSlope j x) • pos x j := by
  rw [hF, mul_smul, ← pos_gradient_shellLength]
  rfl

/-- The repulsion of two electrons. -/
lemma pairForce_shell_ge (mol : Molecule) (hF : ∇ F x = p • ∇ shellLength x) (hp : 0 ≤ p)
    (hpD : p ≤ D) {j k : Fin n} (hjk : j < k) :
    -(2 * n * D / shellScale x ^ 5 * (1 + mol.nearness x ^ 2)) ≤ pairForce F j k x := by
  have hs := shellScale_pos x
  have hD := hp.trans hpD
  set d := ‖pos x j - pos x k‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : d⁻¹ ≤ mol.nearness x := inv_norm_pos_sub_pos_le_nearness mol x hjk
  have h2 : d⁻¹ ≤ 1 + mol.nearness x ^ 2 := by nlinarith [sq_nonneg (mol.nearness x - 1)]
  have h3 : pos (∇ F x) j - pos (∇ F x) k = (p / shellScale x ^ 3) •
      (shellShare j x • pos x j - shellShare k x • pos x k) +
        (p * shellDrift x) • (pos x j - pos x k) := by
    rw [pos_gradient_of_eq hF, pos_gradient_of_eq hF, shellSlope, shellSlope]
    module
  have h4 : 0 ≤ ⟪pos x j - pos x k, shellShare j x • pos x j - shellShare k x • pos x k⟫_ℝ :=
    inner_sub_smul_nonneg (shellShare_nonneg j x) (shellShare_nonneg k x) shellShare_mono
      shellShare_mono
  rw [pairForce, h3, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, ← hd, mul_add (d ^ 3)⁻¹]
  have h5 : 0 ≤ (d ^ 3)⁻¹ * (p / shellScale x ^ 3 *
      ⟪pos x j - pos x k, shellShare j x • pos x j - shellShare k x • pos x k⟫_ℝ) := by positivity
  have h6 : (d ^ 3)⁻¹ * (p * shellDrift x * d ^ 2) = p * shellDrift x * d⁻¹ := by
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · field_simp
  have h7 : -(D * (2 * n / shellScale x ^ 5)) ≤ p * shellDrift x := by
    have h8 := abs_le.1 (abs_shellDrift_le x)
    have h9 : 0 ≤ 2 * (n : ℝ) / shellScale x ^ 5 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h8.1 hp, mul_le_mul_of_nonneg_right hpD h9]
  have h8 := mul_le_mul_of_nonneg_right h7 (inv_nonneg.2 hd0)
  have h9 : D * (2 * n / shellScale x ^ 5) * d⁻¹ ≤
      D * (2 * n / shellScale x ^ 5) * (1 + mol.nearness x ^ 2) := by gcongr
  rw [h6]
  have h10 : 2 * n * D / shellScale x ^ 5 = D * (2 * n / shellScale x ^ 5) := by ring
  rw [h10]
  linarith

/-- The attraction by one nucleus. -/
lemma nuclearForce_shell_term_le (mol : Molecule) (hF : ∇ F x = p • ∇ shellLength x) (hp : 0 ≤ p)
    (hpD : p ≤ D) (j : Fin n) (a : Fin mol.numNuclei) :
    (‖pos x j - mol.position a‖ ^ 3)⁻¹ * ⟪pos x j - mol.position a, pos (∇ F x) j⟫_ℝ ≤
      D * (2 + 2 * (‖mol.position a‖ + n) ^ 2) / shellScale x ^ 5 * (1 + mol.nearness x ^ 2) := by
  have hs := shellScale_pos x
  have hD := hp.trans hpD
  set d := ‖pos x j - mol.position a‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  set r := ‖pos x j‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set R := ‖mol.position a‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrd : r ≤ d + R := by
    have := norm_add_le (pos x j - mol.position a) (mol.position a)
    rwa [sub_add_cancel] at this
  have h1 : d⁻¹ ≤ mol.nearness x := inv_norm_pos_sub_position_le_nearness mol x j a
  have h2 : (d⁻¹) ^ 2 ≤ mol.nearness x ^ 2 := by gcongr
  -- The gradient at the electron.
  have h3 : ‖pos (∇ F x) j‖ ≤ D * ((r + n) ^ 2 / shellScale x ^ 5) := by
    rw [pos_gradient_of_eq hF, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_assoc,
      ← hr]
    refine mul_le_mul hpD ?_ (by positivity) hD
    refine (mul_le_mul_of_nonneg_right (abs_shellSlope_le j x) hr0).trans ?_
    have h4 := shellShare_mul_le j x
    rw [← hr] at h4
    have h5 : shellShare j x / shellScale x ^ 3 * r ≤ r ^ 2 / shellScale x ^ 5 := by
      calc _ = shellShare j x * r / shellScale x ^ 3 := by ring
        _ ≤ r ^ 2 / shellScale x ^ 2 / shellScale x ^ 3 := by gcongr
        _ = _ := by field_simp
    have h6 : (r + n) ^ 2 / shellScale x ^ 5 =
        r ^ 2 / shellScale x ^ 5 + 2 * n / shellScale x ^ 5 * r +
          n ^ 2 / shellScale x ^ 5 := by ring
    have h7 : 0 ≤ (n : ℝ) ^ 2 / shellScale x ^ 5 := by positivity
    rw [add_mul, h6]
    linarith
  have h4 : (d ^ 3)⁻¹ * ⟪pos x j - mol.position a, pos (∇ F x) j⟫_ℝ ≤
      (d⁻¹) ^ 2 * (D * ((r + n) ^ 2 / shellScale x ^ 5)) := by
    have h5 := (real_inner_le_norm (pos x j - mol.position a) (pos (∇ F x) j)).trans
      (mul_le_mul_of_nonneg_left h3 hd0)
    rw [← hd] at h5
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · field_simp
  have h5 : (d⁻¹) ^ 2 * (r + n) ^ 2 ≤ (2 + 2 * (R + n) ^ 2) * (1 + mol.nearness x ^ 2) := by
    have h6 : (r + n) ^ 2 ≤ 2 * d ^ 2 + 2 * (R + n) ^ 2 := by
      nlinarith [sq_nonneg (d - (R + n))]
    have h7 : (d⁻¹) ^ 2 * d ^ 2 ≤ 1 := by
      rcases hd0.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · field_simp
        exact le_rfl
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg d⁻¹),
      mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * (R + n) ^ 2),
      sq_nonneg (mol.nearness x), sq_nonneg (R + n)]
  refine h4.trans ?_
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ D / shellScale x ^ 5)
  refine (le_of_eq ?_).trans (h6.trans (le_of_eq ?_)) <;> ring

/-- The constant in the bound of the forces. -/
def forceBound (mol : Molecule) (n : ℕ) : ℝ :=
  ∑ _j : Fin n, ∑ a, mol.charge a * (2 + 2 * (‖mol.position a‖ + n) ^ 2) +
    ∑ _j : Fin n, ∑ _k : Fin n, 2 * (n : ℝ)

lemma forceBound_nonneg (mol : Molecule) (n : ℕ) : 0 ≤ forceBound mol n := by
  refine add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => ?_) (by positivity)
  have := mol.charge_pos a
  positivity

/-- **The forces** along the gradient of a weight. -/
lemma ae_fderiv_coulombEnergy_shell_le (mol : Molecule) (F : Config n → ℝ) :
    ∀ᵐ x, ∀ p D, ∇ F x = p • ∇ shellLength x → 0 ≤ p → p ≤ D →
      fderiv ℝ mol.coulombEnergy x (∇ F x) ≤
        forceBound mol n * D * (shellScale x ^ 5)⁻¹ * (1 + mol.nearness x ^ 2) := by
  filter_upwards [ae_fderiv_coulombEnergy mol F] with x hx p D hF hp hpD
  have hs := shellScale_pos x
  have hD := hp.trans hpD
  have h1 : nuclearForce mol F x ≤ ∑ _j : Fin n, ∑ a, mol.charge a *
      (D * (2 + 2 * (‖mol.position a‖ + n) ^ 2) / shellScale x ^ 5 * (1 + mol.nearness x ^ 2)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (nuclearForce_shell_term_le mol hF hp hpD j a) (mol.charge_pos a).le
  have h2 : -(∑ j, ∑ k, if j < k then pairForce F j k x else 0) ≤ ∑ _j : Fin n, ∑ _k : Fin n,
      2 * n * D / shellScale x ^ 5 * (1 + mol.nearness x ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hjk
    · linarith [pairForce_shell_ge mol hF hp hpD hjk]
    · rw [neg_zero]
      positivity
  rw [hx, sub_eq_add_neg]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [forceBound, add_mul, Finset.sum_mul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) <;> ring

end MolecularGround
