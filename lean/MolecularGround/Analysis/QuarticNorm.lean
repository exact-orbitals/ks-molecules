module

public import MolecularGround.Analysis.FarWeight

/-!
# A smooth convex length

`quarticNorm y = (1 + ∑ⱼ |yⱼ|⁴)^{1/4}` is a smooth and convex function of the positions of `q`
electrons, of the order of `1 + |y|`. Its gradient at electron `j` is `|yⱼ|² yⱼ` times a factor that
is the same for all electrons. So the gradient is small near the nuclei, and the repulsion of the
electrons has a good sign along it. The derivative of order `k` of `quarticNorm ^ d` is
`O(quarticNorm ^ (d - k))` (`exists_quarticNorm_bound`).
-/

open Filter Topology
open scoped ContDiff InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {q : ℕ}

/-- The function `(1 + ∑ⱼ |yⱼ|⁴)^{1/4}`. -/
def quarticNorm (y : Config q) : ℝ := √√(1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2)

private lemma quartic_pos (y : Config q) : 0 < 1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2 := by positivity

lemma quarticNorm_pow_four (y : Config q) :
    quarticNorm y ^ 4 = 1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2 := by
  have h : quarticNorm y ^ 4 = (quarticNorm y ^ 2) ^ 2 := by ring
  rw [h, quarticNorm, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (quartic_pos y).le]

lemma one_le_quarticNorm (y : Config q) : 1 ≤ quarticNorm y := by
  rw [quarticNorm, Real.one_le_sqrt, Real.one_le_sqrt]
  have : 0 ≤ ∑ j, (‖pos y j‖ ^ 2) ^ 2 := by positivity
  linarith

lemma quarticNorm_pos (y : Config q) : 0 < quarticNorm y :=
  one_pos.trans_le (one_le_quarticNorm y)

lemma contDiff_quarticNorm : ContDiff ℝ ∞ (quarticNorm (q := q)) := by
  have h1 : ContDiff ℝ ∞ fun y : Config q => 1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2 :=
    contDiff_const.add (ContDiff.sum fun j _ => ((posL j).contDiff.norm_sq ℝ).pow 2)
  exact (h1.sqrt fun y => (quartic_pos y).ne').sqrt fun y =>
    (Real.sqrt_pos.2 (quartic_pos y)).ne'

lemma norm_pos_le_quarticNorm (y : Config q) (j : Fin q) : ‖pos y j‖ ≤ quarticNorm y := by
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (quarticNorm_pos y).le four_ne_zero |>.1 ?_
  rw [quarticNorm_pow_four]
  have := Finset.single_le_sum (f := fun j => (‖pos y j‖ ^ 2) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  calc ‖pos y j‖ ^ 4 = (‖pos y j‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := this.trans (by linarith)

lemma norm_le_quarticNorm (y : Config q) : ‖y‖ ≤ (q + 1) * quarticNorm y := by
  have hN := quarticNorm_pos y
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  calc ‖y‖ ^ 2 = ∑ j, ‖pos y j‖ ^ 2 := (sum_norm_pos_sq y).symm
    _ ≤ ∑ _j : Fin q, quarticNorm y ^ 2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le_quarticNorm y j) 2
    _ = q * quarticNorm y ^ 2 := by simp
    _ ≤ (q + 1) ^ 2 * quarticNorm y ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    _ = _ := by ring

lemma quarticNorm_le (y : Config q) : quarticNorm y ≤ 1 + ‖y‖ := by
  refine pow_le_pow_iff_left₀ (quarticNorm_pos y).le (by positivity) four_ne_zero |>.1 ?_
  have h1 : ∑ j, (‖pos y j‖ ^ 2) ^ 2 ≤ (‖y‖ ^ 2) ^ 2 := by
    rw [← sum_norm_pos_sq y]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _
  rw [quarticNorm_pow_four]
  have h2 := norm_nonneg y
  have h3 : (1 + ‖y‖) ^ 4 = 1 + (‖y‖ ^ 2) ^ 2 + (4 * ‖y‖ + 6 * ‖y‖ ^ 2 + 4 * ‖y‖ ^ 3) := by ring
  have h4 : 0 ≤ 4 * ‖y‖ + 6 * ‖y‖ ^ 2 + 4 * ‖y‖ ^ 3 := by positivity
  linarith

/-! ## The first two derivatives -/

private lemma hasFDerivAt_quartic (y : Config q) :
    HasFDerivAt (fun y : Config q => 1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2)
      (∑ j, (4 * ‖pos y j‖ ^ 2) • (innerSL ℝ (pos y j)).comp (posL j)) y := by
  have h1 : ∀ j, HasFDerivAt (fun y : Config q => (‖pos y j‖ ^ 2) ^ 2)
      ((4 * ‖pos y j‖ ^ 2) • (innerSL ℝ (pos y j)).comp (posL j)) y := by
    intro j
    have h2 : HasFDerivAt (fun y : Config q => ‖pos y j‖ ^ 2)
        ((2 • innerSL ℝ (pos y j)).comp (posL j)) y :=
      (hasStrictFDerivAt_norm_sq (posL j y)).hasFDerivAt.comp y (posL j).hasFDerivAt
    refine (h2.pow 2).congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  exact (HasFDerivAt.fun_sum fun j _ => h1 j).const_add 1

/-- The derivative of `quarticNorm` along `w`. -/
lemma quarticNorm_fderiv (y w : Config q) : quarticNorm y ^ 3 * fderiv ℝ quarticNorm y w =
    ∑ j, ‖pos y j‖ ^ 2 * ⟪pos y j, pos w j⟫_ℝ := by
  have h1 := ((contDiff_quarticNorm (q := q)).differentiable (by simp) y).hasFDerivAt.pow 4
  have h2 : (fun y : Config q => quarticNorm y ^ 4) = fun y => 1 + ∑ j, (‖pos y j‖ ^ 2) ^ 2 :=
    funext quarticNorm_pow_four
  rw [h2] at h1
  have h3 := congrArg (fun A => A w) (h1.unique (hasFDerivAt_quartic y))
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    posL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one] at h3
  have h4 : ∑ j, 4 * ‖pos y j‖ ^ 2 * ⟪pos y j, pos w j⟫_ℝ =
      4 * ∑ j, ‖pos y j‖ ^ 2 * ⟪pos y j, pos w j⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4] at h3
  linarith

/-- The gradient of `quarticNorm` at one electron. -/
lemma pos_gradient_quarticNorm (y : Config q) (j : Fin q) :
    pos (∇ quarticNorm y) j = (‖pos y j‖ ^ 2 / quarticNorm y ^ 3) • pos y j := by
  have hN := quarticNorm_pos y
  refine ext_inner_right ℝ fun p => ?_
  have h1 : ⟪∇ quarticNorm y, block j (WithLp.toLp 2 fun i => p i.2)⟫_ℝ =
      fderiv ℝ quarticNorm y (block j (WithLp.toLp 2 fun i => p i.2)) := inner_gradient_left
  have h2 : pos (block j (WithLp.toLp 2 fun i : Fin q × Fin 3 => p i.2)) j = p := by
    rw [pos_block_self]
    rfl
  have h3 := quarticNorm_fderiv y (block j (WithLp.toLp 2 fun i => p i.2))
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pos_block_of_ne hi, inner_zero_right, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), h2] at h3
  rw [real_inner_comm, inner_of_single (fun i hi => pos_block_of_ne hi _), h2,
    real_inner_comm] at h1
  rw [h1, real_inner_smul_left, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, h3]

lemma norm_gradient_quarticNorm_sq (y : Config q) :
    quarticNorm y ^ 6 * ‖∇ quarticNorm y‖ ^ 2 = ∑ j, ‖pos y j‖ ^ 6 := by
  have hN := quarticNorm_pos y
  rw [← sum_norm_pos_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pos_gradient_quarticNorm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

lemma norm_gradient_quarticNorm_le (y : Config q) : ‖∇ quarticNorm y‖ ≤ 1 := by
  have hN := quarticNorm_pos y
  refine pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero |>.1 ?_
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < quarticNorm y ^ 6)
  rw [norm_gradient_quarticNorm_sq, mul_one]
  calc ∑ j, ‖pos y j‖ ^ 6 ≤ ∑ j, quarticNorm y ^ 2 * (‖pos y j‖ ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le_quarticNorm y j) 2
        calc ‖pos y j‖ ^ 6 = ‖pos y j‖ ^ 2 * (‖pos y j‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ quarticNorm y ^ 2 * quarticNorm y ^ 4 := by
        rw [← Finset.mul_sum, quarticNorm_pow_four]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The gradient of `quarticNorm` is bounded from below where the function is at least two. -/
lemma le_norm_gradient_quarticNorm {y : Config q} (hy : 2 ≤ quarticNorm y) :
    1 / (4 * (q + 1)) ≤ ‖∇ quarticNorm y‖ ^ 2 := by
  have hN := quarticNorm_pos y
  set N := quarticNorm y with hNdef
  set S := ∑ j, (‖pos y j‖ ^ 2) ^ 2 with hS
  have h1 : N ^ 4 = 1 + S := quarticNorm_pow_four y
  have h2 : S ^ 2 ≤ q * (N ^ 2 * ∑ j, ‖pos y j‖ ^ 6) := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun j => (‖pos y j‖ ^ 2) ^ 2)
    rw [Finset.card_univ, Fintype.card_fin] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_pos_le_quarticNorm y j) 2
    calc ((‖pos y j‖ ^ 2) ^ 2) ^ 2 = ‖pos y j‖ ^ 2 * ‖pos y j‖ ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  rw [← norm_gradient_quarticNorm_sq] at h2
  have h5 : N ^ 4 / 2 ≤ S := by
    have := pow_le_pow_left₀ zero_le_two hy 4
    linarith
  have h6 : (N ^ 4 / 2) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : N ^ 8 * (1 / 4) ≤ N ^ 8 * (q * ‖∇ quarticNorm y‖ ^ 2) := by
    calc _ = (N ^ 4 / 2) ^ 2 := by ring
      _ ≤ _ := h6.trans h2
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_left h7 (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖∇ quarticNorm y‖]

/-- The function `quarticNorm` is convex. -/
lemma secondAlong_quarticNorm_nonneg (y w : Config q) : 0 ≤ secondAlong quarticNorm y w := by
  have hN := quarticNorm_pos y
  have hs : ContDiffAt ℝ 2 (quarticNorm (q := q)) y :=
    contDiff_quarticNorm.contDiffAt.of_le (by simp)
  have h1 : secondAlong (fun y : Config q => quarticNorm y ^ 4) y w =
      ∑ j, (4 * (‖pos y j‖ ^ 2 * ‖pos w j‖ ^ 2) + 8 * ⟪pos y j, pos w j⟫_ℝ ^ 2) := by
    have h2 : fderiv ℝ (fun y : Config q => quarticNorm y ^ 4) =
        fun y => ∑ j, (4 * ‖pos y j‖ ^ 2) • (innerSL ℝ (pos y j)).comp (posL j) := by
      funext y
      rw [← (hasFDerivAt_quartic y).fderiv]
      exact congrArg (fun F => fderiv ℝ F y) (funext quarticNorm_pow_four)
    have h3 : ∀ j, HasFDerivAt (fun y : Config q => ‖pos y j‖ ^ 2)
        ((2 • innerSL ℝ (pos y j)).comp (posL j)) y := fun j =>
      (hasStrictFDerivAt_norm_sq (posL j y)).hasFDerivAt.comp y (posL j).hasFDerivAt
    have h4 : HasFDerivAt (fun y : Config q => (∑ j, (4 * ‖pos y j‖ ^ 2) •
        (innerSL ℝ (pos y j)).comp (posL j)) w)
        (∑ j, ((4 * ‖pos y j‖ ^ 2) • (innerSL ℝ (pos w j)).comp (posL j) +
          (4 * ⟪pos y j, pos w j⟫_ℝ) • (2 • innerSL ℝ (pos y j)).comp (posL j))) y := by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        posL_apply, smul_eq_mul]
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have h5 : HasFDerivAt (fun y : Config q => ⟪pos y j, pos w j⟫_ℝ)
          ((innerSL ℝ (pos w j)).comp (posL j)) y := by
        simp only [real_inner_comm (pos w j)]
        exact ((innerSL ℝ (pos w j)).comp (posL j)).hasFDerivAt
      refine (((h3 j).const_mul 4).mul h5).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have h5 : DifferentiableAt ℝ (fderiv ℝ fun y : Config q => quarticNorm y ^ 4) y :=
      (((contDiff_quarticNorm.pow 4).contDiffAt.fderiv_right (m := 1)
        (by simp)).differentiableAt (by simp))
    have h6 := (h5.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv
    rw [h2] at h6
    rw [h4.fderiv] at h6
    have h7 := congrArg (fun A => A w) h6
    rw [← h2] at h7
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, sum_apply, smul_apply, innerSL_apply_apply, posL_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, real_inner_self_eq_norm_sq] at h7
    rw [secondAlong, ← h7]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [secondAlong_comp hs (ψ := fun t => t ^ 4) (ψ₁ := fun t => 4 * t ^ 3)
    (ψ₂ := 12 * quarticNorm y ^ 2)
    (Eventually.of_forall fun t => by simpa using hasDerivAt_pow 4 t)
    (((hasDerivAt_pow 3 _).const_mul 4).congr_deriv (by push_cast; ring))] at h1
  have h2 := quarticNorm_fderiv y w
  have h3 := quarticNorm_pow_four y
  set N := quarticNorm y
  set d := fderiv ℝ quarticNorm y w
  set A := ∑ j, ⟪pos y j, pos w j⟫_ℝ ^ 2 with hA
  have h4 : 12 * A ≤ ∑ j, (4 * (‖pos y j‖ ^ 2 * ‖pos w j‖ ^ 2) + 8 * ⟪pos y j, pos w j⟫_ℝ ^ 2) := by
    rw [hA, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h5 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (pos y j) (pos w j)) 2
    rw [sq_abs, mul_pow] at h5
    linarith
  have h5 : (N ^ 3 * d) ^ 2 ≤ N ^ 4 * A := by
    rw [h2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [h3]
    linarith
  have h6 : N ^ 2 * d ^ 2 ≤ A := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < N ^ 4)
    calc _ = (N ^ 3 * d) ^ 2 := by ring
      _ ≤ _ := h5
  have h7 : 0 ≤ 4 * N ^ 3 * secondAlong quarticNorm y w := by linarith
  exact nonneg_of_mul_nonneg_right h7 (by positivity)

/-! ## The derivatives of higher order -/

/-- The homogeneous function `(t⁴ + ∑ⱼ |yⱼ|⁴)^{1/4}`. -/
private def quarticCone (p : ℝ × Config q) : ℝ :=
  √√((p.1 ^ 2) ^ 2 + ∑ j, (‖pos p.2 j‖ ^ 2) ^ 2)

private lemma quarticCone_inner_pos {p : ℝ × Config q} (hp : p ≠ 0) :
    0 < (p.1 ^ 2) ^ 2 + ∑ j, (‖pos p.2 j‖ ^ 2) ^ 2 := by
  have h0 : 0 ≤ ∑ j, (‖pos p.2 j‖ ^ 2) ^ 2 := by positivity
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h => hp (Prod.ext h1 h)
    obtain ⟨j, hj⟩ := exists_pos_ne_zero h2
    have h3 := Finset.single_le_sum (f := fun j => (‖pos p.2 j‖ ^ 2) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    have h4 : 0 < (‖pos p.2 j‖ ^ 2) ^ 2 := by
      have := norm_pos_iff.2 hj
      positivity
    have h5 : 0 ≤ (p.1 ^ 2) ^ 2 := by positivity
    linarith
  · positivity

private lemma quarticCone_smul {t : ℝ} (ht : 0 < t) (p : ℝ × Config q) :
    quarticCone (t • p) = t * quarticCone p := by
  have h1 : ((t • p).1 ^ 2) ^ 2 + ∑ j, (‖pos (t • p).2 j‖ ^ 2) ^ 2 =
      (t ^ 2) ^ 2 * ((p.1 ^ 2) ^ 2 + ∑ j, (‖pos p.2 j‖ ^ 2) ^ 2) := by
    rw [mul_add, Finset.mul_sum]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pos_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  rw [quarticCone, h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le, quarticCone]

private lemma quarticCone_one (y : Config q) : quarticCone (1, y) = quarticNorm y := by
  simp [quarticCone, quarticNorm]

private lemma contDiffOn_quarticCone_rpow (d : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Config q => quarticCone p ^ d) {0}ᶜ := by
  intro p hp
  have hp' := quarticCone_inner_pos hp
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Config q =>
      (p.1 ^ 2) ^ 2 + ∑ j, (‖pos p.2 j‖ ^ 2) ^ 2 :=
    ((contDiff_fst.pow 2).pow 2).add (ContDiff.sum fun j _ =>
      (((posL j).contDiff.comp contDiff_snd).norm_sq ℝ).pow 2)
  have h2 := (h1.contDiffAt.sqrt hp'.ne').sqrt (Real.sqrt_pos.2 hp').ne'
  exact (h2.rpow_const_of_ne (Real.sqrt_pos.2 (Real.sqrt_pos.2 hp')).ne').contDiffWithinAt

/-- The derivatives of the powers of `quarticNorm`. -/
lemma exists_quarticNorm_bound (q : ℕ) (d : ℝ) {k : ℕ} (hk : k ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : Config q, ‖iteratedFDeriv ℝ k (fun y => quarticNorm y ^ d) y‖ ≤
      C * quarticNorm y ^ (d - k) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le (contDiffOn_quarticCone_rpow (q := q) d)
    (d := d) (c := fun _ => 0) (fun t ht p _ => by
      rw [quarticCone_smul ht, Real.mul_rpow ht.le (show 0 ≤ quarticCone p from
        Real.sqrt_nonneg _), add_zero]) hk
  obtain ⟨g, hg, hgh⟩ := exists_smooth_extension (contDiffOn_quarticCone_rpow (q := q) d)
    (R := 1 / 2) (by norm_num)
  refine ⟨C * ((1 / 2) ^ (d - k) + (q + 1 : ℝ) ^ (d - k)), by positivity, fun y => ?_⟩
  have hN := quarticNorm_pos y
  have h1 : 1 ≤ ‖((1 : ℝ), y)‖ := (le_of_eq (by simp)).trans (norm_fst_le ((1 : ℝ), y))
  have h2 : (fun y : Config q => quarticNorm y ^ d) = fun y => (fun p => g ((1, 0) + p))
      (ContinuousLinearMap.inr ℝ ℝ (Config q) y) := by
    funext z
    have h3 : 1 ≤ ‖((1 : ℝ), z)‖ := (le_of_eq (by simp)).trans (norm_fst_le ((1 : ℝ), z))
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    rw [hgh _ (by linarith), quarticCone_one]
  have h3 : ‖iteratedFDeriv ℝ k (fun y => quarticNorm y ^ d) y‖ ≤
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Config q => quarticCone p ^ d) (1, y)‖ := by
    rw [h2]
    refine (norm_iteratedFDeriv_comp_le (L := ContinuousLinearMap.inr ℝ ℝ (Config q))
      (fun z => by simp [Prod.norm_def]) (hg.comp (contDiff_const.add contDiff_id)) k y).trans ?_
    change ‖iteratedFDeriv ℝ k (fun p => g ((1, 0) + p)) _‖ ≤ _
    rw [iteratedFDeriv_comp_add_left, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
      zero_add]
    have h4 : g =ᶠ[𝓝 ((1 : ℝ), y)] fun p => quarticCone p ^ d := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show ((1 : ℝ), y) ∈ {p : ℝ × Config q | 1 / 2 < ‖p‖} by
          change 1 / 2 < ‖((1 : ℝ), y)‖
          linarith)] with p hp using hgh p hp
    rw [(h4.iteratedFDeriv ℝ k).self_of_nhds]
  have h0 : ((1 : ℝ), y) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine h3.trans ((h _ h0).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  -- Both lengths are comparable.
  set t := ‖((1 : ℝ), y)‖ / quarticNorm y with ht
  have t1 : 1 / 2 ≤ t := by
    rw [ht, le_div_iff₀ hN]
    have h4 := quarticNorm_le y
    have h5 := norm_snd_le ((1 : ℝ), y)
    linarith
  have t2 : t ≤ q + 1 := by
    rw [ht, div_le_iff₀ hN, Prod.norm_def]
    refine max_le ?_ (norm_le_quarticNorm y)
    have := one_le_quarticNorm y
    simp only [norm_one]
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have t0 : 0 < t := by linarith
  have h4 : ‖((1 : ℝ), y)‖ = t * quarticNorm y := by
    rw [ht]
    field_simp
  rw [h4, Real.mul_rpow t0.le hN.le]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases le_total 0 (d - k) with h5 | h5
  · exact (Real.rpow_le_rpow t0.le t2 h5).trans (le_add_of_nonneg_left (by positivity))
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) t1 h5).trans
      (le_add_of_nonneg_right (by positivity))

end MolecularGround
