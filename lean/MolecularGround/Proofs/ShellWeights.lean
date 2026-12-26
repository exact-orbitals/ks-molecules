module

public import MolecularGround.Analysis.FarPotential
public import MolecularGround.Analysis.ShellForces

/-!
# Weights for the bound on shells

The bound on shells needs weights that are close to `D|x|`, up to a loss of the order `|x|^{1/3}`.
They are almost convex, and the potential of the weighted identity is positive far out, up to errors
that Hardy's inequality controls (`IsShellWeight`). All errors have the same order
`(1 + |x|²)^{-5/6}` (`shellRate`).

The weight is `D' M - A (M + t³)^{1/3}` with the length `M` of `ShellLength`. The length is almost
convex, so its part costs only errors of this order. The second part is a convex function of `M`. It
gains a multiple of `A` of the same order, because the gradient of `M` is not small far out
(`exists_isShellWeight`).
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace Gradient Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {D D' A t : ℝ}

/-- The order `(1 + |x|²)^{-5/6}` of the errors. -/
def shellRate (x : Config n) : ℝ := (1 + ‖x‖ ^ 2) ^ (-(5 / 6) : ℝ)

/-- The bounds of a weight. The constant `C` of the errors does not depend on the gain `G` outside
the ball of radius `B`. Inside the ball there is a further error `K`. -/
structure IsShellWeight (mol : Molecule) (C G B K : ℝ) (F : Config n → ℝ) : Prop where
  tame : ∃ M, IsTameWeight F M
  gradient_le : ∀ x, ∑ i, partialDeriv i F x ^ 2 ≤ C
  hessian_ge : ∀ x w, -(C * shellRate x * ‖w‖ ^ 2) ≤ secondAlong F x w
  potential_ge : ∀ᵐ x, (if B ≤ ‖x‖ then G * shellRate x else -K) -
    C * shellRate x * (1 + mol.nearness x ^ 2) ≤
      weightPotential F x - fderiv ℝ mol.coulombEnergy x (∇ F x)

/-- The root `(M + t³)^{1/3}`. -/
def shellRoot (t : ℝ) (x : Config n) : ℝ := (shellLength x + t ^ 3) ^ (1 / 3 : ℝ)

/-- The weight `D' M - A (M + t³)^{1/3}`. -/
def shellWeight (D' A t : ℝ) (x : Config n) : ℝ := D' * shellLength x + -A * shellRoot t x

/-- The factor of the gradient of `M` in the gradient of the weight. -/
def shellFactor (D' A t : ℝ) (x : Config n) : ℝ := D' - A / (3 * shellRoot t x ^ 2)

lemma shellRoot_base_pos (ht : 0 ≤ t) (x : Config n) : 0 < shellLength x + t ^ 3 :=
  add_pos_of_pos_of_nonneg (shellLength_pos x) (by positivity)

lemma shellRoot_pos (ht : 0 ≤ t) (x : Config n) : 0 < shellRoot t x :=
  Real.rpow_pos_of_pos (shellRoot_base_pos ht x) _

lemma shellRoot_pow_three (ht : 0 ≤ t) (x : Config n) :
    shellRoot t x ^ 3 = shellLength x + t ^ 3 := by
  rw [shellRoot, ← Real.rpow_mul_natCast (shellRoot_base_pos ht x).le]
  norm_num

lemma le_shellRoot (ht : 0 ≤ t) (x : Config n) : t ≤ shellRoot t x := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (shellRoot_pos ht x).le ?_
  rw [shellRoot_pow_three ht]
  linarith [shellLength_pos x]

lemma shellRoot_le (ht : 0 ≤ t) (x : Config n) : shellRoot t x ≤ shellScale x + t := by
  have hs := shellScale_pos x
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [shellRoot_pow_three ht]
  have h1 : (shellScale x + t) ^ 3 = shellScale x ^ 3 + t ^ 3 +
      3 * shellScale x * t * (shellScale x + t) := by ring
  have h2 : 0 ≤ 3 * shellScale x * t * (shellScale x + t) := by positivity
  linarith [shellLength_le x]

lemma shellRoot_le_mul (ht : 0 ≤ t) (x : Config n) : shellRoot t x ≤ (1 + t) * shellScale x := by
  nlinarith [shellRoot_le ht x, one_le_shellScale x]

/-- The derivatives of the weight. -/
lemma hasSecond_shellWeight (ht : 0 ≤ t) (x w : Config n) :
    HasSecond (shellWeight D' A t) x w
      (shellFactor D' A t x * fderiv ℝ shellLength x w)
      (shellFactor D' A t x * secondAlong shellLength x w +
        2 * A / (9 * shellRoot t x ^ 5) * fderiv ℝ shellLength x w ^ 2) := by
  have h0 : HasSecond shellLength x w _ _ := ⟨smooth_shellLength, rfl, rfl⟩
  have h1 := (h0.const_mul D').add (((h0.add (HasSecond.const (t ^ 3))).rpow
    (shellRoot_base_pos ht) (1 / 3)).const_mul (-A))
  have hb := shellRoot_base_pos ht x
  have hv := (shellRoot_pos ht x).ne'
  have h2 : (shellLength x + t ^ 3) ^ (1 / 3 - 1 : ℝ) = (shellRoot t x ^ 2)⁻¹ := by
    rw [shellRoot, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_neg hb.le]
    norm_num
  have h3 : (shellLength x + t ^ 3) ^ (1 / 3 - 1 - 1 : ℝ) = (shellRoot t x ^ 5)⁻¹ := by
    rw [shellRoot, ← Real.rpow_mul_natCast hb.le, ← Real.rpow_neg hb.le]
    norm_num
  refine ⟨h1.smooth, h1.first.trans ?_, h1.second.trans ?_⟩
  · rw [h2, shellFactor]
    field_simp
    ring
  · rw [h2, h3, shellFactor]
    field_simp
    ring

lemma gradient_shellWeight (ht : 0 ≤ t) (x : Config n) :
    ∇ (shellWeight D' A t) x = shellFactor D' A t x • ∇ shellLength x := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left,
    (hasSecond_shellWeight ht x w).first]

lemma shellFactor_mem (hD1 : D / 2 ≤ D') (hD2 : D' ≤ D) (hA : 0 ≤ A) (ht : 1 ≤ t)
    (htA : 4 * A ≤ 3 * D * t) (x : Config n) : shellFactor D' A t x ∈ Set.Icc (D / 4) D := by
  have h1 := le_shellRoot (zero_le_one.trans ht) x
  have hv := shellRoot_pos (zero_le_one.trans ht) x
  have hD : 0 ≤ D := by linarith
  have h2 : t ≤ shellRoot t x ^ 2 := by nlinarith
  have h3 : A / (3 * shellRoot t x ^ 2) ≤ D / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hD]
  have h4 : 0 ≤ A / (3 * shellRoot t x ^ 2) := by positivity
  rw [shellFactor]
  constructor <;> linarith

/-- The order of the root. -/
lemma hasDerivOrder_shellRoot (ht : 0 ≤ t) :
    HasDerivOrder (shellRoot (n := n) t) (shellRoot t) := by
  refine HasDerivOrder.rpow ((hasDerivOrder_shellLength.mono (c := 2) (by norm_num) fun x => ?_).add
    (HasDerivOrder.const (t ^ 3) fun x => ?_)) (shellRoot_base_pos ht) (1 / 3)
  · have := half_le_shellLength x
    have : 0 ≤ t ^ 3 := by positivity
    linarith
  · rw [abs_of_nonneg (by positivity)]
    linarith [shellLength_pos x]

/-- The derivatives of a sum of two multiples. -/
private lemma norm_iteratedFDeriv_comb_le {f g : Config n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c d : ℝ) (k : ℕ) (x : Config n) :
    ‖iteratedFDeriv ℝ k (fun y => c * f y + d * g y) x‖ ≤
      |c| * ‖iteratedFDeriv ℝ k f x‖ + |d| * ‖iteratedFDeriv ℝ k g x‖ := by
  have h1 : iteratedFDeriv ℝ k (fun y => c * f y + d * g y) x =
      iteratedFDeriv ℝ k (fun y => c • f y) x + iteratedFDeriv ℝ k (fun y => d • g y) x :=
    iteratedFDeriv_add_apply ((contDiff_const.mul hf).contDiffAt.of_le (by simp))
      ((contDiff_const.mul hg).contDiffAt.of_le (by simp))
  have h2 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (f := f) (a := c) (x := x)
    (hf.contDiffAt.of_le (by simp))
  have h3 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k) (f := g) (a := d) (x := x)
    (hg.contDiffAt.of_le (by simp))
  rw [h1]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  change ‖iteratedFDeriv ℝ k (c • f) x‖ + ‖iteratedFDeriv ℝ k (d • g) x‖ = _
  rw [h2, h3, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

lemma shellRate_eq (x : Config n) : shellRate x = (shellScale x ^ 5)⁻¹ := by
  rw [shellRate, ← rpow_eq_shellScale]
  norm_num

/-- The size of the weight. -/
lemma shellWeight_bounds (hD : 0 ≤ D') (hD' : D' ≤ D) (hA : 0 ≤ A) (ht : 0 ≤ t) (x : Config n) :
    D' * ‖x‖ - (D * (n / 2) + A * (1 + t)) * (1 + ‖x‖) ^ (1 / 3 : ℝ) ≤ shellWeight D' A t x ∧
      shellWeight D' A t x ≤ D' * (1 + ‖x‖) := by
  have hs := shellScale_pos x
  have h1 := shellScale_pow_three_le x
  have h2 : shellScale x ≤ (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
    have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast_mul hs.le, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h3
  have hv := shellRoot_pos ht x
  rw [shellWeight]
  constructor
  · have h3 := mul_le_mul_of_nonneg_left (le_shellLength x) hD
    have h4 := mul_le_mul_of_nonneg_left (norm_le_shellScale_pow_three x) hD
    have h5 := mul_le_mul_of_nonneg_left (shellRoot_le_mul ht x) hA
    have h6 : D' * (n / 2 * shellScale x) ≤ D * (n / 2 * shellScale x) := by gcongr
    have h7 := mul_le_mul_of_nonneg_left h2 (by have := hD.trans hD'; positivity :
      0 ≤ D * (n / 2) + A * (1 + t))
    nlinarith
  · have h3 := mul_le_mul_of_nonneg_left ((shellLength_le x).trans h1) hD
    have h4 := mul_nonneg hA hv.le
    linarith

lemma norm_gradient_shellWeight_le (ht : 0 ≤ t)
    (hp : ∀ x : Config n, shellFactor D' A t x ∈ Set.Icc (D / 4) D) (x : Config n) :
    ‖∇ (shellWeight D' A t) x‖ ≤ D * (1 + 2 * n) := by
  have hD : 0 ≤ D := by linarith [(hp x).1, (hp x).2]
  have hp0 : 0 ≤ shellFactor D' A t x := by linarith [(hp x).1]
  rw [gradient_shellWeight ht, norm_smul, Real.norm_of_nonneg hp0]
  exact mul_le_mul (hp x).2 (norm_gradient_shellLength_le x) (norm_nonneg _) hD

/-- The weight is tame. -/
lemma exists_isTameWeight_shellWeight (ht : 0 ≤ t)
    (hp : ∀ x : Config n, shellFactor D' A t x ∈ Set.Icc (D / 4) D) :
    ∃ M, IsTameWeight (shellWeight (n := n) D' A t) M := by
  have h1 : HasDerivOrder (fun x : Config n => shellScale x ^ 3) (shellWeight D' A t) := by
    refine (hasDerivOrder_shellLength.const_mul D').add (((hasDerivOrder_shellRoot ht).mono
      (c := 1 + t) (by positivity) fun x => ?_).const_mul (-A))
    refine (shellRoot_le_mul ht x).trans ?_
    have := le_self_pow₀ (one_le_shellScale x) three_ne_zero
    gcongr
  obtain ⟨hs, C, hC, h2⟩ := h1
  have h3 : ∀ x : Config n, ∀ k ≤ 4, 2 ≤ k → ‖iteratedFDeriv ℝ k (shellWeight D' A t) x‖ ≤ C := by
    intro x k hk hk2
    have h0 := shellScale_pos x
    have h4 : orderGain x ^ k ≤ orderGain x ^ 2 := by
      refine pow_le_pow_of_le_one (orderGain_pos x).le ?_ hk2
      rw [orderGain_eq]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_shellScale x))
    have h5 : shellScale x ^ 3 * orderGain x ^ 2 ≤ 1 := by
      rw [orderGain_eq, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (one_le_shellScale x) (by norm_num)
    refine (h2 x k hk).trans ?_
    calc _ ≤ C * shellScale x ^ 3 * orderGain x ^ 2 := by gcongr
      _ = C * (shellScale x ^ 3 * orderGain x ^ 2) := by ring
      _ ≤ C := mul_le_of_le_one_right hC h5
  have hD : 0 ≤ D := by linarith [(hp 0).1, (hp 0).2]
  have h4 : 0 ≤ D * (1 + 2 * (n : ℝ)) := by positivity
  have h5 := isTameOn_of_norm_le hs (s := Set.univ) (B := C + D * (1 + 2 * n)) (by positivity)
    (fun x _ => (norm_gradient_shellWeight_le ht hp x).trans (by linarith))
    (fun x _ => (h3 x 2 (by norm_num) le_rfl).trans (by linarith))
    fun x _ => (h3 x 4 le_rfl (by norm_num)).trans (by linarith)
  exact ⟨_, hs, fun x => h5.gradient_le x trivial, fun i j x => h5.hessian_le i j x trivial,
    fun x => h5.bilaplacian_le x trivial⟩

/-- The second derivatives. The second term is the gain. -/
lemma le_second_shellWeight (ht : 0 ≤ t)
    (hp : ∀ x : Config n, shellFactor D' A t x ∈ Set.Icc (D / 4) D) (x w : Config n) :
    -(16 * n * D * (shellScale x ^ 5)⁻¹ * ‖w‖ ^ 2) +
      2 * A / (9 * shellRoot t x ^ 5) * fderiv ℝ shellLength x w ^ 2 ≤
        secondAlong (shellWeight D' A t) x w := by
  have hs := shellScale_pos x
  have hD : 0 ≤ D := by linarith [(hp x).1, (hp x).2]
  have hp0 : 0 ≤ shellFactor D' A t x := by linarith [(hp x).1]
  rw [(hasSecond_shellWeight ht x w).second]
  refine add_le_add ?_ le_rfl
  have h1 := mul_le_mul_of_nonneg_left (le_second_shellLength x w) hp0
  have h2 := mul_le_mul_of_nonneg_right (hp x).2
    (by positivity : 0 ≤ 16 * n * ‖w‖ ^ 2 / shellScale x ^ 5)
  have h3 : 16 * n * D * (shellScale x ^ 5)⁻¹ * ‖w‖ ^ 2 =
      D * (16 * n * ‖w‖ ^ 2 / shellScale x ^ 5) := by ring
  rw [h3]
  linarith

/-- The gain far out. -/
lemma gain_shellWeight (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hp : ∀ x : Config n, shellFactor D' A t x ∈ Set.Icc (D / 4) D) {x : Config n}
    (h1 : 12 * n + 2 ≤ shellScale x) (h2 : t ≤ shellScale x) :
    A * D ^ 2 / 36864 * (shellScale x ^ 5)⁻¹ ≤ 2 * A / (9 * shellRoot t x ^ 5) *
      fderiv ℝ shellLength x (∇ (shellWeight D' A t) x) ^ 2 := by
  have hs := shellScale_pos x
  have hv := shellRoot_pos ht x
  have hD : 0 ≤ D := by linarith [(hp x).1, (hp x).2]
  have h3 : fderiv ℝ shellLength x (∇ (shellWeight D' A t) x) =
      shellFactor D' A t x * ‖∇ shellLength x‖ ^ 2 := by
    rw [← inner_gradient_left, gradient_shellWeight ht, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have h4 : (D / 4 * (1 / 2) ^ 2) ^ 2 ≤
      (shellFactor D' A t x * ‖∇ shellLength x‖ ^ 2) ^ 2 := by
    have h5 := half_le_norm_gradient_shellLength h1
    have h6 : 0 ≤ shellFactor D' A t x := by linarith [(hp x).1]
    have h7 := (hp x).1
    gcongr
  have h5 : shellRoot t x ≤ 2 * shellScale x := by linarith [shellRoot_le ht x]
  have h6 : 2 * A / (9 * (2 * shellScale x) ^ 5) ≤ 2 * A / (9 * shellRoot t x ^ 5) := by gcongr
  rw [h3]
  refine le_trans (le_of_eq ?_) (mul_le_mul h6 h4 (by positivity) (by positivity))
  field_simp
  ring

/-- The fourth derivatives of the weight. -/
lemma exists_bilaplacian_shellWeight_le (n : ℕ) (hD : 0 ≤ D) : ∃ C ≥ 0, ∀ t ≥ 0, ∃ C' ≥ 0,
    ∀ D' A : ℝ, 0 ≤ D' → D' ≤ D → 0 ≤ A → ∀ x : Config n,
      1 / 4 * |Δ (Δ (shellWeight D' A t)) x| ≤
        C * (shellScale x ^ 5)⁻¹ + A * C' * (shellScale x ^ 7)⁻¹ := by
  obtain ⟨C₁, hC₁, hM⟩ := (hasDerivOrder_shellLength (n := n)).bound
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨1 / 4 * (N * (D * C₁)), by positivity, fun t ht => ?_⟩
  obtain ⟨C₂, hC₂, hv⟩ := (hasDerivOrder_shellRoot (n := n) ht).bound
  refine ⟨1 / 4 * (N * (C₂ * (1 + t))), by positivity, fun D' A hD' hD2 hA x => ?_⟩
  have hs := shellScale_pos x
  have hg4 : orderGain x ^ 4 = (shellScale x ^ 8)⁻¹ := by
    rw [orderGain_eq, inv_pow, ← pow_mul]
  have h2 := norm_iteratedFDeriv_comb_le smooth_shellLength (hasDerivOrder_shellRoot ht).smooth D'
    (-A) 4 x
  have h3 := hM x 4 le_rfl
  have h4 := hv x 4 le_rfl
  rw [hg4] at h3 h4
  have h5 : |D'| * ‖iteratedFDeriv ℝ 4 shellLength x‖ ≤ D * C₁ * (shellScale x ^ 5)⁻¹ := by
    rw [abs_of_nonneg hD']
    refine (mul_le_mul hD2 h3 (norm_nonneg _) hD).trans (le_of_eq ?_)
    field_simp
  have h6 : |-A| * ‖iteratedFDeriv ℝ 4 (shellRoot t) x‖ ≤
      A * (C₂ * (1 + t)) * (shellScale x ^ 7)⁻¹ := by
    rw [abs_neg, abs_of_nonneg hA]
    have h7 : C₂ * shellRoot t x * (shellScale x ^ 8)⁻¹ ≤
        C₂ * ((1 + t) * shellScale x) * (shellScale x ^ 8)⁻¹ := by
      have := shellRoot_le_mul ht x
      gcongr
    refine (mul_le_mul_of_nonneg_left (h4.trans h7) hA).trans (le_of_eq ?_)
    field_simp
  have h7 := (abs_bilaplacian_le_norm (hasSecond_shellWeight (D' := D') (A := A) ht x x).smooth
    x).trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add h5 h6)) hN0)
  refine (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans (le_of_eq ?_)
  ring

/-- The potential of the weight, without the forces. -/
lemma le_weightPotential_shellWeight (ht : 0 ≤ t)
    (hp : ∀ x : Config n, shellFactor D' A t x ∈ Set.Icc (D / 4) D) (x : Config n) {b : ℝ}
    (hb : 1 / 4 * |Δ (Δ (shellWeight D' A t)) x| ≤ b) :
    2 * A / (9 * shellRoot t x ^ 5) *
        fderiv ℝ shellLength x (∇ (shellWeight D' A t) x) ^ 2 -
      16 * n * D * (D * (1 + 2 * n)) ^ 2 * (shellScale x ^ 5)⁻¹ - b ≤
        weightPotential (shellWeight D' A t) x := by
  have hs := shellScale_pos x
  have hD : 0 ≤ D := by linarith [(hp x).1, (hp x).2]
  have h1 := le_second_shellWeight ht hp x (∇ (shellWeight D' A t) x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_shellWeight_le ht hp x) 2
  have h3 : 16 * n * D * (shellScale x ^ 5)⁻¹ * ‖∇ (shellWeight D' A t) x‖ ^ 2 ≤
      16 * n * D * (shellScale x ^ 5)⁻¹ * (D * (1 + 2 * n)) ^ 2 := by gcongr
  have h4 := le_abs_self (Δ (Δ (shellWeight D' A t)) x)
  rw [weightPotential_eq (hasSecond_shellWeight ht x x).smooth]
  linarith

/-- **Weights exist** with every gain `G`, for all rates `D'` close to `D` at once. -/
theorem exists_isShellWeight (mol : Molecule) (n : ℕ) (hD : 0 < D) :
    ∃ C ≥ 0, ∀ G : ℝ, ∃ B K : ℝ, ∀ D' ∈ Set.Ico (D / 2) D, ∃ F : Config n → ℝ,
      IsShellWeight mol C G B K F ∧
        ∀ x, D' * ‖x‖ - K * (1 + ‖x‖) ^ (1 / 3 : ℝ) ≤ F x ∧ F x ≤ D' * (1 + ‖x‖) := by
  obtain ⟨C₀, hC₀, h4⟩ := exists_bilaplacian_shellWeight_le n hD.le
  have hf := mul_nonneg (forceBound_nonneg mol n) hD.le
  set c₁ := (D * (1 + 2 * n : ℝ)) ^ 2 with hc₁
  set c₂ := 16 * n * D with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hc₃0 : 0 ≤ c₂ * c₁ := by positivity
  set c₄ := forceBound mol n * D with hc₄
  refine ⟨c₁ + c₂ + c₂ * c₁ + C₀ + c₄, by positivity, fun G => ?_⟩
  set A := 36864 * (|G| + 1) / D ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set t := 1 + 2 * A / D with ht
  have ht1 : 1 ≤ t := by
    have : 0 ≤ 2 * A / D := by positivity
    linarith
  have ht0 : 0 ≤ t := by linarith
  have htA : 4 * A ≤ 3 * D * t := by
    have : 3 * D * t = 3 * D + 6 * A := by
      rw [ht]
      field_simp
      ring
    linarith
  have hAD : A * D ^ 2 / 36864 = |G| + 1 := by
    rw [hA]
    field_simp
  obtain ⟨C', hC', h4'⟩ := h4 t ht0
  clear_value A t c₁ c₂ c₄
  have hL0 : 0 ≤ A * C' := by positivity
  set L := A * C' with hL
  clear_value L
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨(12 * n + 2 + t + L) ^ 3, L + (D * (n / 2) + A * (1 + t)), fun D' hD' =>
    ⟨shellWeight D' A t, ?_, fun x => ?_⟩⟩
  swap
  · have h1 := shellWeight_bounds (by linarith [hD'.1] : 0 ≤ D') hD'.2.le hA0 ht0 x
    refine ⟨le_trans ?_ h1.1, h1.2⟩
    have h2 : 0 ≤ L * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by positivity
    linarith
  have hD2 := hD'.2.le
  have hp := shellFactor_mem (n := n) hD'.1 hD2 hA0 ht1 htA
  refine ⟨exists_isTameWeight_shellWeight ht0 hp, fun x => ?_, fun x w => ?_, ?_⟩
  · rw [sum_partialDeriv_sq]
    have := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_shellWeight_le ht0 hp x) 2
    linarith
  · have hs := shellScale_pos x
    refine le_trans ?_ (le_second_shellWeight ht0 hp x w)
    rw [shellRate_eq, ← hc₂]
    have hv0 := shellRoot_pos ht0 x
    have h1 : 0 ≤ 2 * A / (9 * shellRoot t x ^ 5) * fderiv ℝ shellLength x w ^ 2 := by positivity
    have h2 : c₂ * ((shellScale x ^ 5)⁻¹ * ‖w‖ ^ 2) ≤
        (c₁ + c₂ + c₂ * c₁ + C₀ + c₄) * ((shellScale x ^ 5)⁻¹ * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  filter_upwards [ae_fderiv_coulombEnergy_shell_le mol (shellWeight D' A t)] with x hx
  have hs := shellScale_pos x
  have hs1 := one_le_shellScale x
  have hW := hx _ D (gradient_shellWeight ht0 x) (by linarith [(hp x).1]) (hp x).2
  have hP := le_weightPotential_shellWeight ht0 hp x
    (h4' D' A (by linarith [hD'.1]) hD2 hA0 x)
  have hv0 := shellRoot_pos ht0 x
  rw [← hc₁, ← hc₂, ← hL] at hP
  rw [← hc₄] at hW
  rw [shellRate_eq]
  set r := (shellScale x ^ 5)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set Q := mol.nearness x ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have h7 : (c₂ * c₁ + C₀) * r + c₄ * r * (1 + Q) ≤
      (c₁ + c₂ + c₂ * c₁ + C₀ + c₄) * r * (1 + Q) := by
    have h5 : 0 ≤ (c₁ + c₂) * r := by positivity
    have h6 : 0 ≤ (c₁ + c₂ + c₂ * c₁ + C₀) * r * Q := by positivity
    linarith
  split_ifs with hB
  · have h9 : 12 * n + 2 + t + L ≤ shellScale x :=
      le_of_pow_le_pow_left₀ three_ne_zero hs.le (hB.trans (norm_le_shellScale_pow_three x))
    have h10 := gain_shellWeight hA0 ht0 hp (x := x) (by linarith) (by linarith)
    have h12 : L * (shellScale x ^ 7)⁻¹ ≤ r := by
      rw [hr, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h13 : (shellScale x ^ 5)⁻¹ * shellScale x ^ 7 = shellScale x ^ 2 := by field_simp
      rw [h13]
      exact (by linarith : L ≤ shellScale x).trans (le_self_pow₀ hs1 two_ne_zero)
    rw [hAD, ← hr] at h10
    have h13 := mul_le_mul_of_nonneg_right (le_abs_self G) hr0.le
    linarith
  · have h9 : 0 ≤ 2 * A / (9 * shellRoot t x ^ 5) *
        fderiv ℝ shellLength x (∇ (shellWeight D' A t) x) ^ 2 := by positivity
    have h10 : L * (shellScale x ^ 7)⁻¹ ≤ L :=
      mul_le_of_le_one_right hL0 (inv_le_one_of_one_le₀ (one_le_pow₀ hs1))
    have h11 : 0 ≤ D * (n / 2) + A * (1 + t) := by positivity
    linarith

end MolecularGround
