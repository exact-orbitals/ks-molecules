module

public import MolecularGround.Analysis.DerivativeOrder
public import MolecularGround.Analysis.Division

/-!
# A length that ignores slow electrons

With `s = (1 + |x|²)^{1/6}` the function `shellLength` is
`s³ - ½ ∑ s |x_j|² / (s⁴ + |x_j|²)`. It is `|x|` up to a loss of the order `|x|^{1/3}`. An electron
nearer to the origin than `|x|^{2/3}` hardly enters. The function is convex up to errors of the
order `s⁻⁵` (`le_second_shellLength`), and its gradient at the electron `j` is a multiple of `x_j`
(`fderiv_shellLength`).
-/

open Filter Topology Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ} {x w : E}
  {a b a' b' : ℝ}

/-- `F` is smooth, and its first two derivatives at `x` along `w` are `a` and `b`. -/
structure HasSecond (F : E → ℝ) (x w : E) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  first : fderiv ℝ F x w = a
  second : secondAlong F x w = b

namespace HasSecond

lemma contDiffAt (h : HasSecond F x w a b) : ContDiffAt ℝ 2 F x :=
  h.smooth.contDiffAt.of_le (by simp)

lemma add (h : HasSecond F x w a b) (h' : HasSecond G x w a' b') :
    HasSecond (fun y => F y + G y) x w (a + a') (b + b') where
  smooth := h.smooth.add h'.smooth
  first := by
    rw [fderiv_fun_add (h.smooth.differentiable (by simp) x) (h'.smooth.differentiable (by simp) x),
      add_apply, h.first, h'.first]
  second := by rw [secondAlong_add h.contDiffAt h'.contDiffAt, h.second, h'.second]

lemma mul (h : HasSecond F x w a b) (h' : HasSecond G x w a' b') :
    HasSecond (fun y => F y * G y) x w (F x * a' + G x * a)
      (F x * b' + 2 * (a * a') + G x * b) where
  smooth := h.smooth.mul h'.smooth
  first := by
    rw [fderiv_fun_mul (h.smooth.differentiable (by simp) x) (h'.smooth.differentiable (by simp) x)]
    simp [h.first, h'.first]
  second := by
    rw [secondAlong_mul h.contDiffAt h'.contDiffAt, h.first, h'.first, h.second, h'.second]

lemma const (c : ℝ) : HasSecond (fun _ : E => c) x w 0 0 where
  smooth := contDiff_const
  first := by simp
  second := secondAlong_const c w

lemma const_mul (h : HasSecond F x w a b) (c : ℝ) :
    HasSecond (fun y => c * F y) x w (c * a) (c * b) := by
  simpa using (const c).mul h

lemma sum {κ : Type*} (s : Finset κ) {F : κ → E → ℝ} {a b : κ → ℝ}
    (h : ∀ i ∈ s, HasSecond (F i) x w (a i) (b i)) :
    HasSecond (fun y => ∑ i ∈ s, F i y) x w (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) (x := x) (w := w) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma comp (h : HasSecond F x w a b) {ψ ψ₁ : ℝ → ℝ} {ψ₂ : ℝ}
    (hs : ContDiff ℝ ∞ fun y => ψ (F y)) (h1 : ∀ᶠ t in 𝓝 (F x), HasDerivAt ψ (ψ₁ t) t)
    (h2 : HasDerivAt ψ₁ ψ₂ (F x)) :
    HasSecond (fun y => ψ (F y)) x w (ψ₁ (F x) * a) (ψ₂ * a ^ 2 + ψ₁ (F x) * b) where
  smooth := hs
  first := by
    change fderiv ℝ (ψ ∘ F) x w = _
    rw [(h1.self_of_nhds.comp_hasFDerivAt x
      (h.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [h.first]
  second := by rw [secondAlong_comp h.contDiffAt h1 h2, h.first, h.second]

lemma pow (h : HasSecond F x w a b) (k : ℕ) :
    HasSecond (fun y => F y ^ (k + 2)) x w ((k + 2) * F x ^ (k + 1) * a)
      ((k + 2) * (k + 1) * F x ^ k * a ^ 2 + (k + 2) * F x ^ (k + 1) * b) := by
  refine h.comp (ψ := fun t => t ^ (k + 2)) (ψ₁ := fun t => (k + 2) * t ^ (k + 1))
    (h.smooth.pow (k + 2)) (Eventually.of_forall fun t => ?_) ?_
  · have := hasDerivAt_pow (k + 2) t
    simpa using this
  · have := (hasDerivAt_pow (k + 1) (F x)).const_mul ((k : ℝ) + 2)
    refine this.congr_deriv ?_
    push_cast
    ring_nf

lemma inv (h : HasSecond F x w a b) (hF : ∀ y, 0 < F y) :
    HasSecond (fun y => (F y)⁻¹) x w (-(F x ^ 2)⁻¹ * a)
      (2 * (F x ^ 3)⁻¹ * a ^ 2 + -(F x ^ 2)⁻¹ * b) := by
  refine h.comp (ψ := fun t => t⁻¹) (ψ₁ := fun t => -(t ^ 2)⁻¹)
    (h.smooth.inv fun y => (hF y).ne') ?_ ?_
  · filter_upwards [lt_mem_nhds (hF x)] with t ht
    exact hasDerivAt_inv ht.ne'
  · have h1 := ((hasDerivAt_pow 2 (F x)).fun_inv (pow_ne_zero 2 (hF x).ne')).neg
    refine h1.congr_deriv ?_
    have := (hF x).ne'
    field_simp
    norm_num
    ring

lemma rpow (h : HasSecond F x w a b) (hF : ∀ y, 0 < F y) (p : ℝ) :
    HasSecond (fun y => F y ^ p) x w (p * F x ^ (p - 1) * a)
      (p * ((p - 1) * F x ^ (p - 1 - 1)) * a ^ 2 + p * F x ^ (p - 1) * b) := by
  refine h.comp (ψ := fun t => t ^ p) (ψ₁ := fun t => p * t ^ (p - 1))
    (h.smooth.rpow_const_of_ne fun y => (hF y).ne') ?_ ?_
  · filter_upwards [lt_mem_nhds (hF x)] with t ht
    exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  · exact (Real.hasDerivAt_rpow_const (Or.inl (hF x).ne')).const_mul p

end HasSecond

lemma hasSecond_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x w : E) :
    HasSecond (fun y : E => ‖y‖ ^ 2) x w (2 * ⟪x, w⟫_ℝ) (2 * ‖w‖ ^ 2) := by
  have h1 : fderiv ℝ (fun y : E => ‖y‖ ^ 2) =
      fun y => ((2 : ℝ) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y := by
    funext y
    rw [(hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv]
    ext z
    simp [two_smul]
  refine ⟨contDiff_norm_sq ℝ, ?_, ?_⟩
  · rw [h1]
    simp
  · rw [secondAlong, h1, ContinuousLinearMap.fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

lemma hasSecond_pos_sq {n : ℕ} (j : Fin n) (x w : Config n) :
    HasSecond (fun y : Config n => ‖pos y j‖ ^ 2) x w (2 * ⟪pos x j, pos w j⟫_ℝ)
      (2 * ‖pos w j‖ ^ 2) := by
  have h := hasSecond_norm_sq (pos x j) (pos w j)
  refine ⟨h.smooth.comp (posL j).contDiff, ?_, ?_⟩
  · have h1 := (h.smooth.differentiable (by simp) (pos x j)).hasFDerivAt.comp x
      (posL j).hasFDerivAt
    rw [← h.first]
    exact DFunLike.congr_fun h1.fderiv w
  · rw [← h.second]
    exact secondAlong_comp_clm (posL j) h.contDiffAt w

end Rules

variable {n : ℕ}

/-- The scale `(1 + |x|²)^{1/6}`. -/
def shellScale (x : Config n) : ℝ := (1 + ‖x‖ ^ 2) ^ (1 / 6 : ℝ)

lemma one_add_sq_pos (x : Config n) : 0 < 1 + ‖x‖ ^ 2 := by positivity

lemma shellScale_pos (x : Config n) : 0 < shellScale x := Real.rpow_pos_of_pos (one_add_sq_pos x) _

lemma one_le_shellScale (x : Config n) : 1 ≤ shellScale x :=
  Real.one_le_rpow (by nlinarith [norm_nonneg x]) (by norm_num)

lemma shellScale_pow_six (x : Config n) : shellScale x ^ 6 = 1 + ‖x‖ ^ 2 := by
  rw [shellScale, ← Real.rpow_mul_natCast (one_add_sq_pos x).le]
  norm_num

lemma norm_le_shellScale_pow_three (x : Config n) : ‖x‖ ≤ shellScale x ^ 3 := by
  have := shellScale_pos x
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, shellScale_pow_six]
  linarith

lemma shellScale_pow_three_le (x : Config n) : shellScale x ^ 3 ≤ 1 + ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pow_mul, shellScale_pow_six]
  nlinarith [norm_nonneg x]

lemma rpow_eq_shellScale (x : Config n) (k : ℕ) :
    (1 + ‖x‖ ^ 2) ^ (-(k / 6) : ℝ) = (shellScale x ^ k)⁻¹ := by
  rw [Real.rpow_neg (one_add_sq_pos x).le, shellScale,
    ← Real.rpow_mul_natCast (one_add_sq_pos x).le]
  congr 2
  ring

/-- The number `s⁴ + |x_j|²`. -/
def shellBase (j : Fin n) (x : Config n) : ℝ := shellScale x ^ 4 + ‖pos x j‖ ^ 2

lemma shellBase_pos (j : Fin n) (x : Config n) : 0 < shellBase j x := by
  have := shellScale_pos x
  unfold shellBase
  positivity

lemma scale_le_shellBase (j : Fin n) (x : Config n) : shellScale x ^ 4 ≤ shellBase j x := by
  rw [shellBase]
  nlinarith [sq_nonneg ‖pos x j‖]

/-- The share `1 - s⁸ / (s⁴ + |x_j|²)²` of the electron `j`. -/
def shellShare (j : Fin n) (x : Config n) : ℝ := 1 - shellScale x ^ 8 * (shellBase j x ^ 2)⁻¹

lemma shellShare_eq (j : Fin n) (x : Config n) : shellShare j x =
    ‖pos x j‖ ^ 2 * (‖pos x j‖ ^ 2 + 2 * shellScale x ^ 4) * (shellBase j x ^ 2)⁻¹ := by
  have h9 := (shellBase_pos j x).ne'
  rw [shellShare]
  field_simp
  rw [shellBase]
  ring

lemma shellShare_nonneg (j : Fin n) (x : Config n) : 0 ≤ shellShare j x := by
  have := shellScale_pos x
  rw [shellShare_eq]
  positivity

lemma shellShare_le_one (j : Fin n) (x : Config n) : shellShare j x ≤ 1 := by
  have : 0 ≤ shellScale x ^ 8 * (shellBase j x ^ 2)⁻¹ := by
    have := shellScale_pos x
    positivity
  rw [shellShare]
  linarith

/-- The length `s³ - ½ ∑ s |x_j|² / (s⁴ + |x_j|²)`. -/
def shellLength (x : Config n) : ℝ :=
  shellScale x ^ 3 + -(n / 2) * shellScale x +
    1 / 2 * ∑ j, shellScale x ^ 5 * (shellBase j x)⁻¹

lemma shellLength_eq (x : Config n) : shellLength x = shellScale x ^ 3 -
    1 / 2 * ∑ j, shellScale x * ‖pos x j‖ ^ 2 * (shellBase j x)⁻¹ := by
  have h1 : ∀ j, shellScale x ^ 5 * (shellBase j x)⁻¹ =
      shellScale x - shellScale x * ‖pos x j‖ ^ 2 * (shellBase j x)⁻¹ := fun j => by
    have h2 := (shellBase_pos j x).ne'
    field_simp
    rw [shellBase]
    ring
  simp only [shellLength, h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The derivatives of the scale. -/
lemma hasSecond_shellScale (x w : Config n) :
    HasSecond shellScale x w (⟪x, w⟫_ℝ / (3 * shellScale x ^ 5))
      (‖w‖ ^ 2 / (3 * shellScale x ^ 5) - 5 * ⟪x, w⟫_ℝ ^ 2 / (9 * shellScale x ^ 11)) := by
  have h1 := (((HasSecond.const (x := x) (w := w) 1).add (hasSecond_norm_sq x w))).rpow
    (fun y => one_add_sq_pos y) (1 / 6)
  have h2 := rpow_eq_shellScale x 5
  have h3 := rpow_eq_shellScale x 11
  norm_num at h1 h2 h3
  rw [h2, h3] at h1
  have := (shellScale_pos x).ne'
  refine ⟨h1.smooth, h1.first.trans ?_, h1.second.trans ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- The derivatives of the length, before any simplification. -/
lemma hasSecond_shellLength (x w : Config n) {s σ τ : ℝ} (hs : shellScale x = s)
    (hσ : ⟪x, w⟫_ℝ / (3 * s ^ 5) = σ)
    (hτ : ‖w‖ ^ 2 / (3 * s ^ 5) - 5 * ⟪x, w⟫_ℝ ^ 2 / (9 * s ^ 11) = τ) :
    HasSecond shellLength x w
      (3 * s ^ 2 * σ - n / 2 * σ + ∑ j, (5 / 2 * s ^ 4 * σ * (shellBase j x)⁻¹ -
        1 / 2 * s ^ 5 * (4 * s ^ 3 * σ + 2 * ⟪pos x j, pos w j⟫_ℝ) * (shellBase j x ^ 2)⁻¹))
      (6 * s * σ ^ 2 + 3 * s ^ 2 * τ - n / 2 * τ +
        ∑ j, 1 / 2 * ((20 * s ^ 3 * σ ^ 2 + 5 * s ^ 4 * τ) * (shellBase j x)⁻¹ -
          10 * s ^ 4 * σ * (4 * s ^ 3 * σ + 2 * ⟪pos x j, pos w j⟫_ℝ) * (shellBase j x ^ 2)⁻¹ +
          s ^ 5 * (2 * (4 * s ^ 3 * σ + 2 * ⟪pos x j, pos w j⟫_ℝ) ^ 2 * (shellBase j x ^ 3)⁻¹ -
            (12 * s ^ 2 * σ ^ 2 + 4 * s ^ 3 * τ + 2 * ‖pos w j‖ ^ 2) *
              (shellBase j x ^ 2)⁻¹))) := by
  have h0 := hasSecond_shellScale x w
  rw [hs, hσ, hτ] at h0
  have hT : ∀ j, HasSecond (shellBase j) x w _ _ := fun j =>
    (h0.pow 2).add (hasSecond_pos_sq j x w)
  have h1 := ((h0.pow 1).add (h0.const_mul (-(n / 2)))).add
    ((HasSecond.sum Finset.univ fun j _ =>
      (h0.pow 3).mul ((hT j).inv (shellBase_pos j))).const_mul (1 / 2))
  refine ⟨h1.smooth, h1.first.trans ?_, h1.second.trans ?_⟩ <;>
    rw [hs, Finset.mul_sum] <;> simp only [Nat.cast_ofNat, Nat.cast_one]
  · refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ => by ring)
  · refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ => by ring)

/-- The bound of one term of the second derivative. -/
private lemma second_term_ge {s σ τ q T e v : ℝ} (hs : 1 ≤ s) (hT : s ^ 4 ≤ T) (hq : 0 ≤ q)
    (hσ : s ^ 4 * σ ^ 2 ≤ q) (hτ : s ^ 5 * |τ| ≤ q) :
    -(s ^ 5 * v * (T ^ 2)⁻¹) - 15 * q / s ^ 5 ≤
      1 / 2 * ((20 * s ^ 3 * σ ^ 2 + 5 * s ^ 4 * τ) * T⁻¹ -
        10 * s ^ 4 * σ * (4 * s ^ 3 * σ + 2 * e) * (T ^ 2)⁻¹ +
        s ^ 5 * (2 * (4 * s ^ 3 * σ + 2 * e) ^ 2 * (T ^ 3)⁻¹ -
          (12 * s ^ 2 * σ ^ 2 + 4 * s ^ 3 * τ + 2 * v) * (T ^ 2)⁻¹)) := by
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := (pow_pos hs0 4).trans_le hT
  set y := s ^ 4 / T with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hT0).2 hT
  have h1 : 0 ≤ 1 / 2 * (2 * s ^ 5 / T ^ 3 *
      ((4 * s ^ 3 * σ + 2 * e) - 5 / 2 * T * σ / s) ^ 2) := by positivity
  have h2 : 0 ≤ 15 / 4 * s ^ 3 * σ ^ 2 / T := by positivity
  have h3 : 5 / 2 * s ^ 4 * τ * T⁻¹ = 5 / 2 * (y * τ) := by
    rw [hy]
    field_simp
  have h4 : 2 * s ^ 8 * τ * (T ^ 2)⁻¹ = 2 * (y ^ 2 * τ) := by
    rw [hy]
    field_simp
  have h5 : 6 * s ^ 7 * σ ^ 2 * (T ^ 2)⁻¹ = 6 * (y ^ 2 * (s ^ 4 * σ ^ 2 / s ^ 5)) := by
    rw [hy]
    field_simp
  have hq5 : 0 ≤ q / s ^ 5 := by positivity
  have h6 : |τ| ≤ q / s ^ 5 := (le_div_iff₀ (by positivity)).2 (by linarith)
  have h7 : s ^ 4 * σ ^ 2 / s ^ 5 ≤ q / s ^ 5 := by gcongr
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
  have h8 : |y * τ| ≤ q / s ^ 5 := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy1).trans h6
  have h9 : |y ^ 2 * τ| ≤ q / s ^ 5 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy2).trans h6
  have h10 : y ^ 2 * (s ^ 4 * σ ^ 2 / s ^ 5) ≤ q / s ^ 5 :=
    (mul_le_of_le_one_left (by positivity) hy2).trans h7
  have h11 : 1 / 2 * ((20 * s ^ 3 * σ ^ 2 + 5 * s ^ 4 * τ) * T⁻¹ -
        10 * s ^ 4 * σ * (4 * s ^ 3 * σ + 2 * e) * (T ^ 2)⁻¹ +
        s ^ 5 * (2 * (4 * s ^ 3 * σ + 2 * e) ^ 2 * (T ^ 3)⁻¹ -
          (12 * s ^ 2 * σ ^ 2 + 4 * s ^ 3 * τ + 2 * v) * (T ^ 2)⁻¹)) =
      1 / 2 * (2 * s ^ 5 / T ^ 3 * ((4 * s ^ 3 * σ + 2 * e) - 5 / 2 * T * σ / s) ^ 2) +
        15 / 4 * s ^ 3 * σ ^ 2 / T + 5 / 2 * s ^ 4 * τ * T⁻¹ - 2 * s ^ 8 * τ * (T ^ 2)⁻¹ -
        6 * s ^ 7 * σ ^ 2 * (T ^ 2)⁻¹ - s ^ 5 * v * (T ^ 2)⁻¹ := by
    field_simp
    ring
  rw [h11, h3, h4, h5, mul_div_assoc]
  linarith [neg_abs_le (y * τ), le_abs_self (y ^ 2 * τ)]

/-- **The length is almost convex.** -/
lemma le_second_shellLength (x w : Config n) :
    -(16 * n * ‖w‖ ^ 2 / shellScale x ^ 5) ≤ secondAlong shellLength x w := by
  set s := shellScale x with hs
  have hs1 : 1 ≤ s := one_le_shellScale x
  have hs0 : 0 < s := by linarith
  set p := ⟪x, w⟫_ℝ with hp
  set q := ‖w‖ ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have h6 : s ^ 6 = 1 + ‖x‖ ^ 2 := shellScale_pow_six x
  have hpq : p ^ 2 ≤ s ^ 6 * q := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x w) 2
    rw [sq_abs, mul_pow] at h1
    rw [h6]
    nlinarith
  rw [(hasSecond_shellLength x w hs.symm rfl rfl).second]
  set σ := p / (3 * s ^ 5) with hσ
  set τ := q / (3 * s ^ 5) - 5 * p ^ 2 / (9 * s ^ 11) with hτ
  have h1 : s ^ 4 * σ ^ 2 ≤ q := by
    have h2 : s ^ 4 * σ ^ 2 = p ^ 2 / (9 * s ^ 6) := by
      rw [hσ]
      field_simp
      norm_num
    rw [h2, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hq0 (pow_pos hs0 6).le]
  have h2 : 5 * p ^ 2 / (9 * s ^ 11) ≤ 5 / 9 * (q / s ^ 5) := by
    rw [div_le_iff₀ (by positivity)]
    have : 5 / 9 * (q / s ^ 5) * (9 * s ^ 11) = 5 * (s ^ 6 * q) := by
      field_simp
    linarith
  have h3 : 0 ≤ 5 * p ^ 2 / (9 * s ^ 11) := by positivity
  have h4 : q / (3 * s ^ 5) = 1 / 3 * (q / s ^ 5) := by field_simp
  have hq5 : 0 ≤ q / s ^ 5 := by positivity
  have h5 : |τ| ≤ q / s ^ 5 := by
    rw [abs_le, hτ, h4]
    constructor <;> linarith
  have h7 : s ^ 5 * |τ| ≤ q := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 h5
  have h8 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    second_term_ge (e := ⟪pos x j, pos w j⟫_ℝ) (v := ‖pos w j‖ ^ 2) hs1
      (scale_le_shellBase j x) hq0 h1 h7
  -- The main terms.
  have h9 : p ^ 2 ≤ (∑ j, (‖pos x j‖ ^ 2 + s ^ 4 / 2)) * ∑ j, shellShare j x * ‖pos w j‖ ^ 2 := by
    rw [hp, inner_eq_sum_pos]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => by positivity)
      (fun j _ => mul_nonneg (shellShare_nonneg j x) (sq_nonneg _)) fun j _ => ?_
    have h10 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (pos x j) (pos w j)) 2
    rw [sq_abs, mul_pow] at h10
    refine h10.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h11 := shellBase_pos j x
    rw [shellShare_eq, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity), shellBase,
      ← hs]
    set r := ‖pos x j‖ ^ 2 with hr
    have hr0 : 0 ≤ r := sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hr0 hr0) (pow_pos hs0 4).le]
  set Q := ∑ j, shellShare j x * ‖pos w j‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg (shellShare_nonneg j x) (sq_nonneg _)
  have hQq : Q ≤ q := by
    rw [hq, ← sum_norm_pos_sq w]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (shellShare_le_one j x)
  have h10 : ∑ j, (‖pos x j‖ ^ 2 + s ^ 4 / 2) = s ^ 6 - 1 + n * (s ^ 4 / 2) := by
    rw [Finset.sum_add_distrib, sum_norm_pos_sq, h6]
    simp
  have h11 : ∑ j, -(s ^ 5 * ‖pos w j‖ ^ 2 * (shellBase j x ^ 2)⁻¹) = (Q - q) / s ^ 3 := by
    rw [hQ, hq, ← sum_norm_pos_sq w, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shellShare, ← hs]
    field_simp
    ring
  have h12 : 6 * s * σ ^ 2 + 3 * s ^ 2 * τ = q / s ^ 3 - p ^ 2 / s ^ 9 := by
    rw [hσ, hτ]
    field_simp
    ring
  have h13 : p ^ 2 / s ^ 9 ≤ Q / s ^ 3 + n / 2 * (q / s ^ 5) := by
    rw [div_le_iff₀ (by positivity)]
    have h14 : (Q / s ^ 3 + n / 2 * (q / s ^ 5)) * s ^ 9 = s ^ 6 * Q + n * (s ^ 4 / 2) * q := by
      field_simp
    rw [h14]
    refine h9.trans ?_
    rw [h10]
    have h15 : (n : ℝ) * (s ^ 4 / 2) * Q ≤ n * (s ^ 4 / 2) * q := by gcongr
    nlinarith
  have h14 : (n : ℝ) / 2 * τ ≤ n / 2 * (q / s ^ 5) := by
    gcongr
    exact (le_abs_self _).trans h5
  rw [Finset.sum_sub_distrib, h11, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_div] at h8
  rw [h12]
  have h15 : 16 * n * q / s ^ 5 = 16 * (n * (q / s ^ 5)) := by ring
  have h16 : (n : ℝ) * (15 * q / s ^ 5) = 15 * (n * (q / s ^ 5)) := by ring
  rw [h15]
  rw [h16] at h8
  linarith

/-! ## The gradient -/

/-- The part of the gradient that is the same for all electrons. -/
def shellDrift (x : Config n) : ℝ := -(n / (6 * shellScale x ^ 5)) +
  ∑ j, (5 / 6 * (shellScale x * shellBase j x)⁻¹ -
    2 / 3 * (shellScale x ^ 3 * (shellBase j x ^ 2)⁻¹))

/-- The factor of `x_j` in the gradient. -/
def shellSlope (j : Fin n) (x : Config n) : ℝ := shellShare j x / shellScale x ^ 3 + shellDrift x

lemma abs_shellDrift_le (x : Config n) : |shellDrift x| ≤ 2 * n / shellScale x ^ 5 := by
  have hs := shellScale_pos x
  rw [shellDrift]
  set s := shellScale x
  have h1 : ∀ j, |5 / 6 * (s * shellBase j x)⁻¹ - 2 / 3 * (s ^ 3 * (shellBase j x ^ 2)⁻¹)| ≤
      3 / 2 * (s ^ 5)⁻¹ := by
    intro j
    have hT := scale_le_shellBase j x
    have h2 : (s * shellBase j x)⁻¹ ≤ (s ^ 5)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      calc s ^ 5 = s * s ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hT hs.le
    have h3 : s ^ 3 * (shellBase j x ^ 2)⁻¹ ≤ (s ^ 5)⁻¹ := by
      have h4 : (s ^ 5)⁻¹ = s ^ 3 * ((s ^ 4) ^ 2)⁻¹ := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hT 2)) (by positivity)
    have h5 : 0 ≤ (s * shellBase j x)⁻¹ := (inv_pos.2 (mul_pos hs (shellBase_pos j x))).le
    have h6 : 0 ≤ s ^ 3 * (shellBase j x ^ 2)⁻¹ := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    h1 j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : |-((n : ℝ) / (6 * s ^ 5))| = n / 6 * (s ^ 5)⁻¹ := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    field_simp
  refine (abs_add_le _ _).trans ?_
  rw [h3]
  have h4 : 0 ≤ (n : ℝ) * (s ^ 5)⁻¹ := by positivity
  have h5 : 2 * (n : ℝ) / s ^ 5 = 2 * (n * (s ^ 5)⁻¹) := by ring
  rw [h5]
  linarith

/-- The share is small near the origin. -/
lemma shellShare_mul_le (j : Fin n) (x : Config n) :
    shellShare j x * ‖pos x j‖ ≤ ‖pos x j‖ ^ 2 / shellScale x ^ 2 := by
  have hs := shellScale_pos x
  have hT := shellBase_pos j x
  rw [shellShare_eq, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
    (by positivity), shellBase]
  set s := shellScale x
  set r := ‖pos x j‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have h1 : (r ^ 2 + 2 * s ^ 4) * r * s ^ 2 ≤ (s ^ 4 + r ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (s ^ 2 - r)) (by positivity : 0 ≤ s ^ 4 + r ^ 2),
      mul_nonneg hr0 (pow_pos hs 6).le, mul_nonneg (pow_nonneg hr0 3) (sq_nonneg s)]
  calc _ = r ^ 2 * ((r ^ 2 + 2 * s ^ 4) * r * s ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)

/-- An electron farther out has a larger share. -/
lemma shellShare_mono {j k : Fin n} {x : Config n} (h : ‖pos x j‖ ≤ ‖pos x k‖) :
    shellShare j x ≤ shellShare k x := by
  have hs := shellScale_pos x
  have hT := shellBase_pos j x
  have h1 : shellBase j x ≤ shellBase k x := by
    rw [shellBase, shellBase]
    gcongr
  rw [shellShare, shellShare]
  gcongr

/-- **The gradient of the length.** -/
lemma fderiv_shellLength (x w : Config n) :
    fderiv ℝ shellLength x w = ∑ j, shellSlope j x * ⟪pos x j, pos w j⟫_ℝ := by
  have hs := (shellScale_pos x).ne'
  have h1 : ∑ j, shellSlope j x * ⟪pos x j, pos w j⟫_ℝ =
      ⟪x, w⟫_ℝ * ((shellScale x ^ 3)⁻¹ + shellDrift x) -
        ∑ j, shellScale x ^ 5 * ⟪pos x j, pos w j⟫_ℝ * (shellBase j x ^ 2)⁻¹ := by
    rw [inner_eq_sum_pos, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shellSlope, shellShare]
    field_simp
    ring
  rw [(hasSecond_shellLength x w rfl rfl rfl).first, h1, shellDrift, mul_add, mul_add,
    Finset.mul_sum, add_sub_assoc, add_sub_assoc, ← Finset.sum_sub_distrib, ← add_assoc]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · field_simp
    ring
  · have := (shellBase_pos j x).ne'
    field_simp
    ring

/-! ## Bounds of the length -/

lemma shellLength_le (x : Config n) : shellLength x ≤ shellScale x ^ 3 := by
  have hs := shellScale_pos x
  rw [shellLength_eq]
  have : 0 ≤ ∑ j, shellScale x * ‖pos x j‖ ^ 2 * (shellBase j x)⁻¹ :=
    Finset.sum_nonneg fun j _ => by
      have := shellBase_pos j x
      positivity
  linarith

lemma le_shellLength (x : Config n) :
    shellScale x ^ 3 - n / 2 * shellScale x ≤ shellLength x := by
  have hs := shellScale_pos x
  rw [shellLength]
  have : 0 ≤ ∑ j, shellScale x ^ 5 * (shellBase j x)⁻¹ :=
    Finset.sum_nonneg fun j _ => by
      have := shellBase_pos j x
      positivity
  linarith

lemma half_le_shellLength (x : Config n) : shellScale x ^ 3 / 2 ≤ shellLength x := by
  have hs := shellScale_pos x
  rw [shellLength_eq]
  have h1 : ∑ j, shellScale x * ‖pos x j‖ ^ 2 * (shellBase j x)⁻¹ ≤
      ∑ j, shellScale x * ‖pos x j‖ ^ 2 * (shellScale x ^ 4)⁻¹ :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (scale_le_shellBase j x)) (by positivity)
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_norm_pos_sq] at h1
  have h2 : shellScale x * ‖x‖ ^ 2 * (shellScale x ^ 4)⁻¹ ≤ shellScale x ^ 3 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := shellScale_pow_six x
    calc _ ≤ shellScale x * shellScale x ^ 6 := by gcongr; linarith
      _ = _ := by ring
  linarith

lemma shellLength_pos (x : Config n) : 0 < shellLength x :=
  (by have := shellScale_pos x; positivity : 0 < shellScale x ^ 3 / 2).trans_le
    (half_le_shellLength x)

/-! ## The order of the length -/

lemma orderGain_eq (x : Config n) : orderGain x = (shellScale x ^ 2)⁻¹ := by
  rw [← rpow_eq_shellScale, orderGain]
  norm_num

lemma hasDerivOrder_shellScale : HasDerivOrder (shellScale (n := n)) shellScale :=
  HasDerivOrder.one_add_sq.rpow one_add_sq_pos (1 / 6)

lemma hasDerivOrder_shellScale_pow (k : ℕ) :
    HasDerivOrder (fun x : Config n => shellScale x ^ k) fun x => shellScale x ^ k := by
  induction k with
  | zero => simpa using HasDerivOrder.const (ι := Fin n × Fin 3) (m := fun _ => 1) 1 (by simp)
  | succ k ih => simpa only [pow_succ] using ih.mul hasDerivOrder_shellScale

lemma hasDerivOrder_shellBase (j : Fin n) : HasDerivOrder (shellBase j) (shellBase j) := by
  have h1 : HasDerivOrder (shellBase j) fun x : Config n => ∑ a, x (j, a) ^ 2 := by
    refine HasDerivOrder.sum_sq Finset.univ (fun a => (j, a)) (fun x => (shellBase_pos j x).le)
      (fun a _ x => ?_) fun x => ?_
    · have h2 : ‖pos x j‖ ^ 2 = ∑ a, x (j, a) ^ 2 := by simp [EuclideanSpace.norm_sq_eq, pos]
      have h3 := Finset.single_le_sum (f := fun a => x (j, a) ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a)
      have h4 := pow_pos (shellScale_pos x) 4
      rw [shellBase]
      linarith
    · have hs := shellScale_pos x
      rw [orderGain_eq, inv_pow, ← pow_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        one_mul]
      exact scale_le_shellBase j x
  have h2 : (fun x : Config n => ∑ a, x (j, a) ^ 2) = fun x => ‖pos x j‖ ^ 2 := by
    funext x
    simp [EuclideanSpace.norm_sq_eq, pos]
  rw [h2] at h1
  exact ((hasDerivOrder_shellScale_pow 4).mono zero_le_one fun x => by
    rw [one_mul]
    exact scale_le_shellBase j x).add h1

/-- **The order of the length** is `s³`. -/
lemma hasDerivOrder_shellLength :
    HasDerivOrder (fun x : Config n => shellScale x ^ 3) shellLength := by
  have h0 : ∀ x : Config n, shellScale x ≤ shellScale x ^ 3 := fun x =>
    le_self_pow₀ (one_le_shellScale x) (by norm_num)
  have h1 : HasDerivOrder (fun x : Config n => shellScale x ^ 3) fun x => -(n / 2) * shellScale x :=
    (hasDerivOrder_shellScale.mono zero_le_one fun x => by simpa using h0 x).const_mul _
  refine ((hasDerivOrder_shellScale_pow 3).add h1).add ((HasDerivOrder.sum _ (fun x => by
    have := shellScale_pos x
    positivity) fun j _ => ?_).const_mul _)
  have h2 := (hasDerivOrder_shellBase j).rpow (shellBase_pos j) (-1)
  simp only [Real.rpow_neg_one] at h2
  refine ((hasDerivOrder_shellScale_pow 5).mul h2).mono zero_le_one fun x => ?_
  have hs := shellScale_pos x
  have h3 := inv_anti₀ (by positivity) (scale_le_shellBase j x)
  rw [one_mul]
  calc _ ≤ shellScale x ^ 5 * (shellScale x ^ 4)⁻¹ := by gcongr
    _ = shellScale x := by field_simp
    _ ≤ _ := h0 x

end MolecularGround
