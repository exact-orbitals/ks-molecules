module

public import MolecularGround.Analysis.CurveNumbers
public import MolecularGround.Analysis.CurveSplit
public import MolecularGround.Analysis.CurveWeight

/-!
# The weighted equation on the curve and the bound on the gradient

A solution on the curve that decays exponentially can be tested with a weight times its complex
conjugate (`IsCurveSolution.integral_curveForm`). With the weight `e^{2ϱM} (Y + M)` and the rotation
`1 - i C T` this bounds the weighted norm of the gradient by the weighted norm of the solution
(`exists_gradient_bound`).
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {C E Y t l k a r : ℝ} {σ : ℝ → ℝ} {u : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-! ## The weighted equation -/

/-- The product of a weight and a function that decays exponentially. -/
lemma IsSlope.memLp_weight_smul (hσ : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hk : k ≤ 1) (hr : 0 < r) {f : Config n → ℂ}
    (hf : MemLp (fun x => Real.exp (r * ‖x‖) • f x) 2 volume) :
    MemLp (fun x => curveWeight σ l k a x • f x) 2 volume := by
  obtain ⟨K, -, hK⟩ := hσ.exists_curveWeight_le (n := n) hY ha hl hk hr
  have h1 : Continuous fun x : Config n => curveWeight σ l k a x * Real.exp (-(r * ‖x‖)) :=
    (hσ.contDiff_curveWeight hY ha).continuous.mul (by fun_prop)
  have h2 : (fun x => curveWeight σ l k a x • f x) = fun x =>
      (curveWeight σ l k a x * Real.exp (-(r * ‖x‖))) • Real.exp (r * ‖x‖) • f x :=
    funext fun x => by
      rw [smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h2]
  refine hf.of_le_mul (c := K) (h1.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (curveWeight_pos x).le (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact hK x

/-- The product of a weight and a function in `H¹` that decays exponentially. -/
lemma HasH1Gradient.weight_smul (h : HasH1Gradient u g) (hσ : IsSlope C Y σ) (hC : 1 ≤ C)
    (hY : 0 ≤ Y) (ha : 0 ≤ a) (hl : 0 ≤ l) (hk0 : 0 ≤ k) (hk : k ≤ 1) (hr : 0 < r)
    (hu : MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume)
    (hg : ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) :
    HasH1Gradient (fun x => curveWeight σ l k a x • u x)
      fun p x => curveWeight σ l k a x • (g p x + curveRate σ l k a p x • u x) := by
  have h1 := hσ.memLp_weight_smul hY ha hl hk hr hu
  have h2 := hσ.contDiff_curveWeight (n := n) (l := l) (k := k) hY ha
  have h3 : ∀ p x, curveWeight σ l k a x • (g p x + curveRate σ l k a p x • u x) =
      curveWeight σ l k a x • g p x + partialDeriv p (curveWeight σ l k a) x • u x := fun p x => by
    rw [hσ.partialDeriv_curveWeight hY ha, smul_add, smul_smul]
  simp only [h3]
  refine ⟨h1, fun p => (hσ.memLp_weight_smul hY ha hl hk hr (hg p)).add ?_, h.weak_smul h2⟩
  refine h1.of_le_mul (c := (l + k) * C)
    ((contDiff_partialDeriv h2 p).continuous.aestronglyMeasurable.smul
      h.memLp.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [hσ.partialDeriv_curveWeight hY ha, norm_smul, norm_smul, norm_mul, Real.norm_eq_abs
    (curveRate _ _ _ _ _ _)]
  calc _ = |curveRate σ l k a p x| * (‖curveWeight σ l k a x‖ * ‖u x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hσ.abs_curveRate_le hC hY ha hl hk0 p x) (by positivity)

/-- The integrand of the equation for the test function `φ ū`, divided by `φ`. Here `b` is the
logarithmic derivative of `φ`, `v` is the value of `u`, and `w` is the value of its gradient. -/
def curveForm (mol : Molecule) (E : ℝ) (σ : ℝ → ℝ) (t : ℝ) (b : Fin n × Fin 3 → ℝ) (x : Config n)
    (v : ℂ) (w : Fin n × Fin 3 → ℂ) : ℂ :=
  ∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
      ((star (w p) + (b p - curveDrift σ t (x p)) * star v) * w p) +
    (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * ((‖v‖ ^ 2 : ℝ) : ℂ)

/-- **The weighted equation.** -/
lemma IsCurveSolution.integral_curveForm (h : IsCurveSolution mol E σ t u g) (hσ : IsSlope C Y σ)
    (hC : 1 ≤ C) (hY0 : 0 ≤ Y) (hY : ∀ b k, |mol.position b k| ≤ Y) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hl : 0 ≤ l) (hk0 : 0 ≤ k) (hk : k ≤ 1) (hr : 0 < r)
    (hu : MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume)
    (hg : ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) :
    (Integrable fun x => (curveWeight σ l k a x : ℂ) *
      curveForm mol E σ t (fun p => curveRate σ l k a p x) x (u x) fun p => g p x) ∧
    ∫ x, (curveWeight σ l k a x : ℂ) *
      curveForm mol E σ t (fun p => curveRate σ l k a p x) x (u x) (fun p => g p x) = 0 := by
  have h1 := (h.hasH1Gradient.weight_smul hσ hC hY0 ha hl hk0 hk hr hu hg).clm
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  obtain ⟨h2, h3⟩ := h.integral_eq_zero hσ hY ht h1
  refine ⟨h2.congr (.of_forall fun x => ?_),
    (integral_congr_ae (.of_forall fun x => ?_)).trans h3⟩ <;>
  · simp only [curveForm, mul_add, Finset.mul_sum, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.real_smul, map_mul, map_add, Complex.conj_ofReal,
      Complex.star_def, Complex.ofReal_pow, ← Complex.mul_conj']
    refine congrArg₂ _ (Finset.sum_congr rfl fun p _ => ?_) ?_ <;> ring

/-! ## The bound on the gradient -/

lemma IsSlope.curveDrift_le (hσ : IsSlope C Y σ) (ht : 0 ≤ t) (s : ℝ) :
    ‖curveDrift σ t s‖ ≤ t * (C / Y) := by
  have h1 : curveDrift σ t s = -((t * deriv (deriv σ) s : ℝ) * Complex.I) *
      (1 - ((t * deriv σ s : ℝ) : ℂ) * Complex.I)⁻¹ := by
    rw [curveDrift, curveSpeed, div_eq_mul_inv]
    push_cast
    rfl
  rw [h1, norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg ht]
  exact (mul_le_of_le_one_right (by positivity) (norm_inv_one_sub_mul_I_le _)).trans
    (mul_le_mul_of_nonneg_left (hσ.second_le s) ht)

/-- The real part of the rotated integrand. -/
lemma IsSlope.le_re_curveForm (hσ : IsSlope C Y σ) (hY : 0 < Y) (ht : 0 ≤ t) {A B e : ℝ}
    (hA : t * C ≤ A) (hAY : A ≤ Y) {b : Fin n × Fin 3 → ℝ} (hb : ∀ p, |b p| ≤ B) {x : Config n}
    {N R : ℂ} (hV : mol.complexEnergy (fun p => curvePoint σ t (x p)) = e + N + R) (hN : ‖N‖ ≤ 1)
    (hR : 0 ≤ R.re ∧ 0 ≤ R.im) (v : ℂ) (w : Fin n × Fin 3 → ℂ) :
    3 / (8 * (1 + A) ^ 2) * ∑ p, ‖w p‖ ^ 2 ≤
      ((1 - A * Complex.I) * curveForm mol E σ t b x v w).re +
        (Fintype.card (Fin n × Fin 3) * ((1 + A) ^ 4 * (B + 1) ^ 2 / 2) + (1 + A) + |E| + |e|) *
          ‖v‖ ^ 2 := by
  have h1 : ∀ p, 3 / (8 * (1 + A) ^ 2) * ‖w p‖ ^ 2 ≤ ((1 - A * Complex.I) *
      ((2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((star (w p) + (b p - curveDrift σ t (x p)) * star v) * w p))).re +
      (1 + A) ^ 4 * (B + 1) ^ 2 / 2 * ‖v‖ ^ 2 := fun p => by
    have h2 : (2 * curveSpeed σ t (x p) ^ 2)⁻¹ =
        (1 - ((t * deriv σ (x p) : ℝ) : ℂ) * Complex.I)⁻¹ ^ 2 / 2 := by
      rw [curveSpeed, mul_inv, inv_pow]
      push_cast
      ring
    rw [h2]
    refine le_re_kinetic (mul_nonneg ht (hσ.deriv_nonneg _))
      ((mul_le_mul_of_nonneg_left (hσ.deriv_le _) ht).trans hA) ?_ v (w p)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((hσ.curveDrift_le ht _).trans ?_))
    · rw [Complex.norm_real]
      exact hb p
    · rw [mul_div_assoc', div_le_one hY]
      exact hA.trans hAY
  have h2 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => h1 p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Complex.re_sum, ← Finset.mul_sum] at h2
  have hA0 : 0 ≤ A := le_trans (mul_nonneg ht ((hσ.deriv_nonneg 0).trans (hσ.deriv_le 0))) hA
  have h3 : -(|e| + (1 + A) + |E|) * ‖v‖ ^ 2 ≤ ((1 - A * Complex.I) *
      ((mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * ((‖v‖ ^ 2 : ℝ) : ℂ))).re := by
    rw [← mul_assoc, Complex.re_mul_ofReal, hV]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h4 : ((1 - A * Complex.I) * (e + N + R - E)).re =
        e - E + (N.re + A * N.im) + (R.re + A * R.im) := by
      simp [Complex.mul_re]
      ring
    rw [h4]
    have h5 := neg_le_of_abs_le ((Complex.abs_re_le_norm N).trans hN)
    have h6 := neg_le_of_abs_le ((Complex.abs_im_le_norm N).trans hN)
    nlinarith [neg_abs_le e, le_abs_self E, mul_nonneg hA0 hR.2, hR.1,
      mul_le_mul_of_nonneg_left h6 hA0]
  rw [curveForm, mul_add, Complex.add_re]
  linarith

lemma sq_norm_weight_smul (x : Config n) (z : ℂ) :
    ‖curveWeight σ l (1 / 2) a x • z‖ ^ 2 = curveWeight σ (2 * l) 1 a x * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_curveWeight, mul_one_div_cancel two_ne_zero]

lemma IsSlope.integrable_weight_sq (hσ : IsSlope C Y σ) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hr : 0 < r) {f : Config n → ℂ}
    (hf : MemLp (fun x => Real.exp (r * ‖x‖) • f x) 2 volume) :
    Integrable fun x => curveWeight σ (2 * l) 1 a x * ‖f x‖ ^ 2 := by
  have h1 := hσ.memLp_weight_smul (k := 1 / 2) hY ha hl (by norm_num) hr hf
  exact ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1).congr
    (.of_forall fun x => sq_norm_weight_smul x (f x))

/-- The bound on the gradient for one split of the Coulomb energy. -/
lemma IsCurveSolution.gradient_bound (h : IsCurveSolution mol E σ t u g) (hσ : IsSlope C Y σ)
    (hC : 1 ≤ C) (hY0 : 0 < Y) (hY : ∀ b k, |mol.position b k| ≤ Y) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (hr : 0 < r) (hu : MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume)
    (hg : ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) {A B H P : ℝ}
    (hH : IsHardyWeight (mol.nearness : Config n → ℝ) H) (hA : t * C ≤ A) (hAY : A ≤ Y)
    (hB : (2 * l + 1) * C ≤ B) {e : Config n → ℝ} {N R : Config n → ℂ}
    (hV : ∀ x, mol.complexEnergy (fun p => curvePoint σ t (x p)) = e x + N x + R x)
    (he : ∀ x, |e x| ≤ P * mol.nearness x) (hN : ∀ x, ‖N x‖ ≤ 1)
    (hR : ∀ x, 0 ≤ (R x).re ∧ 0 ≤ (R x).im) :
    ∑ p, ∫ x, curveWeight σ (2 * l) 1 Y x * ‖g p x‖ ^ 2 ≤
      4 * (1 + A) ^ 6 * (Fintype.card (Fin n × Fin 3) * ((B + 1) ^ 2 / 2 + B ^ 2) + 1 + |E| +
        4 * P ^ 2 * (H + 1)) * ∫ x, curveWeight σ (2 * l) 1 Y x * ‖u x‖ ^ 2 := by
  have hA0 : 0 ≤ A := le_trans (mul_nonneg ht (by linarith)) hA
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hH0 := hH.nonneg
  set m : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hm
  set s : ℝ := 1 + A with hs
  have hs1 : 1 ≤ s := by linarith
  set φ : Config n → ℝ := curveWeight σ (2 * l) 1 Y with hφ
  set U : ℝ := ∫ x, φ x * ‖u x‖ ^ 2 with hU
  set G : ℝ := ∑ p, ∫ x, φ x * ‖g p x‖ ^ 2 with hG
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => (curveWeight_pos x).le
  have hU0 : 0 ≤ U := integral_nonneg fun x => mul_nonneg (hφ0 x) (by positivity)
  have iu : Integrable fun x => φ x * ‖u x‖ ^ 2 := hσ.integrable_weight_sq hY0.le hY0.le hl hr hu
  have ig : ∀ p, Integrable fun x => φ x * ‖g p x‖ ^ 2 := fun p =>
    hσ.integrable_weight_sq hY0.le hY0.le hl hr (hg p)
  -- Hardy's inequality for the product of the solution and the root of the weight.
  have hw := h.hasH1Gradient.weight_smul (k := 1 / 2) hσ hC hY0.le hY0.le hl (by norm_num)
    (by norm_num) hr hu hg
  obtain ⟨hq1, hq2⟩ := hH.hardy _ _ hw
  have hq3 : ∀ x, ‖mol.nearness x • curveWeight σ l (1 / 2) Y x • u x‖ ^ 2 =
      mol.nearness x ^ 2 * (φ x * ‖u x‖ ^ 2) := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_norm_weight_smul]
  have iq : Integrable fun x => mol.nearness x ^ 2 * (φ x * ‖u x‖ ^ 2) :=
    ((memLp_two_iff_integrable_sq_norm hq1.aestronglyMeasurable).1 hq1).congr (.of_forall hq3)
  have hq : ∫ x, mol.nearness x ^ 2 * (φ x * ‖u x‖ ^ 2) ≤ H * (2 * G + 2 * m * B ^ 2 * U) := by
    rw [← integral_congr_ae (.of_forall hq3)]
    refine hq2.trans (mul_le_mul_of_nonneg_left ?_ hH0)
    have h1 : ∀ p, ∫ x, ‖curveWeight σ l (1 / 2) Y x •
        (g p x + curveRate σ l (1 / 2) Y p x • u x)‖ ^ 2 ≤
        2 * (∫ x, φ x * ‖g p x‖ ^ 2) + 2 * B ^ 2 * U := fun p => by
      rw [hU, ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((ig p).const_mul _) (iu.const_mul _)]
      refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
        (((ig p).const_mul _).add (iu.const_mul _)) (.of_forall fun x => ?_)
      have h2 : |curveRate σ l (1 / 2) Y p x| ≤ B :=
        (hσ.abs_curveRate_le hC hY0.le hY0.le hl (by norm_num) p x).trans (by nlinarith)
      have h3 : ‖g p x + curveRate σ l (1 / 2) Y p x • u x‖ ≤ ‖g p x‖ + B * ‖u x‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      have h4 : ‖g p x + curveRate σ l (1 / 2) Y p x • u x‖ ^ 2 ≤
          2 * ‖g p x‖ ^ 2 + 2 * B ^ 2 * ‖u x‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
        nlinarith [sq_nonneg (‖g p x‖ - B * ‖u x‖)]
      simp only [sq_norm_weight_smul]
      exact (mul_le_mul_of_nonneg_left h4 (hφ0 x)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun p _ => h1 p).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  -- The real part of the rotated equation.
  obtain ⟨i1, h1⟩ := h.integral_curveForm hσ hC hY0.le hY ht hY0.le
    (by linarith : 0 ≤ 2 * l) zero_le_one le_rfl hr hu hg
  have i2 := (i1.const_mul (1 - A * Complex.I)).re
  have h2 : ∫ x, ((1 - A * Complex.I) * ((φ x : ℂ) *
      curveForm mol E σ t (fun p => curveRate σ (2 * l) 1 Y p x) x (u x) fun p => g p x)).re =
      0 := by
    have h3 := integral_re (i1.const_mul (1 - A * Complex.I))
    rw [integral_const_mul, h1, mul_zero] at h3
    exact h3.trans rfl
  set κ : ℝ := (H + 1) * s ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have h3 : ∀ x, 3 / (8 * s ^ 2) * ∑ p, φ x * ‖g p x‖ ^ 2 ≤ ((1 - A * Complex.I) * ((φ x : ℂ) *
      curveForm mol E σ t (fun p => curveRate σ (2 * l) 1 Y p x) x (u x) fun p => g p x)).re +
      ((m * (s ^ 4 * (B + 1) ^ 2 / 2) + s + |E| + 4 * P ^ 2 * κ) * (φ x * ‖u x‖ ^ 2) +
        1 / (16 * κ) * (mol.nearness x ^ 2 * (φ x * ‖u x‖ ^ 2))) := fun x => by
    have h4 := hσ.le_re_curveForm (E := E) hY0 ht hA hAY
      (fun p => (hσ.abs_curveRate_le hC hY0.le hY0.le (by linarith) zero_le_one p x).trans hB)
      (hV x) (hN x) (hR x) (u x) fun p => g p x
    have h5 : |e x| ≤ 1 / (16 * κ) * mol.nearness x ^ 2 + 4 * P ^ 2 * κ := by
      refine (he x).trans ?_
      have h6 : 0 ≤ (mol.nearness x - 8 * κ * P) ^ 2 / (16 * κ) := by positivity
      have h7 : (mol.nearness x - 8 * κ * P) ^ 2 / (16 * κ) =
          1 / (16 * κ) * mol.nearness x ^ 2 + 4 * P ^ 2 * κ - P * mol.nearness x := by
        field_simp
        ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (add_le_add_right h5 _) (sq_nonneg ‖u x‖)) _)) (hφ0 x)
    rw [mul_left_comm, Complex.re_ofReal_mul, ← Finset.mul_sum]
    linarith
  have i3 : Integrable fun x => ∑ p, φ x * ‖g p x‖ ^ 2 := integrable_finsetSum _ fun p _ => ig p
  have i4 := (iu.const_mul (m * (s ^ 4 * (B + 1) ^ 2 / 2) + s + |E| + 4 * P ^ 2 * κ)).add
    (iq.const_mul (1 / (16 * κ)))
  have h4 := (integral_mono (i3.const_mul _) (i2.add i4) h3).trans_eq (integral_add i2 i4)
  have h5 : ∫ x, 3 / (8 * s ^ 2) * ∑ p, φ x * ‖g p x‖ ^ 2 = 3 / (8 * s ^ 2) * G := by
    rw [integral_const_mul, integral_finsetSum _ fun p _ => ig p]
  have h6 : 3 / (8 * s ^ 2) * G ≤ (m * (s ^ 4 * (B + 1) ^ 2 / 2) + s + |E| + 4 * P ^ 2 * κ) * U +
      1 / (16 * κ) * (H * (2 * G + 2 * m * B ^ 2 * U)) := by
    rw [← h5]
    refine (h4.trans_eq (congrArg₂ _ h2 (integral_add (iu.const_mul _) (iq.const_mul _)))).trans ?_
    rw [zero_add, integral_const_mul, integral_const_mul]
    gcongr
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun p _ =>
    integral_nonneg fun x => mul_nonneg (hφ0 x) (by positivity)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h7 : 1 / (16 * κ) * (H * (2 * G + 2 * m * B ^ 2 * U)) ≤
      1 / (8 * s ^ 2) * G + m * B ^ 2 * U := by
    have h8 : 1 / (16 * κ) * (H * (2 * G + 2 * m * B ^ 2 * U)) =
        H / (H + 1) * (1 / (8 * s ^ 2) * G + 1 / (8 * s ^ 2) * (m * B ^ 2 * U)) := by
      rw [hκ]
      field_simp
      ring
    have h9 : 1 / (8 * s ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    have h10 : 0 ≤ m * B ^ 2 * U := by positivity
    rw [h8]
    refine (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))).trans ?_
    exact add_le_add_right (mul_le_of_le_one_left h10 h9) _
  have h8 : m * (s ^ 4 * (B + 1) ^ 2 / 2) + s + |E| + 4 * P ^ 2 * κ + m * B ^ 2 ≤
      s ^ 4 * (m * ((B + 1) ^ 2 / 2 + B ^ 2) + 1 + |E| + 4 * P ^ 2 * (H + 1)) := by
    have h9 : s ≤ s ^ 4 := le_self_pow₀ hs1 (by norm_num)
    have h10 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
    have h11 : 1 ≤ s ^ 4 := hs1.trans h9
    have h12 : |E| ≤ s ^ 4 * |E| := le_mul_of_one_le_left (abs_nonneg E) h11
    have h13 : m * B ^ 2 ≤ s ^ 4 * (m * B ^ 2) := le_mul_of_one_le_left (by positivity) h11
    have h14 : 4 * P ^ 2 * κ ≤ s ^ 4 * (4 * P ^ 2 * (H + 1)) := by
      rw [hκ, ← mul_assoc, mul_comm (s ^ 4)]
      exact mul_le_mul_of_nonneg_left h10 (by positivity)
    linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hU0
  have h10 : 1 / (4 * s ^ 2) * G ≤
      s ^ 4 * (m * ((B + 1) ^ 2 / 2 + B ^ 2) + 1 + |E| + 4 * P ^ 2 * (H + 1)) * U := by
    have h11 : 3 / (8 * s ^ 2) * G = 1 / (4 * s ^ 2) * G + 1 / (8 * s ^ 2) * G := by
      field_simp
      ring
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 4 * s ^ 2)
  calc G = 4 * s ^ 2 * (1 / (4 * s ^ 2) * G) := by field_simp
    _ ≤ _ := h11.trans_eq (by ring)

/-- **The bound on the gradient.** The constant does not depend on the bound of the slope. -/
theorem exists_gradient_bound (mol : Molecule) (n : ℕ) (E : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hC : 1 ≤ C) : ∃ P : ℝ, 1 ≤ P ∧ ∀ T ≥ 0, ∀ Y ≥ P * (1 + T) ^ P, ∀ σ, IsSlope C Y σ →
      ∀ t ∈ Icc 0 T, ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      IsCurveSolution mol E σ t u g → ∀ r > 0,
      MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume →
      (∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) → ∀ l ∈ Icc 0 D,
      ∑ p, ∫ x, curveWeight σ (2 * l) 1 Y x * ‖g p x‖ ^ 2 ≤
        P * (1 + T) ^ P * ∫ x, curveWeight σ (2 * l) 1 Y x * ‖u x‖ ^ 2 := by
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := exists_energy_split mol n hC
  obtain ⟨H, hH⟩ := exists_isHardyWeight_nearness mol n
  have hH0 := hH.nonneg
  set B : ℝ := (2 * D + 1) * C with hB
  set L : ℝ := Fintype.card (Fin n × Fin 3) * ((B + 1) ^ 2 / 2 + B ^ 2) + 1 + |E| +
    4 * Q ^ 2 * (H + 1) with hL
  have hL0 : 0 ≤ L := by positivity
  have hP : 0 ≤ 4 * C ^ 6 * L := by positivity
  refine ⟨Q + C + 6 + 4 * C ^ 6 * L, by linarith, fun T hT Y hY σ hσ t ht u g h r hr hu hg l hl =>
    ?_⟩
  set P : ℝ := Q + C + 6 + 4 * C ^ 6 * L with hPdef
  have hT1 : 1 ≤ 1 + T := by linarith
  have h1 : ∀ a ≥ 0, ∀ b, a ≤ P → b ≤ P → a * (1 + T) ^ b ≤ P * (1 + T) ^ P :=
    fun a ha b haP hbP => mul_le_mul haP (Real.rpow_le_rpow_of_exponent_le hT1 hbP)
      (by positivity) (ha.trans haP)
  have h2 : Q * (1 + T) ^ Q ≤ Y := (h1 Q (by linarith) Q (by linarith) (by linarith)).trans hY
  have h3 : C * (1 + T) ≤ Y := by
    have := h1 C (by linarith) 1 (by linarith) (by linarith)
    rw [Real.rpow_one] at this
    exact this.trans hY
  have hQY : Q ≤ Y := (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hT1 (by linarith))).trans h2
  have hY0 : 0 < Y := by linarith
  obtain ⟨e, N, R, -, -, -, hV, he, hN, hR⟩ := hQ T hT Y h2 σ hσ t ht
  have h4 := h.gradient_bound (A := C * T) (B := B) (P := Q) hσ hC hY0
    (fun b k => (hQ2 b k).trans hQY) ht.1 hl.1 hr hu hg hH
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 (by linarith)) (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith [hl.2]) (by linarith)) hV
    (fun x => (he x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
        split_ifs <;> positivity)) (by linarith)))
    (fun x => (hN x).trans ((div_le_one hY0).2 h2)) hR
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x =>
    mul_nonneg (curveWeight_pos x).le (by positivity)))
  have h5 : (1 + C * T) ^ 6 ≤ C ^ 6 * (1 + T) ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 6
  have h6 := h1 (4 * C ^ 6 * L) hP 6 (by linarith) (by linarith)
  have h7 : (1 + T) ^ (6 : ℝ) = (1 + T) ^ 6 := by exact_mod_cast Real.rpow_natCast (1 + T) 6
  rw [h7] at h6
  calc 4 * (1 + C * T) ^ 6 * L ≤ 4 * (C ^ 6 * (1 + T) ^ 6) * L := by gcongr
    _ = 4 * C ^ 6 * L * (1 + T) ^ 6 := by ring
    _ ≤ _ := h6

end MolecularGround
