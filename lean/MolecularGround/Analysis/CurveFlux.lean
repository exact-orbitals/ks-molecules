module

public import MolecularGround.Analysis.CurveGradient

/-!
# The transport of the weighted norm along the curve

The velocity `V_p = -iσ(x_p) / (1 - i t σ'(x_p))` is not bounded by a constant that is the same for
all slopes. The imaginary part of the weighted equation contains the same large term as the
transport, so only terms with bounded coefficients remain at every point
(`IsSlope.re_transport_curve_le`). One of them is a derivative of the square of the weighted
solution. Integration by parts and the bound on the gradient give `exists_transport_bound`.
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {C E Y t T l a r : ℝ} {σ : ℝ → ℝ} {u : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-- The velocity `-iσ(s) / (1 - i t σ'(s))` of the points of the curve in the coordinate `s`. -/
def curveVelocity (σ : ℝ → ℝ) (t s : ℝ) : ℂ := -(σ s * Complex.I) / curveSpeed σ t s

/-- The real part of the velocity. -/
def curveFlux (σ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  σ s * (t * deriv σ s) / (1 + (t * deriv σ s) ^ 2)

lemma curveSpeed_eq (σ : ℝ → ℝ) (t s : ℝ) :
    curveSpeed σ t s = 1 - ((t * deriv σ s : ℝ) : ℂ) * Complex.I := by
  rw [curveSpeed]
  push_cast
  rfl

/-! ## The inequality at one point -/

/-- The transport in one coordinate, for the weight `e^{2lM} M`. -/
lemma IsSlope.re_transport_coordinate_le (hσ : IsSlope C Y σ) (hC : 1 ≤ C) (hY : 0 < Y)
    (ht : t ∈ Icc 0 T) (hl : 0 < l) (x : Config n) (p : Fin n × Fin 3) (v w : ℂ) :
    (star v * (curveVelocity σ t (x p) * w)).re ≤
      l⁻¹ * (slopeRadius σ x * ((2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((star w + (curveRate σ (2 * l) 1 0 p x - curveDrift σ t (x p)) * star v) * w))).im +
      curveFlux σ t (x p) * ((star v * w).re + curveRate σ l 0 0 p x * ‖v‖ ^ 2) +
      l⁻¹ * ((1 + slopeRadius σ x / Y) * (C * (1 + T) / 4 * (‖v‖ ^ 2 + ‖w‖ ^ 2))) := by
  set M : ℝ := slopeRadius σ x with hM
  have hM1 : 1 ≤ M := hσ.one_le_slopeRadius hY.le x
  have hM0 : 0 < M := by linarith
  set s : ℝ := σ (x p) with hs
  set a : ℝ := t * deriv σ (x p) with ha
  set d : ℂ := curveDrift σ t (x p) with hd
  set J : ℂ := (1 - (a : ℂ) * Complex.I)⁻¹ with hJ
  have ha0 : 0 ≤ a := mul_nonneg ht.1 (hσ.deriv_nonneg _)
  have h1 := re_transport_le ha0 (m := M / l) (f := l * (s / M)) (s := s) (by positivity)
    (by field_simp) v w
  have h2 : star v * (curveVelocity σ t (x p) * w) = star v * (-(s * Complex.I) * J * w) := by
    rw [curveVelocity, curveSpeed_eq, div_eq_mul_inv]
  have h3 : (2 * curveSpeed σ t (x p) ^ 2)⁻¹ = J ^ 2 / 2 := by
    rw [curveSpeed_eq, mul_inv, ← inv_pow]
    ring
  have h4 : curveRate σ l 0 0 p x = l * (s / M) := by
    rw [curveRate, zero_div, add_zero]
  have h5 : (curveRate σ (2 * l) 1 0 p x : ℂ) = (2 * l + 1 / M) * (s / M) := by
    rw [curveRate, zero_add]
    push_cast
    rfl
  -- The part of the equation that is not in the transport.
  set z : ℂ := s / (l * M) - M / l * d with hz
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h6 : ((l⁻¹ : ℝ) : ℂ) * (M * (J ^ 2 / 2 * ((star w + ((2 * l + 1 / M) * (s / M) - d) *
      star v) * w))) = J ^ 2 / 2 * (((M / l : ℝ) * star w + 2 * s * star v) * w) +
        J ^ 2 / 2 * (z * star v * w) := by
    rw [hz]
    push_cast
    field_simp
    ring
  have hz1 : ‖z‖ ≤ l⁻¹ * ((1 + M / Y) * (C * (1 + T))) := by
    have hT : 0 ≤ T := ht.1.trans ht.2
    have h7 : ‖(s / (l * M) : ℂ)‖ ≤ l⁻¹ * C := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos hl hM0), div_le_iff₀ (mul_pos hl hM0)]
      refine (hσ.abs_le_slopeRadius hC hY.le x p).trans_eq ?_
      rw [← hM]
      field_simp
    have h8 : ‖(M / l * d : ℂ)‖ ≤ l⁻¹ * (M / Y * (C * T)) := by
      rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((hσ.curveDrift_le ht.1 _).trans
        (mul_le_mul_of_nonneg_right ht.2 (by positivity))) (by positivity)).trans_eq ?_
      field_simp
    refine (norm_sub_le _ _).trans ((add_le_add h7 h8).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h9 : 0 ≤ M / Y := by positivity
    nlinarith [mul_nonneg h9 (by linarith : 0 ≤ C), mul_nonneg (by linarith : 0 ≤ C) hT]
  have h7 : -(l⁻¹ * ((1 + M / Y) * (C * (1 + T) / 4 * (‖v‖ ^ 2 + ‖w‖ ^ 2)))) ≤
      (J ^ 2 / 2 * (z * star v * w)).im := by
    refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le (Complex.abs_im_le_norm _))
    have h8 : ‖J ^ 2 / 2‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow]
      simp only [Complex.norm_ofNat]
      have := pow_le_one₀ (n := 2) (norm_nonneg J) (norm_inv_one_sub_mul_I_le a)
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_star]
    calc _ ≤ 1 / 2 * (l⁻¹ * ((1 + M / Y) * (C * (1 + T))) * ‖v‖ * ‖w‖) := by gcongr
      _ = l⁻¹ * ((1 + M / Y) * (C * (1 + T))) * (‖v‖ * ‖w‖ / 2) := by ring
      _ ≤ l⁻¹ * ((1 + M / Y) * (C * (1 + T))) * ((‖v‖ ^ 2 + ‖w‖ ^ 2) / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])
          ((norm_nonneg _).trans hz1)
      _ = _ := by ring
  have h8 := congrArg Complex.im h6
  rw [Complex.im_ofReal_mul, Complex.add_im] at h8
  rw [h2, h3, h4, h5, h8]
  have h9 : curveFlux σ t (x p) = s * a / (1 + a ^ 2) := rfl
  rw [h9]
  linarith

/-- **The transport at one point.** -/
lemma IsSlope.re_transport_curve_le (hσ : IsSlope C Y σ) (hC : 1 ≤ C) (hY : 0 < Y)
    (ht : t ∈ Icc 0 T) (hl : 0 < l) {x : Config n} {e A : ℝ} {N R : ℂ}
    (hV : mol.complexEnergy (fun p => curvePoint σ t (x p)) = e + N + R) (hN : ‖N‖ ≤ A / Y)
    (hR : 0 ≤ R.im) (v : ℂ) (w : Fin n × Fin 3 → ℂ) :
    (star v * ∑ p, curveVelocity σ t (x p) * w p).re ≤
      l⁻¹ * (slopeRadius σ x *
        curveForm mol E σ t (fun p => curveRate σ (2 * l) 1 0 p x) x v w).im +
      ∑ p, curveFlux σ t (x p) * ((star v * w p).re + curveRate σ l 0 0 p x * ‖v‖ ^ 2) +
      l⁻¹ * ((1 + slopeRadius σ x / Y) *
        ((Fintype.card (Fin n × Fin 3) * (C * (1 + T) / 4) + A) * ‖v‖ ^ 2 +
          C * (1 + T) / 4 * ∑ p, ‖w p‖ ^ 2)) := by
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    hσ.re_transport_coordinate_le hC hY ht hl x p v (w p)
  rw [← Complex.re_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Complex.im_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h1
  have hM1 := hσ.one_le_slopeRadius hY.le x
  have hA : 0 ≤ A / Y := (norm_nonneg _).trans hN
  have h2 : -((1 + slopeRadius σ x / Y) * (A * ‖v‖ ^ 2)) ≤ (slopeRadius σ x *
      ((mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * ((‖v‖ ^ 2 : ℝ) : ℂ))).im := by
    rw [Complex.im_ofReal_mul, Complex.im_mul_ofReal, hV]
    have h3 : (e + N + R - E : ℂ).im = N.im + R.im := by simp
    rw [h3]
    have h4 := neg_le_of_abs_le ((Complex.abs_im_le_norm N).trans hN)
    have h5 : -(slopeRadius σ x * (A / Y)) ≤ slopeRadius σ x * (N.im + R.im) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 0 ≤ A := by
      have := mul_nonneg hA hY.le
      rwa [div_mul_cancel₀ _ hY.ne'] at this
    have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖v‖)
    have h8 : slopeRadius σ x * (A / Y) = slopeRadius σ x / Y * A := by ring
    nlinarith [mul_nonneg h6 (sq_nonneg ‖v‖)]
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hl).le
  rw [curveForm, mul_add, Complex.add_im, mul_add]
  linarith

/-! ## Integration by parts -/

lemma IsSlope.contDiff_deriv (hσ : IsSlope C Y σ) : ContDiff ℝ ∞ (deriv σ) :=
  (contDiff_infty_iff_deriv.1 hσ.smooth).2

lemma IsSlope.contDiff_curveFlux (hσ : IsSlope C Y σ) (t : ℝ) : ContDiff ℝ ∞ (curveFlux σ t) :=
  (hσ.smooth.mul (contDiff_const.mul hσ.contDiff_deriv)).div
    (contDiff_const.add ((contDiff_const.mul hσ.contDiff_deriv).pow 2)) fun s =>
      (by positivity : 0 < 1 + (t * deriv σ s) ^ 2).ne'

lemma abs_curveFlux_le (σ : ℝ → ℝ) (t s : ℝ) : |curveFlux σ t s| ≤ |σ s| := by
  rw [curveFlux, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 1 + (t * deriv σ s) ^ 2),
    div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  nlinarith [sq_nonneg (|t * deriv σ s| - 1), sq_abs (t * deriv σ s)]

lemma IsSlope.abs_deriv_curveFlux_le (hσ : IsSlope C Y σ) (ht : t ∈ Icc 0 T) (s : ℝ) :
    |deriv (curveFlux σ t) s| ≤ C + |σ s| * (T * (C / Y)) := by
  set a : ℝ := t * deriv σ s with ha
  set a' : ℝ := t * deriv (deriv σ) s with ha'
  have h1 : HasDerivAt σ (deriv σ s) s := (hσ.smooth.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (fun s => t * deriv σ s) a' s :=
    ((hσ.contDiff_deriv.differentiable (by simp) s).hasDerivAt).const_mul t
  have h3 := (h1.mul h2).div ((h2.pow 2).const_add 1)
    (by positivity : 0 < 1 + (t * deriv σ s) ^ 2).ne'
  have h4 : deriv (curveFlux σ t) s = deriv σ s * (a / (1 + a ^ 2)) +
      σ s * a' * ((1 - a ^ 2) / (1 + a ^ 2) ^ 2) := by
    refine Eq.trans h3.deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, ← ha]
    field_simp
    ring
  have h5 : |a / (1 + a ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + a ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|a| - 1), sq_abs a]
  have h6 : |(1 - a ^ 2) / (1 + a ^ 2) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + a ^ 2) ^ 2), div_le_one (by positivity),
      abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  have h7 : |a'| ≤ T * (C / Y) := by
    rw [ha', abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul ht.2 (hσ.second_le s) (abs_nonneg _) (ht.1.trans ht.2)
  have h8 : |deriv σ s| ≤ C := by
    rw [abs_of_nonneg (hσ.deriv_nonneg s)]
    exact hσ.deriv_le s
  rw [h4]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h5).trans h8
  · rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) h6).trans
      (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))

lemma sq_curveWeight_zero (x : Config n) :
    curveWeight σ l 0 a x ^ 2 = Real.exp (2 * l * slopeRadius σ x) := by
  rw [sq_curveWeight, mul_zero, curveWeight_zero]

lemma IsSlope.exp_mul_one_add (hσ : IsSlope C Y σ) (hY : 0 < Y) (x : Config n) (b : ℝ) :
    Real.exp (2 * l * slopeRadius σ x) * ((1 + slopeRadius σ x / Y) * b) =
      Y⁻¹ * (curveWeight σ (2 * l) 1 Y x * b) := by
  rw [hσ.curveWeight_one hY.le hY.le]
  field_simp

/-- **Integration by parts** for the term of the transport that is a derivative. -/
lemma HasH1Gradient.integral_curveFlux_le (h : HasH1Gradient u g) (hσ : IsSlope C Y σ)
    (hC : 1 ≤ C) (hY : 0 < Y) (ht : t ∈ Icc 0 T) (hl : 0 ≤ l) (hr : 0 < r)
    (hu : MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume)
    (hg : ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) (p : Fin n × Fin 3) :
    (Integrable fun x => Real.exp (2 * l * slopeRadius σ x) * (curveFlux σ t (x p) *
      ((star (u x) * g p x).re + curveRate σ l 0 0 p x * ‖u x‖ ^ 2))) ∧
    ∫ x, Real.exp (2 * l * slopeRadius σ x) * (curveFlux σ t (x p) *
      ((star (u x) * g p x).re + curveRate σ l 0 0 p x * ‖u x‖ ^ 2)) ≤
      C ^ 2 * (1 + T) / 2 * ∫ x, Real.exp (2 * l * slopeRadius σ x) *
        ((1 + slopeRadius σ x / Y) * ‖u x‖ ^ 2) := by
  obtain ⟨N, hN⟩ := hσ.bounded
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hw := h.weight_smul (k := 0) (a := 0) hσ hC hY.le le_rfl hl le_rfl zero_le_one hr hu hg
  have hf : ContDiff ℝ ∞ fun x : Config n => curveFlux σ t (x p) := (hσ.contDiff_curveFlux t).comp
    (EuclideanSpace.proj p : Config n →L[ℝ] ℝ).contDiff
  have hd : ∀ x : Config n, partialDeriv p (fun x : Config n => curveFlux σ t (x p)) x =
      deriv (curveFlux σ t) (x p) := fun x => by
    rw [partialDeriv_coordinate (hσ.contDiff_curveFlux t), ite_eq_left rfl]
  have h1 : ∀ x, Real.exp (2 * l * slopeRadius σ x) * (curveFlux σ t (x p) *
      ((star (u x) * g p x).re + curveRate σ l 0 0 p x * ‖u x‖ ^ 2)) =
      curveFlux σ t (x p) * inner ℝ (curveWeight σ l 0 0 x •
        (g p x + curveRate σ l 0 0 p x • u x)) (curveWeight σ l 0 0 x • u x) := fun x => by
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← sq_curveWeight_zero (a := 0), real_inner_comm, Complex.inner,
      Complex.star_def, mul_comm (g p x)]
    ring
  have h2 := integrable_inner_of_memLp (hw.memLp_gradient p) hw.memLp
  have h3 : ∀ x : Config n, |curveFlux σ t (x p)| ≤ N := fun x =>
    (abs_curveFlux_le σ t _).trans (hN _)
  have h4 : ∀ x : Config n, |deriv (curveFlux σ t) (x p)| ≤ C + N * (T * (C / Y)) := fun x =>
    (hσ.abs_deriv_curveFlux_le ht _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hN _) (by positivity)) _)
  have h5 := hw.integral_partialDeriv_mul_sq (C := max N (C + N * (T * (C / Y)))) hf p fun x _ =>
    ⟨(h3 x).trans (le_max_left _ _),
      ((congrArg abs (hd x)).trans_le (h4 x)).trans (le_max_right _ _)⟩
  refine ⟨?_, ?_⟩
  · simp only [h1]
    exact h2.bdd_mul (c := N) hf.continuous.aestronglyMeasurable (.of_forall h3)
  · have h6 : ∫ x, curveFlux σ t (x p) * inner ℝ (curveWeight σ l 0 0 x •
        (g p x + curveRate σ l 0 0 p x • u x)) (curveWeight σ l 0 0 x • u x) =
        ∫ x, -(1 / 2) * (deriv (curveFlux σ t) (x p) * ‖curveWeight σ l 0 0 x • u x‖ ^ 2) := by
      rw [integral_const_mul]
      simp only [hd] at h5
      linarith
    have i1 := ((memLp_two_iff_integrable_sq_norm hw.memLp.aestronglyMeasurable).1
      hw.memLp).bdd_mul (f := fun x : Config n => deriv (curveFlux σ t) (x p))
      (((contDiff_infty_iff_deriv.1 (hσ.contDiff_curveFlux t)).2.continuous.comp
        (PiLp.continuous_apply 2 _ p)).aestronglyMeasurable) (.of_forall h4)
    have i2 := (hσ.integrable_weight_sq hY.le hY.le hl hr hu).const_mul Y⁻¹
    simp only [h1]
    rw [h6, ← integral_const_mul]
    simp only [hσ.exp_mul_one_add hY]
    refine integral_mono (i1.const_mul _) (i2.const_mul _) fun x => ?_
    have hM := hσ.one_le_slopeRadius hY.le x
    have h7 : |deriv (curveFlux σ t) (x p)| ≤ C ^ 2 * (1 + T) * (1 + slopeRadius σ x / Y) := by
      refine (hσ.abs_deriv_curveFlux_le ht _).trans ((add_le_add_right
        (mul_le_mul_of_nonneg_right (hσ.abs_le_slopeRadius hC hY.le x p) (by positivity)) _).trans
        ?_)
      have h8 : C * slopeRadius σ x * (T * (C / Y)) = C ^ 2 * T * (slopeRadius σ x / Y) := by
        field_simp
      have h9 : 0 ≤ slopeRadius σ x / Y := by positivity
      rw [h8]
      nlinarith [mul_nonneg (sq_nonneg C) hT, mul_nonneg (sq_nonneg C) h9]
    have h8 : ‖curveWeight σ l 0 0 x • u x‖ ^ 2 =
        Real.exp (2 * l * slopeRadius σ x) * ‖u x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq_curveWeight_zero]
    simp only [← hσ.exp_mul_one_add hY, h8]
    have h9 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans h7) (by positivity :
      0 ≤ Real.exp (2 * l * slopeRadius σ x) * ‖u x‖ ^ 2)
    linarith

/-! ## The transport of the weighted norm -/

lemma IsSlope.continuous_curveVelocity (hσ : IsSlope C Y σ) (t : ℝ) :
    Continuous (curveVelocity σ t) := by
  have h : curveVelocity σ t = fun s => -(σ s * Complex.I) /
      (1 - ((t * deriv σ s : ℝ) : ℂ) * Complex.I) := funext fun s => by
    rw [curveVelocity, curveSpeed_eq]
  rw [h]
  exact ((Complex.continuous_ofReal.comp hσ.smooth.continuous).mul_const _).neg.div
    (continuous_const.sub ((Complex.continuous_ofReal.comp
      (hσ.contDiff_deriv.continuous.const_mul t)).mul_const _)) fun s => one_sub_mul_I_ne_zero _

lemma norm_curveVelocity_le (σ : ℝ → ℝ) (t s : ℝ) : ‖curveVelocity σ t s‖ ≤ |σ s| := by
  rw [curveVelocity, curveSpeed_eq, div_eq_mul_inv, norm_mul, norm_neg, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_inv_one_sub_mul_I_le _)

lemma IsSlope.integrable_transport (hσ : IsSlope C Y σ) (hY : 0 ≤ Y) (hl : 0 ≤ l) (hr : 0 < r)
    (hu : MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume)
    (hg : ∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) :
    Integrable fun x => Real.exp (2 * l * slopeRadius σ x) *
      (star (u x) * ∑ p, curveVelocity σ t (x p) * g p x).re := by
  obtain ⟨N, hN⟩ := hσ.bounded
  have h0 := hσ.memLp_weight_smul (k := 0) hY le_rfl hl zero_le_one hr hu
  have h1 := fun p => (h0.star.integrable_mul
    (hσ.memLp_weight_smul (k := 0) hY le_rfl hl zero_le_one hr (hg p))).bdd_mul (c := N)
    (f := fun x : Config n => curveVelocity σ t (x p))
    ((hσ.continuous_curveVelocity t).comp (PiLp.continuous_apply 2 _ p)).aestronglyMeasurable
    (.of_forall fun x => (norm_curveVelocity_le σ t _).trans (hN _))
  refine (integrable_finsetSum Finset.univ fun p _ => h1 p).re.congr (.of_forall fun x => ?_)
  refine Eq.trans (congrArg Complex.re ?_) (Complex.re_ofReal_mul _ _)
  rw [← sq_curveWeight_zero (a := 0), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.mul_apply, Pi.star_apply, Complex.real_smul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  push_cast
  ring

/-- **The transport of the weighted norm** is at most a constant times the norm with the additional
factor `1 + M / Y`. The constant does not depend on the bound of the slope. -/
theorem exists_transport_bound (mol : Molecule) (n : ℕ) (E : ℝ) {D : ℝ} (hD : 0 < D)
    (hC : 1 ≤ C) : ∃ P : ℝ, 1 ≤ P ∧ ∀ T ≥ 0, ∀ Y ≥ P * (1 + T) ^ P, ∀ σ, IsSlope C Y σ →
      ∀ t ∈ Icc 0 T, ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      IsCurveSolution mol E σ t u g → ∀ r > 0,
      MemLp (fun x => Real.exp (r * ‖x‖) • u x) 2 volume →
      (∀ p, MemLp (fun x => Real.exp (r * ‖x‖) • g p x) 2 volume) → ∀ l ∈ Icc (D / 2) D,
      ∫ x, Real.exp (2 * l * slopeRadius σ x) *
          (star (u x) * ∑ p, curveVelocity σ t (x p) * g p x).re ≤
        P * (1 + T) ^ P * ∫ x, Real.exp (2 * l * slopeRadius σ x) *
          ((1 + slopeRadius σ x / Y) * ‖u x‖ ^ 2) := by
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := exists_energy_split mol n hC
  obtain ⟨G, hG1, hG⟩ := exists_gradient_bound mol n E hD.le hC
  set m : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set L : ℝ := m * (C ^ 2 / 2) + 2 / D * (m * (C / 4) + Q + C / 4 * G) with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨Q + G + 1 + L, by linarith, fun T hT Y hY σ hσ t ht u g h r hr hu hg l hl => ?_⟩
  set P : ℝ := Q + G + 1 + L with hP
  have hT1 : 1 ≤ 1 + T := by linarith
  have h1 : ∀ a ≥ 0, ∀ b, a ≤ P → b ≤ P → a * (1 + T) ^ b ≤ P * (1 + T) ^ P :=
    fun a ha b haP hbP => mul_le_mul haP (Real.rpow_le_rpow_of_exponent_le hT1 hbP)
      (by positivity) (ha.trans haP)
  have h2 : Q * (1 + T) ^ Q ≤ Y := (h1 Q (by linarith) Q (by linarith) (by linarith)).trans hY
  have h3 : G * (1 + T) ^ G ≤ Y := (h1 G (by linarith) G (by linarith) (by linarith)).trans hY
  have hQY : Q ≤ Y := (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hT1 (by linarith))).trans h2
  have hY0 : 0 < Y := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le (by linarith) hl.1
  obtain ⟨e, N, R, -, -, -, hV, -, hN, hR⟩ := hQ T hT Y h2 σ hσ t ht
  have hgrad := hG T hT Y h3 σ hσ t ht u g h r hr hu hg l ⟨hl0.le, hl.2⟩
  set W : Config n → ℝ := fun x => Real.exp (2 * l * slopeRadius σ x) with hW
  have hW0 : ∀ x, 0 < W x := fun x => Real.exp_pos _
  -- The integrals of the squares with the factor `1 + M / Y`.
  have hsq : ∀ (f : Config n → ℂ), (fun x => W x * ((1 + slopeRadius σ x / Y) * ‖f x‖ ^ 2)) =
      fun x => Y⁻¹ * (curveWeight σ (2 * l) 1 Y x * ‖f x‖ ^ 2) := fun f =>
    funext fun x => hσ.exp_mul_one_add hY0 x _
  have iu : Integrable fun x => W x * ((1 + slopeRadius σ x / Y) * ‖u x‖ ^ 2) := by
    rw [hsq]
    exact (hσ.integrable_weight_sq hY0.le hY0.le hl0.le hr hu).const_mul _
  have ig : ∀ p, Integrable fun x => W x * ((1 + slopeRadius σ x / Y) * ‖g p x‖ ^ 2) := fun p => by
    rw [hsq]
    exact (hσ.integrable_weight_sq hY0.le hY0.le hl0.le hr (hg p)).const_mul _
  set B : ℝ := ∫ x, W x * ((1 + slopeRadius σ x / Y) * ‖u x‖ ^ 2) with hB
  have hB0 : 0 ≤ B := integral_nonneg fun x => by
    have := hσ.one_le_slopeRadius hY0.le x
    have := hW0 x
    positivity
  have h4 : ∑ p, ∫ x, W x * ((1 + slopeRadius σ x / Y) * ‖g p x‖ ^ 2) ≤ G * (1 + T) ^ G * B := by
    rw [hB]
    simp only [hsq, integral_const_mul]
    rw [← Finset.mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hgrad (by positivity)
  -- The imaginary part of the weighted equation.
  obtain ⟨i1, h5⟩ := h.integral_curveForm (a := 0) hσ hC hY0.le (fun b k => (hQ2 b k).trans hQY)
    ht.1 le_rfl (by linarith : 0 ≤ 2 * l) zero_le_one le_rfl hr hu hg
  have h6 : ∫ x, ((curveWeight σ (2 * l) 1 0 x : ℂ) *
      curveForm mol E σ t (fun p => curveRate σ (2 * l) 1 0 p x) x (u x) fun p => g p x).im =
      0 := by
    have h7 := integral_im i1
    rw [h5] at h7
    exact h7.trans rfl
  have hF := fun p => h.hasH1Gradient.integral_curveFlux_le hσ hC hY0 ht hl0.le hr hu hg p
  have h7 : ∀ x, W x * (star (u x) * ∑ p, curveVelocity σ t (x p) * g p x).re ≤
      l⁻¹ * ((curveWeight σ (2 * l) 1 0 x : ℂ) *
        curveForm mol E σ t (fun p => curveRate σ (2 * l) 1 0 p x) x (u x) fun p => g p x).im +
      ∑ p, W x * (curveFlux σ t (x p) *
        ((star (u x) * g p x).re + curveRate σ l 0 0 p x * ‖u x‖ ^ 2)) +
      (l⁻¹ * (m * (C * (1 + T) / 4) + Q * (1 + T) ^ Q) *
          (W x * ((1 + slopeRadius σ x / Y) * ‖u x‖ ^ 2)) +
        l⁻¹ * (C * (1 + T) / 4) * ∑ p, W x * ((1 + slopeRadius σ x / Y) * ‖g p x‖ ^ 2)) :=
    fun x => by
    have h8 := mul_le_mul_of_nonneg_left (hσ.re_transport_curve_le (E := E) hC hY0 ht hl0 (hV x)
      (hN x) (hR x).2 (u x) fun p => g p x) (hW0 x).le
    rw [hσ.curveWeight_one hY0.le le_rfl, zero_add, Complex.ofReal_mul, mul_assoc,
      Complex.im_ofReal_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have i2 := i1.im.const_mul l⁻¹
  have i3 := integrable_finsetSum Finset.univ fun p _ => (hF p).1
  have i4 := iu.const_mul (l⁻¹ * (m * (C * (1 + T) / 4) + Q * (1 + T) ^ Q))
  have i5 := (integrable_finsetSum Finset.univ fun p _ => ig p).const_mul
    (l⁻¹ * (C * (1 + T) / 4))
  have h8 := (integral_mono (hσ.integrable_transport hY0.le hl0.le hr hu hg)
    ((i2.add i3).add (i4.add i5)) h7).trans_eq
      ((integral_add (i2.add i3) (i4.add i5)).trans (congrArg₂ _ (integral_add i2 i3)
        (integral_add i4 i5)))
  refine h8.trans ?_
  have h9 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => (hF p).2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm] at h9
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (hF p).1, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun p _ => ig p]
  refine (add_le_add (add_le_add (mul_eq_zero_of_right _ h6).le h9)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by positivity)))).trans ?_
  -- The powers of `1 + T`.
  set X : ℝ := (1 + T) ^ P with hX
  have hX1 : 1 + T ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : 1 ≤ P)
  have hXQ : (1 + T) ^ Q ≤ X := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hXG : (1 + T) * (1 + T) ^ G ≤ X := by
    rw [mul_comm, ← Real.rpow_add_one (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hl1 : l⁻¹ ≤ 2 / D := by
    rw [← inv_div]
    exact inv_anti₀ (by linarith) hl.1
  have hX0 : 0 ≤ X := by linarith
  have h10 : m * (C ^ 2 * (1 + T) / 2) + l⁻¹ * (m * (C * (1 + T) / 4) + Q * (1 + T) ^ Q +
      C / 4 * G * ((1 + T) * (1 + T) ^ G)) ≤ L * X := by
    calc _ ≤ m * (C ^ 2 * X / 2) + 2 / D * (m * (C * X / 4) + Q * X + C / 4 * G * X) := by gcongr
      _ = L * X := by rw [hL]; ring
  have h11 := mul_le_mul_of_nonneg_right (h10.trans (mul_le_mul_of_nonneg_right
    (by linarith : L ≤ P) hX0)) hB0
  linarith

end MolecularGround
