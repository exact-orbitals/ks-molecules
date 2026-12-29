module

public import MolecularGround.Fractional.FractionalPotentialClassInclusions
public import MolecularGround.Analysis.HighOrderFourierBound
public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.LocalElliptic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Gaussian integral representation of the screened Coulomb kernel. -/

open MeasureTheory Set Filter
open scoped FourierTransform Topology ENNReal ContDiff InnerProductSpace Laplacian Convolution

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private lemma gaussianPhase_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun s => a * s - b / s) '' Ioi (0 : ℝ) = univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  let D := Real.sqrt (y ^ 2 + 4 * a * b)
  have hD₂ : D ^ 2 = y ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hD : |y| < D := by
    by_contra! h
    have hs := pow_le_pow_left₀ hD₀ h 2
    rw [sq_abs, hD₂] at hs
    nlinarith [mul_pos ha hb]
  let s := (y + D) / (2 * a)
  have hs : 0 < s := div_pos (by linarith [neg_le_abs y]) (by positivity)
  refine ⟨s, hs, ?_⟩
  have hq : a * s ^ 2 - y * s - b = 0 := by
    calc
      _ = (D ^ 2 - (y ^ 2 + 4 * a * b)) / (4 * a) := by dsimp only [s]; field_simp; ring
      _ = _ := by rw [hD₂, sub_self, zero_div]
  change a * s - b / s = y
  have hh : a * s - y = b / s := (eq_div_iff hs.ne').2 (by nlinarith only [hq])
  linarith only [hh]

private lemma inversion_image_Ioi {c : ℝ} (hc : 0 < c) :
    (fun s : ℝ => c / s) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hc hx
  · intro hy
    refine ⟨c / y, div_pos hc hy, ?_⟩
    field_simp

/-- The one-dimensional completed-square identity used in the Gaussian
mixture of a screened Coulomb kernel. -/
theorem integral_gaussian_square_inv_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-(a * s - b / s) ^ 2)) =
      Real.sqrt Real.pi / (2 * a) := by
  let p (s : ℝ) := a * s - b / s
  let f (s : ℝ) := Real.exp (-(p s) ^ 2)
  let G (y : ℝ) := Real.exp (-y ^ 2)
  have hpm : MonotoneOn p (Ioi 0) := by
    intro x hx y hy hxy
    have h₁ := mul_le_mul_of_nonneg_left hxy ha.le
    have h₂ := div_le_div_of_nonneg_left hb.le hx hxy
    dsimp only [p]
    linarith
  have hpd (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt p (a + b / s ^ 2) (Ioi 0) s := by
    have hs₀ : 0 < s := hs
    have h := ((hasDerivAt_id s).const_mul a).sub ((hasDerivAt_inv hs₀.ne').const_mul b)
    convert h.hasDerivWithinAt using 1
    · funext t; simp [p, div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hpImage : p '' Ioi 0 = univ := gaussianPhase_image ha hb
  have hIG : Integrable G := by
    simpa only [G, neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  have hint : IntegrableOn (fun s => (a + b / s ^ 2) * f s) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hpd hpm G)
    rw [hpImage, integrableOn_univ] at h
    exact h.mp hIG
  have hint₁ : IntegrableOn (fun s => a * f s) (Ioi 0) := by
    refine hint.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.exp_nonneg _)
  have hf : IntegrableOn f (Ioi 0) := by
    refine (hint₁.const_mul a⁻¹).congr (ae_of_all _ fun s => ?_)
    change a⁻¹ * (a * f s) = f s
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hint₂ : IntegrableOn (fun s => b / s ^ 2 * f s) (Ioi 0) := by
    refine (hint.sub hint₁).congr (ae_of_all _ fun s => ?_)
    simp only [Pi.sub_apply]
    ring
  have h0 : (∫ s in Ioi (0 : ℝ), (a + b / s ^ 2) * f s) = Real.sqrt Real.pi := by
    have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hpd hpm G
    rw [hpImage, setIntegral_univ] at h
    have hG : (∫ x, G x) = Real.sqrt Real.pi := by
      simpa only [G, neg_mul, one_mul, div_one] using integral_gaussian 1
    exact (show _ = ∫ x, G x from h.symm).trans hG
  let c := b / a
  have hc : 0 < c := div_pos hb ha
  have hInvM : AntitoneOn (fun s : ℝ => c / s) (Ioi 0) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_left hc.le hx hxy
  have hInvD (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun s : ℝ => c / s) (-(c / s ^ 2)) (Ioi 0) s := by
    have hs₀ : 0 < s := hs
    convert ((hasDerivAt_inv hs₀.ne').const_mul c).hasDerivWithinAt using 1 <;>
      simp only [div_eq_mul_inv, mul_neg]
  have hinv : (∫ s in Ioi (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), (c / s ^ 2) * f s := by
    have h := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hInvD hInvM f
    rw [inversion_image_Ioi hc] at h
    refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_)
    have hs₀ : 0 < s := hs
    have hh : p (c / s) = -p s := by
      dsimp only [p, c]
      field_simp
      ring
    simp [f, hh, smul_eq_mul]
  have hsame : (fun s => a * (c / s ^ 2 * f s)) = fun s => b / s ^ 2 * f s := by
    funext s
    calc
      _ = (a * c) / s ^ 2 * f s := by ring
      _ = _ := by rw [show a * c = b from mul_div_cancel₀ _ ha.ne']
  have hinv' : a * (∫ s in Ioi (0 : ℝ), f s) = ∫ s in Ioi (0 : ℝ), b / s ^ 2 * f s := by
    rw [hinv, ← integral_const_mul, hsame]
  simp_rw [add_mul] at h0
  rw [integral_add hint₁ hint₂, ← hinv', integral_const_mul] at h0
  change (∫ s in Ioi (0 : ℝ), f s) = _
  rw [eq_div_iff (by positivity)]
  linarith only [h0]

/-- The scalar Gaussian mixture formula for the screened Coulomb radial profile. -/
theorem integral_yukawa_gaussian_profile {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-(r ^ 2 * s ^ 2 + k ^ 2 / (4 * s ^ 2)))) =
      Real.sqrt Real.pi * Real.exp (-k * r) / (2 * r) := by
  have h (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      Real.exp (-(r ^ 2 * s ^ 2 + k ^ 2 / (4 * s ^ 2))) =
        Real.exp (-k * r) * Real.exp (-(r * s - (k / 2) / s) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    have hp : 0 < s := hs
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_gaussian_square_inv_Ioi hr (half_pos hk)]
  ring


private lemma inverseCube_substitution {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => (s ^ 3)⁻¹ * Real.exp (-b / s ^ 2)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), (s ^ 3)⁻¹ * Real.exp (-b / s ^ 2)) = (2 * b)⁻¹ := by
  let f (x : ℝ) := Real.exp (-b * x)
  let g (s : ℝ) := (s ^ 3)⁻¹ * Real.exp (-b / s ^ 2)
  have hf : IntegrableOn f (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) _
  have hp : (-2 : ℝ) ≠ 0 := by norm_num
  have h₁ (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      s ^ ((-2 : ℝ) - 1) • f (s ^ (-2 : ℝ)) = g s := by
    have hs₀ : 0 < s := hs
    rw [show (-2 : ℝ) - 1 = -3 by norm_num]
    simp only [Real.rpow_neg hs₀.le, smul_eq_mul, f, g, div_eq_mul_inv]
    norm_num [Real.rpow_natCast]
  have hg : IntegrableOn g (Ioi 0) :=
    ((integrableOn_Ioi_comp_rpow_iff' f hp).mpr hf).congr_fun h₁ measurableSet_Ioi
  refine ⟨hg, ?_⟩
  have h := integral_comp_rpow_Ioi f hp
  have h₂ : (∫ s in Ioi (0 : ℝ), (|(-2 : ℝ)| * s ^ ((-2 : ℝ) - 1)) • f (s ^ (-2 : ℝ))) =
      2 * ∫ s in Ioi (0 : ℝ), g s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_smul (2 : ℝ) _ _).trans (by rw [h₁ s hs]; rfl)
  rw [h₂] at h
  have hF : (∫ x in Ioi (0 : ℝ), f x) = b⁻¹ := by
    simpa only [f, mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div] using
      integral_exp_mul_Ioi (neg_lt_zero.mpr hb) (0 : ℝ)
  rw [hF] at h
  change (∫ s in Ioi (0 : ℝ), g s) = _
  rw [mul_inv]
  linarith only [h]


/-- Screened Coulomb kernel with its pole assigned the usual real-division value. -/
def yukawaKernel (k : ℝ) (x : R3) : ℝ := Real.exp (-k * ‖x‖) / ‖x‖

private def yukawaGaussian (k s : ℝ) (x : R3) : ℝ :=
  Real.exp (-(k ^ 2 / (4 * s ^ 2))) * Real.exp (-(s ^ 2 * ‖x‖ ^ 2))

private lemma pi_div_sq_rpow_three_halves {s : ℝ} (hs : 0 < s) :
    (Real.pi / s ^ 2) ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi / s ^ 3 := by
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.sqrt_div (by positivity), Real.sqrt_sq hs.le, div_pow]
  congr 1
  rw [pow_succ, Real.sq_sqrt (by positivity)]

private lemma integrable_yukawaGaussian_slice (k : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (yukawaGaussian k s) := by
  have hb : 0 < (((s ^ 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) hb 0 0).norm
  have h' : Integrable (fun x : R3 => Real.exp (-(s ^ 2 * ‖x‖ ^ 2))) := by
    simpa only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul] using h
  exact h'.const_mul _

private lemma integral_yukawaGaussian_slice (k : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, yukawaGaussian k s x) =
      (Real.pi * Real.sqrt Real.pi) * ((s ^ 3)⁻¹ * Real.exp (-(k ^ 2 / 4) / s ^ 2)) := by
  unfold yukawaGaussian
  rw [integral_const_mul]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) (b := s ^ 2) (by positivity)
  rw [show (Module.finrank ℝ R3 : ℝ) = 3 by simp [finrank_euclideanSpace]] at h
  simp only [neg_mul] at h
  rw [h, pi_div_sq_rpow_three_halves hs]
  have hdiv : k ^ 2 / (4 * s ^ 2) = k ^ 2 / 4 / s ^ 2 := by ring
  rw [hdiv]
  ring

private lemma integrable_yukawaGaussian_prod {k : ℝ} (hk : 0 < k) :
    Integrable (fun p : ℝ × R3 => yukawaGaussian k p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (p : ℝ × R3) := yukawaGaussian k p.1 p.2
  have hm : Measurable F := by unfold F yukawaGaussian; fun_prop
  have hn : 0 ≤ᵐ[μ.prod volume] F := ae_of_all _ fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 ?_⟩
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hw := (inverseCube_substitution (b := k ^ 2 / 4) (by positivity)).1
  let g (s : ℝ) := (Real.pi * Real.sqrt Real.pi) * ((s ^ 3)⁻¹ * Real.exp (-(k ^ 2 / 4) / s ^ 2))
  have hg : Integrable g μ := hw.const_mul _
  have hg₀ : 0 ≤ᵐ[μ] g := (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
    have hh : 0 < s := hs
    dsimp only [g]; positivity
  refine lt_of_eq_of_lt ?_ ((hasFiniteIntegral_iff_ofReal hg₀).1 hg.2)
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
  have hslice : Integrable (yukawaGaussian k s) := integrable_yukawaGaussian_slice k hs
  change (∫⁻ x, ENNReal.ofReal (yukawaGaussian k s x)) = ENNReal.ofReal (g s)
  rw [← ofReal_integral_eq_lintegral_ofReal hslice (ae_of_all _ fun _ => by unfold yukawaGaussian; positivity),
    integral_yukawaGaussian_slice k hs]

private lemma yukawaKernel_eq_gaussian {k : ℝ} (hk : 0 < k) {x : R3} (hx : x ≠ 0) :
    yukawaKernel k x = (2 / Real.sqrt Real.pi) * ∫ s in Ioi (0 : ℝ), yukawaGaussian k s x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h (s : ℝ) : yukawaGaussian k s x =
      Real.exp (-(‖x‖ ^ 2 * s ^ 2 + k ^ 2 / (4 * s ^ 2))) := by
    rw [yukawaGaussian, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  rw [integral_yukawa_gaussian_profile hk hr]
  unfold yukawaKernel
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

/-- The screened kernel is integrable with its exact unscreened normalization. -/
theorem integrable_yukawaKernel {k : ℝ} (hk : 0 < k) : Integrable (yukawaKernel k) := by
  have h := (integrable_yukawaGaussian_prod hk).integral_prod_right.const_mul (2 / Real.sqrt Real.pi)
  have hne : ∀ᵐ x : R3, x ≠ 0 := by rw [ae_iff]; simp
  exact h.congr (hne.mono fun x hx => (yukawaKernel_eq_gaussian hk hx).symm)

private def yukawaPhase (ξ x : R3) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I)

private lemma integral_yukawaGaussian_fourier (k : ℝ) {s : ℝ} (hs : 0 < s) (ξ : R3) :
    (∫ x, yukawaPhase ξ x * (yukawaGaussian k s x : ℂ)) =
      ((Real.pi * Real.sqrt Real.pi) *
        ((s ^ 3)⁻¹ * Real.exp (-(k ^ 2 / 4 + Real.pi ^ 2 * ‖ξ‖ ^ 2) / s ^ 2)) : ℝ) := by
  let b : ℂ := ((s ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  let c : ℝ := Real.exp (-(k ^ 2 / (4 * s ^ 2)))
  have hφ : (fun x => yukawaPhase ξ x * (yukawaGaussian k s x : ℂ)) =
      fun x => (c : ℂ) * (yukawaPhase ξ x * Complex.exp (-b * (‖x‖ ^ 2 : ℝ))) := by
    funext x
    simp only [yukawaGaussian, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, c, b, neg_mul]
    ring
  rw [hφ, integral_const_mul]
  have hGaussian := fourier_gaussian_innerProductSpace (V := R3) hb ξ
  rw [Real.fourier_eq'] at hGaussian
  simp only [smul_eq_mul, ← Complex.ofReal_pow] at hGaussian
  change (∫ x, yukawaPhase ξ x * Complex.exp (-b * (‖x‖ ^ 2 : ℝ))) = _ at hGaussian
  rw [hGaussian]
  have hpow : ((Real.pi : ℂ) / b) ^ (Module.finrank ℝ R3 / 2 : ℂ) =
      (((Real.pi / s ^ 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_div, Complex.ofReal_pow,
      show Module.finrank ℝ R3 = 3 by simp [finrank_euclideanSpace]]
    push_cast
    simp [b]
  rw [hpow, pi_div_sq_rpow_three_halves hs]
  have hExp : Complex.exp (-((Real.pi ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / b) =
      (Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / s ^ 2) : ℝ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast [b]
    ring
  rw [hExp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  dsimp only [c]
  rw [show
    Real.exp (-(k ^ 2 / (4 * s ^ 2))) * (Real.pi * Real.sqrt Real.pi / s ^ 3 *
      Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / s ^ 2)) =
      (Real.pi * Real.sqrt Real.pi) * ((s ^ 3)⁻¹ *
        (Real.exp (-(k ^ 2 / (4 * s ^ 2))) * Real.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2) / s ^ 2)))
    by ring, ← Real.exp_add]
  congr 3
  ring_nf

/-- The exact Fourier multiplier of the screened Coulomb kernel in three
dimensions, in the (2pi) convention. -/
theorem fourier_yukawaKernel {k : ℝ} (hk : 0 < k) (ξ : R3) :
    𝓕 (fun x : R3 => (yukawaKernel k x : ℂ)) ξ =
      ((4 * Real.pi / (k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let H (s : ℝ) (x : R3) : ℂ := yukawaPhase ξ x * (yukawaGaussian k s x : ℂ)
  have hH : Integrable (Function.uncurry H) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (integrable_yukawaGaussian_prod hk).mono' (by
      unfold Function.uncurry H yukawaPhase yukawaGaussian
      fun_prop) (ae_of_all _ fun p => ?_)
    change ‖yukawaPhase ξ p.2 * (yukawaGaussian k p.1 p.2 : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold yukawaGaussian; positivity)]
    have hphase : ‖yukawaPhase ξ p.2‖ = 1 := by
      simp only [yukawaPhase, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]
    rw [hphase, one_mul]
  rw [Real.fourier_eq']
  have hne : ∀ᵐ x : R3, x ≠ 0 := by rw [ae_iff]; simp
  have hpoint : (∫ x, yukawaPhase ξ x * (yukawaKernel k x : ℂ)) =
      ∫ x, ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), H s x := by
    refine integral_congr_ae (hne.mono fun x hx => ?_)
    change yukawaPhase ξ x * (yukawaKernel k x : ℂ) =
      ((2 / Real.sqrt Real.pi : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ), H s x
    rw [yukawaKernel_eq_gaussian hk hx, Complex.ofReal_mul, ← integral_complex_ofReal]
    unfold H
    rw [integral_const_mul]
    ring
  change (∫ x, yukawaPhase ξ x * (yukawaKernel k x : ℂ)) = _
  rw [hpoint, integral_const_mul, ← integral_integral_swap hH]
  let b := k ^ 2 / 4 + Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hb : 0 < b := by dsimp only [b]; positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => integral_yukawaGaussian_fourier k hs ξ),
    integral_complex_ofReal, integral_const_mul, (inverseCube_substitution hb).2, ← Complex.ofReal_mul]
  congr 1
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hD : k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = 4 * b := by dsimp only [b]; ring
  rw [hD]
  field_simp

/-- The differential operator inverted by the screened kernel. -/
def screenedSource (k : ℝ) (u : R3 → ℂ) : R3 → ℂ :=
  k ^ 2 • u - Δ u

theorem isTest_screenedSource (k : ℝ) {u : R3 → ℂ} (hu : IsTest u) :
    IsTest (screenedSource k u) := by
  have hsmul : IsTest ((fun _ : R3 => k ^ 2) • u) := hu.smul (a := fun _ => k ^ 2) contDiff_const
  exact ⟨hsmul.smooth.sub hu.laplacian.smooth, hsmul.compact.sub hu.laplacian.compact⟩

private theorem fourier_screenedSource (k : ℝ) {u : R3 → ℂ} (hu : IsTest u) (ξ : R3) :
    𝓕 (screenedSource k u) ξ = (k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) • 𝓕 u ξ := by
  let U : SchwartzMap R3 ℂ := hu.compact.toSchwartzMap hu.smooth
  obtain ⟨G, hG, hFourier⟩ := exists_schwartz_lapPower 1 U
  have hU : (U : R3 → ℂ) = u := rfl
  have hG' : (G : R3 → ℂ) = Δ u := by
    rw [hG, lapPower, lapPower, hU]
  have hF : (((k ^ 2 : ℝ) • U - G : SchwartzMap R3 ℂ) : R3 → ℂ) = screenedSource k u := by
    change ((k ^ 2 : ℝ) • (U : R3 → ℂ) - (G : R3 → ℂ)) = _
    rw [hU, hG']
    rfl
  rw [← hF, ← SchwartzMap.fourier_coe, FourierTransform.fourier_sub, FourierTransform.fourier_smul]
  change k ^ 2 • (𝓕 U) ξ - (𝓕 G) ξ = _
  rw [hFourier, pow_one, neg_smul, sub_neg_eq_add, add_smul]
  rfl

/-- Pointwise Yukawa Green identity on smooth compact tests. -/
theorem yukawa_convolution_screenedSource {k : ℝ} (hk : 0 < k)
    {u : R3 → ℂ} (hu : IsTest u) :
    (((fun x : R3 => (yukawaKernel k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
      screenedSource k u)) = (4 * Real.pi : ℝ) • u := by
  let K := fun x : R3 => (yukawaKernel k x : ℂ)
  let F := screenedSource k u
  let B := ContinuousLinearMap.mul ℂ ℂ
  let g := (4 * Real.pi : ℝ) • u
  have hK : Integrable K := Complex.ofRealCLM.integrable_comp (integrable_yukawaKernel hk)
  have hF := isTest_screenedSource k hu
  have hFi : Integrable F := hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact
  have hConv := hF.compact.continuous_convolution_right B hK.locallyIntegrable hF.smooth.continuous
  have hConvI := hK.integrable_convolution B hFi
  let G : SchwartzMap R3 ℂ := (4 * Real.pi : ℝ) • hu.compact.toSchwartzMap hu.smooth
  have hG : (G : R3 → ℂ) = g := rfl
  have hEq : 𝓕 (K ⋆[B] F) = 𝓕 g := by
    funext ξ
    rw [Real.fourier_mul_convolution_eq hK hFi, fourier_yukawaKernel hk,
      fourier_screenedSource k hu, ← hG, ← SchwartzMap.fourier_coe]
    dsimp only [G]
    rw [FourierTransform.fourier_smul]
    change ((4 * Real.pi / (k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      ((k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) • 𝓕 u ξ) =
      (4 * Real.pi : ℝ) • 𝓕 u ξ
    have hd : k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≠ 0 := (show
      0 < k ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity).ne'
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd,
      Complex.real_smul]
  have hGi : Integrable (𝓕 g) := by rw [← hG, ← SchwartzMap.fourier_coe]; exact (𝓕 G).integrable
  change K ⋆[B] F = g
  rw [← hConv.fourierInv_fourier_eq hConvI (by rw [hEq]; exact hGi), hEq, ← hG,
    G.continuous.fourierInv_fourier_eq G.integrable (𝓕 G).integrable]

private lemma norm_yukawaPhase (ξ x : R3) : ‖yukawaPhase ξ x‖ = 1 := by
  simp only [yukawaPhase, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

private lemma yukawaPhase_sub (ξ x y : R3) :
    yukawaPhase ξ (x - y) = yukawaPhase ξ x * star (yukawaPhase ξ y) := by
  have hPhase (z : R3) : star (yukawaPhase ξ z) =
      Complex.exp ((↑(2 * Real.pi * inner ℝ z ξ) : ℂ) * Complex.I) := by
    unfold yukawaPhase
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul,
      ← Complex.ofReal_neg]
    congr 3
    ring
  rw [hPhase]
  unfold yukawaPhase
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring

/-- An integrable nonnegative spectral weight gives a positive spatial kernel
on every integrable source. -/
theorem integral_fourierKernel_quadratic_nonneg {w : R3 → ℝ} (hw : Integrable w)
    (hw₀ : 0 ≤ᵐ[volume] w) {f : R3 → ℂ} (hf : Integrable f) :
    0 ≤ (∫ p : R3 × R3, (star (f p.1)) *
      (𝓕 (fun ξ => (w ξ : ℂ)) (p.1 - p.2)) * f p.2 ∂(volume.prod volume)).re := by
  let v : Measure R3 := volume
  let d (p : R3 × R3) (ξ : R3) : ℂ :=
    star (f p.1) * (yukawaPhase (p.1 - p.2) ξ * (w ξ : ℂ)) * f p.2
  have hdi : Integrable (Function.uncurry d) ((v.prod v).prod v) := by
    refine (hf.norm.mul_prod hf.norm |>.mul_prod hw.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hf₁ : AEStronglyMeasurable
          (fun p : (R3 × R3) × R3 => star (f p.1.1)) ((v.prod v).prod v) :=
        (hf.aestronglyMeasurable.star.comp_fst (ν := v)).comp_fst (ν := v)
      have hf₂ : AEStronglyMeasurable
          (fun p : (R3 × R3) × R3 => f p.1.2) ((v.prod v).prod v) :=
        (hf.aestronglyMeasurable.comp_snd (μ := v)).comp_fst (ν := v)
      have hw' : AEStronglyMeasurable
          (fun p : (R3 × R3) × R3 => (w p.2 : ℂ)) ((v.prod v).prod v) :=
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable).comp_snd
      dsimp only [Function.uncurry, d]
      exact (hf₁.mul ((show Continuous (fun p : (R3 × R3) × R3 =>
        yukawaPhase (p.1.1 - p.1.2) p.2) by unfold yukawaPhase; fun_prop).aestronglyMeasurable.mul hw')).mul hf₂
    · simp [Function.uncurry, d, norm_yukawaPhase, mul_assoc, mul_comm, mul_left_comm]
  have hIntegral (p : R3 × R3) :
      star (f p.1) * 𝓕 (fun ξ => (w ξ : ℂ)) (p.1 - p.2) * f p.2 = ∫ ξ, d p ξ := by
    rw [Real.fourier_eq']
    simp only [d, integral_mul_const, integral_const_mul]
    rfl
  simp_rw [hIntegral]
  rw [integral_integral_swap hdi]
  let a (ξ x : R3) := star (yukawaPhase ξ x) * f x
  have hpoint (ξ : R3) (p : R3 × R3) :
      d p ξ = (w ξ : ℂ) * (star (a ξ p.1) * a ξ p.2) := by
    have hsymm : yukawaPhase (p.1 - p.2) ξ = yukawaPhase ξ (p.1 - p.2) := by
      unfold yukawaPhase
      rw [real_inner_comm]
    dsimp only [d]
    rw [hsymm, yukawaPhase_sub]
    simp only [a, star_mul, star_star]
    ring
  have hnorm (ξ : R3) :
      (∫ p : R3 × R3, d p ξ ∂(v.prod v)).re =
        w ξ * ‖∫ x, a ξ x‖ ^ 2 := by
    simp_rw [hpoint]
    rw [integral_const_mul, integral_prod_mul (fun x => star (a ξ x)) (a ξ)]
    change ((w ξ : ℂ) * ((∫ x, (starRingEnd ℂ) (a ξ x)) * (∫ y, a ξ y))).re = _
    rw [integral_conj]
    change ((w ξ : ℂ) * ((starRingEnd ℂ) (∫ x, a ξ x) * (∫ y, a ξ y))).re = _
    rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hInt : Integrable (fun ξ => ∫ p, d p ξ ∂(v.prod v)) v := hdi.integral_prod_right
  change 0 ≤ Complex.reCLM (∫ ξ, ∫ p, d p ξ ∂(v.prod v) ∂v)
  rw [← Complex.reCLM.integral_comp_comm hInt]
  exact integral_nonneg_of_ae (hw₀.mono fun ξ hξ => by
    change 0 ≤ (∫ p : R3 × R3, d p ξ ∂(v.prod v)).re
    rw [hnorm]
    exact mul_nonneg hξ (sq_nonneg _))

private lemma yukawaGaussian_eq_fourier {k s : ℝ} (hs : 0 < s) :
    ∃ w : R3 → ℝ, Integrable w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ x, (yukawaGaussian k s x : ℂ) = 𝓕 (fun ξ => (w ξ : ℂ)) x := by
  let t := Real.pi / s
  have ht : 0 < t := div_pos Real.pi_pos hs
  let c := Real.exp (-(k ^ 2 / (4 * s ^ 2))) /
    ((Real.pi * Real.sqrt Real.pi) * (t ^ 3)⁻¹)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨fun ξ => c * yukawaGaussian 0 t ξ, (integrable_yukawaGaussian_slice 0 ht).const_mul c,
    fun x => mul_nonneg hc (by unfold yukawaGaussian; positivity), fun x => ?_⟩
  have hsq : -(0 ^ 2 / 4 + Real.pi ^ 2 * ‖x‖ ^ 2) / t ^ 2 = -(s ^ 2 * ‖x‖ ^ 2) := by
    dsimp only [t]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  rw [Real.fourier_eq']
  simp only [Complex.ofReal_mul, smul_eq_mul]
  have hEq (ξ : R3) :
      Complex.exp ((((-2 : ℝ) : ℂ) * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ)) * Complex.I) *
          ((c : ℂ) * (yukawaGaussian 0 t ξ : ℂ)) =
        (c : ℂ) * (yukawaPhase x ξ * (yukawaGaussian 0 t ξ : ℂ)) := by
    unfold yukawaPhase
    push_cast
    ring
  simp_rw [hEq]
  rw [integral_const_mul, integral_yukawaGaussian_fourier 0 ht, hsq, ← Complex.ofReal_mul]
  congr 1
  unfold c
  have hd : (Real.pi * Real.sqrt Real.pi) * (t ^ 3)⁻¹ ≠ 0 := by positivity
  rw [show Real.pi * Real.sqrt Real.pi * ((t ^ 3)⁻¹ * Real.exp (-(s ^ 2 * ‖x‖ ^ 2))) =
    ((Real.pi * Real.sqrt Real.pi) * (t ^ 3)⁻¹) * Real.exp (-(s ^ 2 * ‖x‖ ^ 2)) by ring]
  rw [← mul_assoc, div_mul_cancel₀ _ hd]
  rfl

/-- Each spatial Gaussian in the screened kernel decomposition is positive definite
on integrable sources. -/
private theorem yukawaGaussian_quadratic_nonneg {k s : ℝ} (hs : 0 < s)
    {f : R3 → ℂ} (hf : Integrable f) :
    0 ≤ (∫ p : R3 × R3, star (f p.1) * (yukawaGaussian k s (p.1 - p.2) : ℂ) *
      f p.2 ∂(volume.prod volume)).re := by
  obtain ⟨w, hwi, hw₀, hw⟩ := yukawaGaussian_eq_fourier (k := k) hs
  simp_rw [hw]
  exact integral_fourierKernel_quadratic_nonneg hwi (ae_of_all _ hw₀) hf

/-- Positive definiteness of the Yukawa kernel for bounded integrable sources. -/
theorem yukawaKernel_quadratic_nonneg {k : ℝ} (hk : 0 < k)
    {f : R3 → ℂ} (hf : Integrable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    0 ≤ (∫ p : R3 × R3, star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) *
      f p.2 ∂(volume.prod volume)).re := by
  let v : Measure R3 := volume
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (s : ℝ) (p : R3 × R3) : ℂ :=
    star (f p.1) * (yukawaGaussian k s (p.1 - p.2) : ℂ) * f p.2
  have hshift := measurePreserving_sub_prod v v
  have hT : MeasurePreserving (fun p : ℝ × (R3 × R3) =>
      ((p.1, p.2.1 - p.2.2), p.2.2)) (μ.prod (v.prod v)) ((μ.prod v).prod v) := by
    exact ((measurePreserving_prodAssoc μ v v).symm
      (MeasurableEquiv.prodAssoc : (ℝ × R3) × R3 ≃ᵐ ℝ × R3 × R3)).comp
      ((MeasurePreserving.id μ).prod hshift)
  have hDom : Integrable (fun p : (ℝ × R3) × R3 =>
      M * yukawaGaussian k p.1.1 p.1.2 * ‖f p.2‖) ((μ.prod v).prod v) :=
    ((integrable_yukawaGaussian_prod hk).const_mul M).mul_prod hf.norm
  have hFi : Integrable (Function.uncurry F) (μ.prod (v.prod v)) := by
    refine (hT.integrable_comp_of_integrable hDom).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hf₁ : AEStronglyMeasurable
          (fun p : ℝ × (R3 × R3) => star (f p.2.1)) (μ.prod (v.prod v)) :=
        (hf.aestronglyMeasurable.star.comp_fst (ν := v)).comp_snd (μ := μ)
      have hf₂ : AEStronglyMeasurable
          (fun p : ℝ × (R3 × R3) => f p.2.2) (μ.prod (v.prod v)) :=
        (hf.aestronglyMeasurable.comp_snd (μ := v)).comp_snd (μ := μ)
      dsimp only [Function.uncurry, F]
      exact (hf₁.mul ((show Measurable (fun p : ℝ × (R3 × R3) =>
        (yukawaGaussian k p.1 (p.2.1 - p.2.2) : ℂ)) by
          unfold yukawaGaussian; fun_prop).aestronglyMeasurable)).mul hf₂
    · have hn : 0 ≤ yukawaGaussian k p.1 (p.2.1 - p.2.2) := by unfold yukawaGaussian; positivity
      simp only [Function.uncurry, F, Function.comp_apply, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM _) hn) (norm_nonneg _)
  have hdiag : ∀ᵐ p : R3 × R3 ∂(v.prod v), p.1 - p.2 ≠ 0 := by
    have hne : ∀ᵐ x : R3 ∂v, x ≠ 0 := by rw [ae_iff]; simp [v]
    exact hshift.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst (μ := v) (ν := v)).ae hne)
  let c := 2 / Real.sqrt Real.pi
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hQ : (∫ p : R3 × R3, star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) *
      f p.2 ∂(v.prod v)) = (c : ℂ) * ∫ s, ∫ p, F s p ∂(v.prod v) ∂μ := by
    rw [integral_integral_swap hFi, ← integral_const_mul]
    refine integral_congr_ae (hdiag.mono fun p hp => ?_)
    change star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * f p.2 =
      (c : ℂ) * ∫ s in Ioi (0 : ℝ), F s p
    rw [yukawaKernel_eq_gaussian hk hp, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [F, integral_const_mul, integral_mul_const, c]
    ring
  rw [hQ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hR : Integrable (fun s => ∫ p, F s p ∂(v.prod v)) μ := hFi.integral_prod_left
  refine mul_nonneg hc ?_
  change 0 ≤ Complex.reCLM (∫ s, ∫ p, F s p ∂(v.prod v) ∂μ)
  rw [← Complex.reCLM.integral_comp_comm hR]
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
    yukawaGaussian_quadratic_nonneg hs hf)

/-- Real polarization of the complex Yukawa pairing. -/
def yukawaPair (k : ℝ) (f g : R3 → ℂ) : ℝ :=
  (∫ p : R3 × R3, star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) *
    g p.2 ∂(volume.prod volume)).re

private lemma integrable_yukawaPair {k : ℝ} (hk : 0 < k)
    {f g : R3 → ℂ} (hf : Integrable f) (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun p : R3 × R3 => star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) *
      g p.2) (volume.prod volume) := by
  let v : Measure R3 := volume
  have hK := integrable_yukawaKernel hk
  have hShift : MeasurePreserving (fun p : R3 × R3 => (p.1, p.1 - p.2))
      (v.prod v) (v.prod v) := by
    simpa only [Function.comp_def, Prod.map_apply, id_eq, neg_sub] using
      ((MeasurePreserving.id v).prod (Measure.measurePreserving_neg v)).comp
        (measurePreserving_prod_sub v v)
  have hDom := hShift.integrable_comp_of_integrable (hf.norm.mul_prod (hK.mul_const M))
  refine hDom.mono' ?_ (ae_of_all _ fun p => ?_)
  · have hKm : Measurable (fun p : R3 × R3 => (yukawaKernel k (p.1 - p.2) : ℂ)) := by
      unfold yukawaKernel
      fun_prop
    exact (hf.aestronglyMeasurable.star.comp_fst.mul hKm.aestronglyMeasurable).mul hg.comp_snd
  · simp only [Function.comp_apply, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ yukawaKernel k (p.1 - p.2) by unfold yukawaKernel; positivity)]
    rw [mul_assoc]
    gcongr
    · unfold yukawaKernel; positivity
    · exact hM _

private lemma yukawaKernel_neg (k : ℝ) (x : R3) : yukawaKernel k (-x) = yukawaKernel k x := by
  simp only [yukawaKernel, norm_neg]

theorem yukawaPair_comm (k : ℝ) (f g : R3 → ℂ) : yukawaPair k f g = yukawaPair k g f := by
  unfold yukawaPair
  rw [← integral_prod_swap (fun p : R3 × R3 =>
    star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * g p.2)]
  have hPoint (p : R3 × R3) :
      star (f p.2) * (yukawaKernel k (p.2 - p.1) : ℂ) * g p.1 =
        (starRingEnd ℂ) (star (g p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * f p.2) := by
    rw [← neg_sub, yukawaKernel_neg, map_mul, map_mul, Complex.conj_ofReal]
    change star (f p.2) * (yukawaKernel k (p.1 - p.2) : ℂ) * g p.1 =
      star (star (g p.1)) * (yukawaKernel k (p.1 - p.2) : ℂ) * star (f p.2)
    rw [star_star]
    ring
  change (∫ p : R3 × R3, star (f p.2) * (yukawaKernel k (p.2 - p.1) : ℂ) * g p.1
    ∂(volume.prod volume)).re = _
  simp_rw [hPoint]
  rw [integral_conj, Complex.conj_re]

private theorem yukawaPair_add_smul {k : ℝ} (hk : 0 < k)
    {f g h : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    {M N : ℝ} (hgB : ∀ x, ‖g x‖ ≤ M) (hhB : ∀ x, ‖h x‖ ≤ N) (t : ℝ) :
    yukawaPair k f (g + t • h) = yukawaPair k f g + t * yukawaPair k f h := by
  unfold yukawaPair
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add]
  have hSwap (p : R3 × R3) :
      star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * ((t : ℂ) * h p.2) =
        (t : ℂ) * (star (f p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * h p.2) := by ring
  simp_rw [hSwap]
  rw [integral_add (integrable_yukawaPair hk hf hg.aestronglyMeasurable hgB)
    ((integrable_yukawaPair hk hf hh.aestronglyMeasurable hhB).const_mul _), integral_const_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Cauchy–Schwarz for bounded integrable data in the screened kernel pairing. -/
theorem yukawaPair_sq_le {k : ℝ} (hk : 0 < k)
    {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    {M N : ℝ} (hfB : ∀ x, ‖f x‖ ≤ M) (hgB : ∀ x, ‖g x‖ ≤ N) :
    (yukawaPair k f g) ^ 2 ≤ yukawaPair k f f * yukawaPair k g g := by
  have hPoly (t : ℝ) :
      0 ≤ yukawaPair k g g * t ^ 2 + (2 * yukawaPair k f g) * t + yukawaPair k f f := by
    have hfi : Integrable (f + t • g) := hf.add (hg.smul t)
    have hBd (x : R3) : ‖(f + t • g) x‖ ≤ M + |t| * N := by
      calc
        _ ≤ ‖f x‖ + ‖t • g x‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exacts [hfB _, hgB _]
    have hQ : 0 ≤ yukawaPair k (f + t • g) (f + t • g) :=
      yukawaKernel_quadratic_nonneg hk hfi hBd
    rw [yukawaPair_add_smul hk hfi hf hg hfB hgB, yukawaPair_comm k (f + t • g) f,
      yukawaPair_comm k (f + t • g) g, yukawaPair_add_smul hk hf hf hg hfB hgB,
      yukawaPair_add_smul hk hg hf hg hfB hgB, yukawaPair_comm k g f] at hQ
    convert hQ using 1
    ring
  have hDisc := discrim_le_zero (fun t => by simpa only [pow_two] using hPoly t)
  unfold discrim at hDisc
  nlinarith only [hDisc]

/-- Pairing a bounded integrable source against the differential image of a test
reduces to an ordinary local inner product. -/
theorem yukawaPair_screenedSource {k : ℝ} (hk : 0 < k)
    {f u : R3 → ℂ} (hf : Integrable f) (hu : IsTest u) :
    yukawaPair k f (screenedSource k u) = 4 * Real.pi * ∫ x, inner ℝ (f x) (u x) := by
  let F := screenedSource k u
  have hF := isTest_screenedSource k hu
  obtain ⟨M, hM⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  obtain ⟨N, hN⟩ := hu.compact.exists_bound_of_continuous hu.smooth.continuous
  have hI : Integrable (fun x => star (f x) * u x) := by
    refine (hf.norm.mul_const N).mono' (hf.aestronglyMeasurable.star.mul
      hu.smooth.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hN x) (norm_nonneg _)
  unfold yukawaPair
  rw [integral_prod _ (integrable_yukawaPair hk hf hF.smooth.continuous.aestronglyMeasurable hM)]
  have hAt (x : R3) :
      (∫ y, star (f x) * (yukawaKernel k (x - y) : ℂ) * F y) =
        (4 * Real.pi : ℝ) • (star (f x) * u x) := by
    simp_rw [mul_assoc, integral_const_mul]
    have hConv : (∫ y, (yukawaKernel k (x - y) : ℂ) * F y) = (4 * Real.pi : ℝ) • u x := by
      rw [← integral_sub_left_eq_self _ volume x]
      simpa only [sub_sub_self, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
        Pi.smul_apply] using congrFun (yukawa_convolution_screenedSource hk hu) x
    rw [hConv]
    simp only [Complex.real_smul]
    ring
  change (∫ x, ∫ y, star (f x) * (yukawaKernel k (x - y) : ℂ) * F y).re = _
  simp_rw [hAt, Complex.real_smul]
  rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (star (f x) * u x).re = inner ℝ (f x) (u x)
  rw [Complex.inner, mul_comm]
  rfl

/-- The screened operator pairing on its compact smooth source yields the shifted
kinetic energy with the exact Yukawa normalization. -/
theorem yukawaPair_screenedSource_self {k : ℝ} (hk : 0 < k)
    {u : R3 → ℂ} (hu : IsTest u) :
    yukawaPair k (screenedSource k u) (screenedSource k u) =
      (4 * Real.pi) * ((∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + k ^ 2 * ∫ x, ‖u x‖ ^ 2) := by
  have hF := isTest_screenedSource k hu
  rw [yukawaPair_screenedSource hk (hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact) hu]
  congr 1
  simp only [screenedSource, Pi.sub_apply, Pi.smul_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hu₂ : Integrable (fun x => ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu.memLp.aestronglyMeasurable).mp hu.memLp
  have huΔ : Integrable (fun x => inner ℝ (Δ u x) (u x)) :=
    integrable_inner_of_memLp hu.laplacian.memLp hu.memLp
  rw [integral_sub (hu₂.const_mul _) huΔ, integral_const_mul, integral_finsetSum _ (fun a _ =>
    hu.integrable_partialDeriv_sq a)]
  have hIBP := hu.hasH2Laplacian_of_compact.integral_inner_laplacian hu.compact
  linarith only [hIBP]

private theorem referenceKernel_finite : (∫⁻ x, katoReferenceKernel x) < (⊤ : ℝ≥0∞) := by
  have hN : ∀ᵐ x : R3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hI : Integrable (fun x : R3 => Real.exp (-(‖x‖ / 2))) := by
    refine ((integrable_yukawaKernel (k := 1 / 4) (by norm_num)).const_mul 4).mono'
      (by fun_prop) (hN.mono fun x hx => ?_)
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), yukawaKernel, ← mul_div_assoc,
      le_div_iff₀ hr, show -(1 / 4 : ℝ) * ‖x‖ = -(‖x‖ / 2) + ‖x‖ / 4 by ring, Real.exp_add]
    calc
      _ ≤ Real.exp (-(‖x‖ / 2)) * (4 * Real.exp (‖x‖ / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (‖x‖ / 4)]) (Real.exp_nonneg _)
      _ = _ := by ring
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).1 hI.2

/-- At every admissible screening parameter, the Kato hypothesis gives a finite
uniform Yukawa row bound. -/
theorem InGlobalKatoClass.exists_uniformScreenedIntegral {v : R3 → ℝ}
    (hv : InGlobalKatoClass v) {k : ℝ} (hk : 1 ≤ k) :
    ∃ C : ℝ≥0∞, C < (⊤ : ℝ≥0∞) ∧ ∀ a, screenedKatoIntegral v k a ≤ C := by
  obtain ⟨δ, hδ, hN⟩ := hv.exists_uniformLocalKatoBound zero_lt_one
  let w := hv.1.mk v
  have hwm := hv.1.stronglyMeasurable_mk
  have he := hv.1.ae_eq_mk
  let V (y : R3) := ENNReal.ofReal |w y|
  have hV : Measurable V := hwm.measurable.abs.ennreal_ofReal
  have hnear (a : R3) :
      (∫⁻ y in Metric.ball a δ, ENNReal.ofReal (|w y| / dist a y)) ≤ 1 := by
    have h := lintegral_congr_ae ((ae_restrict_of_ae (s := Metric.ball a δ) he).mono fun y hy =>
      congrArg (fun z : ℝ => ENNReal.ofReal (|z| / dist a y)) hy)
    rw [← h]
    simpa using hN a
  have hmass (a : R3) : (∫⁻ y in Metric.ball a (δ / 2), V y) ≤ ENNReal.ofReal δ := by
    refine (lintegral_mono_set (Metric.ball_subset_ball (half_le_self hδ.le))).trans ?_
    exact (lintegral_abs_ball_le_kato hwm.aestronglyMeasurable hδ a).trans
      (by simpa using mul_le_mul' (le_refl (ENNReal.ofReal δ)) (hnear a))
  let B := (volume : Measure R3) (Metric.ball (0 : R3) (δ / 2))
  have hB : B ≠ 0 := (Metric.measure_ball_pos volume 0 (half_pos hδ)).ne'
  have hBtop : B ≠ (⊤ : ℝ≥0∞) := measure_ball_lt_top.ne
  let J := ∫⁻ x, katoReferenceKernel x
  let A := ENNReal.ofReal (Real.exp (-k * δ / 4) / δ) * (ENNReal.ofReal δ * J)
  have hA : A ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top referenceKernel_finite.ne)
  refine ⟨1 + A / B, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩, fun a => ?_⟩
  · rw [lt_top_iff_ne_top, div_eq_mul_inv]
    exact ENNReal.mul_ne_top hA (ENNReal.inv_ne_top.2 hB)
  · have hchange : screenedKatoIntegral v k a = ∫⁻ y, V y * katoScreenedKernel k (dist a y) :=
      lintegral_congr_ae (he.mono fun y hy => by dsimp only [V]; rw [hy])
    have hnear' : (∫⁻ y in Metric.ball a δ, V y * katoScreenedKernel k (dist a y)) ≤ 1 := by
      refine (lintegral_mono fun y => ?_).trans (hnear a)
      unfold V katoScreenedKernel
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) dist_nonneg))) dist_nonneg
    have hfar : (∫⁻ y in (Metric.ball a δ)ᶜ, V y * katoScreenedKernel k (dist a y)) ≤ A / B := by
      have hSet : (Metric.ball a δ)ᶜ = {y | δ ≤ dist a y} := by
        ext y
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm y a, not_lt]
        rfl
      rw [hSet, ENNReal.le_div_iff_mul_le (Or.inl hB) (Or.inl hBtop)]
      exact screenedKatoTail_ballAverage hV hδ hmass hk a
    rw [hchange, ← lintegral_add_compl _ measurableSet_ball]
    exact add_le_add hnear' hfar

private theorem inner_weight_test (a : ℝ) (z : ℂ) :
    inner ℝ (a • z) z = a * ‖z‖ ^ 2 := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- The full uniform global Kato hypothesis supplies free screened duality for every
screening parameter and every compact smooth complex test. -/
theorem InGlobalKatoClass.screenedFreeFormDuality {v : R3 → ℝ} (hv : InGlobalKatoClass v) :
    ScreenedFreeFormDuality v := by
  intro k hk u hu
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  let vol : Measure R3 := volume
  let V (x : R3) := ENNReal.ofReal |v x|
  let μ := vol.withDensity V
  let K (x y : R3) := katoScreenedKernel k (dist x y)
  let D := ∫⁻ x, ∫⁻ y, K x y * ENNReal.ofReal (‖u x‖ * ‖u y‖) ∂μ ∂μ
  let E := (∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + k ^ 2 * ∫ x, ‖u x‖ ^ 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hV : AEMeasurable V vol := by
    simpa only [V, Real.norm_eq_abs] using hv.1.norm.aemeasurable.ennreal_ofReal
  have hK : Measurable (Function.uncurry K) := by unfold Function.uncurry K katoScreenedKernel; fun_prop
  have hU : Continuous (fun x => ‖u x‖ ^ 2) := hu.smooth.continuous.norm.pow 2
  have hUs : HasCompactSupport (fun x => ‖u x‖ ^ 2) :=
    hu.compact.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hI : Integrable (fun x => |v x| * ‖u x‖ ^ 2) :=
    integrable_mul_of_bounded hv.locallyIntegrable_abs (hU.memLp_of_hasCompactSupport hUs) hUs
  obtain ⟨C, hC, hRow⟩ := hv.exists_uniformScreenedIntegral hk
  have hRow' (x : R3) : (∫⁻ y, K x y ∂μ) ≤ C := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hV (hK.of_uncurry_left.aemeasurable)]
    exact hRow x
  have hMass : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∫ x, |v x| * ‖u x‖ ^ 2) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hV hU.measurable.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => by positivity)]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (abs_nonneg _)).symm
  have hFin : D ≠ (⊤ : ℝ≥0∞) := by
    have hSchur := symmetricKernel_quadratic_le_of_rows μ hK (fun x y => by simp [K, dist_comm])
      hRow' hu.smooth.continuous.norm.measurable
    rw [hMass] at hSchur
    exact ((lt_of_le_of_lt hSchur (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)) :
      D < (⊤ : ℝ≥0∞)).ne
  let F := screenedSource k u
  have hF := isTest_screenedSource k hu
  have hFi : Integrable F := hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact
  obtain ⟨NF, hNF⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  obtain ⟨NU, hNU⟩ := hu.compact.exists_bound_of_continuous hu.smooth.continuous
  let a (n : ℕ) (x : R3) := min |v x| (n : ℝ)
  let f (n : ℕ) (x : R3) := a n x • u x
  have ha₀ (n : ℕ) (x : R3) : 0 ≤ a n x := le_min (abs_nonneg _) (Nat.cast_nonneg _)
  have haV (n : ℕ) (x : R3) : a n x ≤ |v x| := min_le_left _ _
  have haN (n : ℕ) (x : R3) : a n x ≤ n := min_le_right _ _
  have hNorm (n : ℕ) (x : R3) : ‖f n x‖ = a n x * ‖u x‖ := by
    unfold f
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha₀ _ _)]
  have hfB (n : ℕ) (x : R3) : ‖f n x‖ ≤ (n : ℝ) * NU := by
    rw [hNorm]
    exact mul_le_mul (haN _ _) (hNU _) (norm_nonneg _) (Nat.cast_nonneg _)
  have haM (n : ℕ) : AEStronglyMeasurable (a n) vol := by
    have hAbs : AEMeasurable (fun x => |v x|) vol := hv.1.aemeasurable.abs
    exact (hAbs.min aemeasurable_const).aestronglyMeasurable
  have hfI (n : ℕ) : Integrable (f n) := by
    have hUi : Integrable u vol := hu.smooth.continuous.integrable_of_hasCompactSupport hu.compact
    refine (hUi.norm.const_mul (n : ℝ)).mono' ((haM n).smul
      hu.smooth.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [hNorm]
    exact mul_le_mul_of_nonneg_right (haN _ _) (norm_nonneg _)
  have hBound (n : ℕ) : yukawaPair k (f n) (f n) ≤ D.toReal := by
    let Q (p : R3 × R3) := star (f n p.1) * (yukawaKernel k (p.1 - p.2) : ℂ) * f n p.2
    have hQ : Integrable Q (vol.prod vol) :=
      integrable_yukawaPair hk₀ (hfI n) (hfI n).aestronglyMeasurable (hfB n)
    have hA : (∫ p : R3 × R3, ‖Q p‖ ∂(vol.prod vol)) =
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖Q (x, y)‖ ∂vol ∂vol).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hQ.norm.aestronglyMeasurable,
        lintegral_prod _ hQ.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hD : D = ∫⁻ x, ∫⁻ y, V x * (V y * (K x y *
        ENNReal.ofReal (‖u x‖ * ‖u y‖))) ∂vol ∂vol := by
      have hM : Measurable (Function.uncurry fun x y => K x y *
          ENNReal.ofReal (‖u x‖ * ‖u y‖)) :=
        hK.mul ((hu.smooth.continuous.norm.measurable.comp measurable_fst).mul
          (hu.smooth.continuous.norm.measurable.comp measurable_snd)).ennreal_ofReal
      have hOuter : AEMeasurable (fun x =>
          ∫⁻ y, K x y * ENNReal.ofReal (‖u x‖ * ‖u y‖) ∂μ) vol :=
        (hM.lintegral_prod_right' (ν := μ)).aemeasurable
      unfold D
      rw [lintegral_withDensity_eq_lintegral_mul₀ hV hOuter]
      refine lintegral_congr fun x => ?_
      have hInner : AEMeasurable (fun y =>
          K x y * ENNReal.ofReal (‖u x‖ * ‖u y‖)) vol := hM.of_uncurry_left.aemeasurable
      rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul₀ hV hInner]
      exact (lintegral_const_mul'' _ (hV.mul hInner)).symm
    have hDom : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖Q (x, y)‖ ∂vol ∂vol) ≤ D := by
      rw [hD]
      refine lintegral_mono fun x => lintegral_mono fun y => ?_
      have hPos : 0 ≤ yukawaKernel k (x - y) := by unfold yukawaKernel; positivity
      simp only [Q, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hPos, hNorm]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (ha₀ _ _) (norm_nonneg _)) hPos),
        ENNReal.ofReal_mul (mul_nonneg (ha₀ _ _) (norm_nonneg _)),
        ENNReal.ofReal_mul (ha₀ _ _), ENNReal.ofReal_mul (ha₀ _ _),
        ENNReal.ofReal_mul (norm_nonneg (u x))]
      have hKey : ENNReal.ofReal (yukawaKernel k (x - y)) = K x y := by
        dsimp only [K]
        rw [yukawaKernel, katoScreenedKernel, dist_eq_norm]
      rw [hKey]
      have hx : ENNReal.ofReal (a n x) ≤ V x := ENNReal.ofReal_le_ofReal (haV _ _)
      have hy : ENNReal.ofReal (a n y) ≤ V y := ENNReal.ofReal_le_ofReal (haV _ _)
      calc
        _ = ENNReal.ofReal (a n x) * (ENNReal.ofReal (a n y) *
              (K x y * (ENNReal.ofReal ‖u x‖ * ENNReal.ofReal ‖u y‖))) := by simp [mul_assoc, mul_comm, mul_left_comm]
        _ ≤ _ := mul_le_mul' hx (mul_le_mul' hy le_rfl)
    calc
      yukawaPair k (f n) (f n) ≤ ‖∫ p : R3 × R3, Q p ∂(vol.prod vol)‖ := Complex.re_le_norm _
      _ ≤ ∫ p : R3 × R3, ‖Q p‖ ∂(vol.prod vol) := norm_integral_le_integral_norm _
      _ ≤ D.toReal := hA ▸ ENNReal.toReal_mono hFin hDom
  have hTrunc (n : ℕ) : (∫ x, a n x * ‖u x‖ ^ 2) ^ 2 ≤ E * D.toReal := by
    have hq := yukawaPair_sq_le hk₀ (hfI n) hFi (hfB n) hNF
    rw [yukawaPair_screenedSource hk₀ (hfI n) hu, yukawaPair_screenedSource_self hk₀ hu] at hq
    simp_rw [f, inner_weight_test] at hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_right (hBound n)
      (show 0 ≤ (4 * Real.pi) * E by positivity))
    have hπ : 0 < (4 * Real.pi : ℝ) := by positivity
    have hπ₁ : 1 ≤ (4 * Real.pi : ℝ) := by linarith [Real.pi_gt_three]
    have hCanc : (4 * Real.pi) * (∫ x, a n x * ‖u x‖ ^ 2) ^ 2 ≤ E * D.toReal := by
      apply (mul_le_mul_iff_right₀ hπ).mp
      calc
        _ = ((4 * Real.pi) * ∫ x, a n x * ‖u x‖ ^ 2) ^ 2 := by ring
        _ ≤ D.toReal * ((4 * Real.pi) * E) := hq'
        _ = _ := by ring
    exact (le_mul_of_one_le_left (sq_nonneg _) hπ₁).trans hCanc
  have hLim : Tendsto (fun n : ℕ => ∫ x, a n x * ‖u x‖ ^ 2)
      atTop (𝓝 (∫ x, |v x| * ‖u x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (haM n).mul hU.aestronglyMeasurable) hI (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (ha₀ _ _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (haV _ _) (sq_nonneg _)
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge |v x|
      filter_upwards [eventually_ge_atTop m] with n hn
      change |v x| * ‖u x‖ ^ 2 = min |v x| (n : ℝ) * ‖u x‖ ^ 2
      rw [min_eq_left (hm.trans (Nat.cast_le.mpr hn))]
  exact le_of_tendsto (hLim.pow 2) (Eventually.of_forall hTrunc)

/-- Global Kato potentials have infinitesimal kinetic form bound. -/
theorem InGlobalKatoClass.inInfinitesimalClass {v : R3 → ℝ} (hv : InGlobalKatoClass v) :
    InInfinitesimalClass v :=
  hv.inInfinitesimalClass_of_screenedDuality hv.screenedFreeFormDuality

end MolecularGround.Fractional
