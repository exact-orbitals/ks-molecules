module

public import MolecularGround.Analysis.RadialWeight

/-!
# Weights in the far region

Tools for a weight that depends on the electrons that leave: its derivatives, a smooth extension of
the weight `D|X| + f(X) + κ log |X|`, the change of a weighted gradient with the weight, and the
integrals of functions that vanish outside a closed set.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

section Change

variable {v : Config n → ℂ} {dv : Fin n × Fin 3 → Config n → ℂ} {F ℓ : Config n → ℝ} {x : Config n}

/-- The gradient of `e^(F + ℓ) v` in terms of the gradient of `e^F v`. -/
lemma weightedGradient_add (hF : DifferentiableAt ℝ F x) (hℓ : DifferentiableAt ℝ ℓ x)
    (i : Fin n × Fin 3) : weightedGradient (fun y => F y + ℓ y) v dv i x =
      Real.exp (ℓ x) • (weightedGradient F v dv i x +
        partialDeriv i ℓ x • Real.exp (F x) • v x) := by
  simp only [weightedGradient, partialDeriv_add hF hℓ, Real.exp_add]
  module

lemma weightedGradient_congr {G : Config n → ℝ} (h : F =ᶠ[𝓝 x] G) (i : Fin n × Fin 3) :
    weightedGradient F v dv i x = weightedGradient G v dv i x := by
  simp only [weightedGradient, partialDeriv, h.fderiv_eq, h.self_of_nhds]

/-- The gradient of `e^F v` is bounded by the gradient of `e^(F + ℓ) v`. -/
lemma norm_sq_weightedGradient_le (hF : DifferentiableAt ℝ F x) (hℓ : DifferentiableAt ℝ ℓ x)
    (i : Fin n × Fin 3) : Real.exp (ℓ x) ^ 2 * ‖weightedGradient F v dv i x‖ ^ 2 ≤
      2 * ‖weightedGradient (fun y => F y + ℓ y) v dv i x‖ ^ 2 +
        2 * (partialDeriv i ℓ x ^ 2 * ‖Real.exp (F x + ℓ x) • v x‖ ^ 2) := by
  have h1 : Real.exp (ℓ x) • weightedGradient F v dv i x =
      weightedGradient (fun y => F y + ℓ y) v dv i x -
        partialDeriv i ℓ x • Real.exp (F x + ℓ x) • v x := by
    rw [weightedGradient_add hF hℓ, Real.exp_add]
    module
  have h2 := norm_sub_le (weightedGradient (fun y => F y + ℓ y) v dv i x)
    (partialDeriv i ℓ x • Real.exp (F x + ℓ x) • v x)
  rw [← h1, norm_smul, norm_smul (partialDeriv i ℓ x), Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs] at h2
  calc _ = (Real.exp (ℓ x) * ‖weightedGradient F v dv i x‖) ^ 2 := by ring
    _ ≤ (‖weightedGradient (fun y => F y + ℓ y) v dv i x‖ +
        |partialDeriv i ℓ x| * ‖Real.exp (F x + ℓ x) • v x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    _ ≤ _ := by
      rw [← sq_abs (partialDeriv i ℓ x)]
      nlinarith [sq_nonneg (‖weightedGradient (fun y => F y + ℓ y) v dv i x‖ -
        |partialDeriv i ℓ x| * ‖Real.exp (F x + ℓ x) • v x‖)]

/-- The real and the imaginary part of a vector. -/
def reV (z : Fin n × Fin 3 → ℂ) : Config n := WithLp.toLp 2 fun i => (z i).re

@[inherit_doc reV]
def imV (z : Fin n × Fin 3 → ℂ) : Config n := WithLp.toLp 2 fun i => (z i).im

/-- The square of the drift in real and imaginary parts. -/
lemma norm_sq_weightedDrift (F : Config n → ℝ) (v : Config n → ℂ)
    (dv : Fin n × Fin 3 → Config n → ℂ) (x : Config n) :
    ‖weightedDrift F v dv x‖ ^ 2 =
      (fderiv ℝ F x (reV fun i => weightedGradient F v dv i x) +
        1 / 2 * Δ F x * (Real.exp (F x) • v x).re) ^ 2 +
      (fderiv ℝ F x (imV fun i => weightedGradient F v dv i x) +
        1 / 2 * Δ F x * (Real.exp (F x) • v x).im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, fderiv_apply_eq_sum, fderiv_apply_eq_sum,
    weightedDrift]
  simp only [reV, imV, Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ (partialDeriv i F x),
    Finset.sum_congr rfl fun i _ => mul_comm _ (partialDeriv i F x)]
  ring

/-- The part of a vector that belongs to the electrons that leave. -/
lemma sum_norm_sq_leaving (e : Division n m q) (z : Fin n × Fin 3 → ℂ) :
    ∑ p : Fin m × Fin 3, ‖z (e (.inl p.1), p.2)‖ ^ 2 =
      ‖e.leaving (reV z)‖ ^ 2 + ‖e.leaving (imV z)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  change _ = (z (e (.inl p.1), p.2)).re ^ 2 + (z (e (.inl p.1), p.2)).im ^ 2
  ring

end Change

section Leaving

variable {e : Division n m q} {g : Config m → ℝ}

lemma norm_leaving_le (e : Division n m q) (x : Config n) : ‖e.leaving x‖ ≤ ‖x‖ := by
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  rw [e.norm_sq_eq x]
  linarith [sq_nonneg ‖e.staying x‖]

lemma norm_staying_le (e : Division n m q) (x : Config n) : ‖e.staying x‖ ≤ ‖x‖ := by
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 ?_
  rw [e.norm_sq_eq x]
  linarith [sq_nonneg ‖e.leaving x‖]

/-- The derivatives of a function do not grow under composition with a linear map of norm one. -/
lemma norm_iteratedFDeriv_comp_le {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {L : E →L[ℝ] E'} (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {g : E' → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => g (L y)) x‖ ≤ ‖iteratedFDeriv ℝ j g (L x)‖ := by
  have h1 := L.iteratedFDeriv_comp_right (i := j) hg x (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (L.opNorm_le_bound zero_le_one fun y => ?_))
  rw [one_mul]
  exact hL y

lemma fderiv_leaving (hg : ContDiff ℝ ∞ g) (x w : Config n) :
    fderiv ℝ (fun y => g (e.leaving y)) x w = fderiv ℝ g (e.leaving x) (e.leaving w) := by
  have h1 : HasFDerivAt (fun y => g (e.leavingL y)) ((fderiv ℝ g (e.leavingL x)).comp e.leavingL)
      x := (hg.differentiable (by simp) _).hasFDerivAt.comp x e.leavingL.hasFDerivAt
  exact congrArg (fun A => A w) h1.fderiv

lemma secondAlong_leaving (hg : ContDiff ℝ ∞ g) (x w : Config n) :
    secondAlong (fun y => g (e.leaving y)) x w = secondAlong g (e.leaving x) (e.leaving w) :=
  secondAlong_comp_clm e.leavingL (hg.contDiffAt.of_le (by simp)) w

lemma contDiff_leaving (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => g (e.leaving x) :=
  hg.comp e.leavingL.contDiff

/-- A weight that depends on the electrons that leave has no force on the others. -/
lemma staying_gradient_leaving (hg : ContDiff ℝ ∞ g) (x : Config n) :
    e.staying (∇ (fun y => g (e.leaving y)) x) = 0 := by
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  have h1 : fderiv ℝ (fun y => g (e.leaving y)) x
      (e.join 0 (e.staying (∇ (fun y => g (e.leaving y)) x))) = 0 := by
    rw [fderiv_leaving hg, e.leaving_join, map_zero]
  rwa [← inner_gradient_left, e.inner_eq, e.leaving_join, e.staying_join, inner_zero_right,
    zero_add] at h1

end Leaving

lemma norm_gradient_eq (F : Config n → ℝ) (x : Config n) :
    ‖∇ F x‖ = ‖iteratedFDeriv ℝ 1 F x‖ := by
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

/-- A smooth function that is equal to the weight in the electrons that leave where `|X| > R/2`. -/
lemma exists_radialWeight_extension {f : Config m → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (D κ : ℝ)
    {R : ℝ} (hR : 0 < R) : ∃ g : Config m → ℝ, ContDiff ℝ ∞ g ∧
      ∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D κ f := by
  obtain ⟨g, hg, h⟩ := exists_smooth_extension (contDiffOn_radialWeight (D := D) (κ := κ) hf)
    (half_pos hR)
  refine ⟨g, hg, fun X hX => ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show X ∈ {Y : Config m | R / 2 < ‖Y‖} by
      change R / 2 < ‖X‖
      linarith)] with Y hY using h Y hY

/-- The derivatives of the weight in the far region. -/
lemma exists_farWeight_bound (m : ℕ) (D κ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n q : ℕ) (e : Division n m q) (c a δ R : ℝ) (f g : Config m → ℝ), δ ≤ 1 → 1 ≤ R →
      ContDiffOn ℝ ∞ f {0}ᶜ → ContDiff ℝ ∞ g →
      (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D κ f) → ∀ x ∈ farRegion e c a δ R f,
      ∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j (fun y => g (e.leaving y)) x‖ ≤
        C * ‖e.leaving x‖ ^ (1 - j : ℤ) := by
  obtain ⟨C, hC, h⟩ := exists_radialWeight_bound m D κ
  refine ⟨C, hC, fun n q e c a δ R f g hδ hR hf hg hfg x hx j hj => ?_⟩
  refine (norm_iteratedFDeriv_comp_le (L := e.leavingL) (norm_leaving_le e) hg j x).trans ?_
  rw [e.leavingL_apply, ((hfg _ hx.1).iteratedFDeriv ℝ j).self_of_nhds]
  exact h f δ _ (hR.trans hx.1) hδ hf j hj (hx.2.2.2.2 j hj)

/-- The derivatives of `κ log |X|`. -/
lemma sum_partialDeriv_log_sq (e : Division n m q) (κ : ℝ) {x : Config n}
    (hx : e.leaving x ≠ 0) :
    DifferentiableAt ℝ (fun y => κ * Real.log ‖e.leaving y‖) x ∧
      ∑ i, partialDeriv i (fun y => κ * Real.log ‖e.leaving y‖) x ^ 2 ≤
        κ ^ 2 / ‖e.leaving x‖ ^ 2 := by
  have hr : 0 < ‖e.leaving x‖ := norm_pos_iff.2 hx
  have h1 : HasFDerivAt (fun y => ‖e.leaving y‖)
      ((fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)).comp e.leavingL) x :=
    ((contDiffAt_norm (n := 1) ℝ hx).differentiableAt (by simp)).hasFDerivAt.comp x
      e.leavingL.hasFDerivAt
  have h2 := (h1.log hr.ne').const_mul κ
  refine ⟨h2.differentiableAt, ?_⟩
  rw [sum_partialDeriv_sq, norm_gradient_eq, norm_iteratedFDeriv_one, h2.fderiv]
  have h3 : ‖κ • ‖e.leaving x‖⁻¹ •
      (fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)).comp e.leavingL‖ ≤
        |κ| / ‖e.leaving x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, e.leavingL_apply, smul_eq_mul,
      fderiv_norm_apply hx, Real.norm_eq_abs, abs_mul, abs_div, abs_norm, abs_inv]
    have h4 : |⟪e.leaving x, e.leaving w⟫_ℝ| / ‖e.leaving x‖ ≤ ‖w‖ := by
      rw [div_le_iff₀ hr, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_leaving_le e w) hr.le)
    calc _ ≤ |κ| * (‖e.leaving x‖⁻¹ * ‖w‖) := by gcongr
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
  rw [div_pow, sq_abs]

section Integrals

variable {s : Set (Config n)} {v lv : Config n → ℂ} {dv : Fin n × Fin 3 → Config n → ℂ}
  {mol : Molecule} {E : ℝ}

/-- The function `(H_n - E) v` vanishes almost everywhere outside a closed set that contains the
support of `v`. -/
lemma ae_shifted_eq_zero (h : HasH2Laplacian v dv lv) (hs : IsClosed s)
    (hv : ∀ x ∉ s, v x = 0) : ∀ᵐ x, x ∉ s → mol.shifted E v lv x = 0 := by
  filter_upwards [ae_eq_zero_of_weak_laplacian hs
    (h.memLp_laplacian.locallyIntegrable (by norm_num)) h.weak hv] with x hx hxs
  simp [Molecule.shifted, hx hxs, hv x hxs]

lemma eLpNorm_sq_eq_ofReal {α : Type*} [MeasureSpace α] {f : α → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  rw [← toReal_eLpNorm_sq hf, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

end Integrals

end MolecularGround
