module

public import MolecularGround.Analysis.FrameMonomials
public import MolecularGround.Analysis.LaplaceIntegrals
public import MolecularGround.Analysis.Pole
public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.Limits
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Schrödinger equation near a nucleus, tested with `e^{-κ|y|}` times a monomial

`u` solves `h u = F` near the origin, where `h = -½Δ - Z/|y| - V`. The test function
`e^{-κ|y|} χ X` with a cutoff `χ` and a monomial `X = ξ^i η^j t^k` is not smooth at the origin.
It is the limit of the functions with `(|y|² + ε²)^(1/2)` in place of `|y|`. The result
(`SolvesNear.moment_equation`) relates the integrals of `e^{-κ|y|} X u` and
`e^{-κ|y|} |y|⁻¹ X u`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- `h u = F` near the origin, in the weak sense, for `h = -½Δ - Z/|y| - V`. -/
def SolvesNear (Z : ℝ) (V : R3 → ℝ) (r : ℝ) (u F : R3 → ℂ) : Prop :=
  ∀ η : R3 → ℝ, IsTest η → (∀ y, r ≤ ‖y‖ → η y = 0) →
    ∫ y, (-(1 / 2) * Δ η y - (Z / ‖y‖ + V y) * η y) • u y = ∫ y, η y • F y

/-! ## Functions with a simple pole -/

variable {E : Type*} [NormedAddCommGroup E] {r C : ℝ}

lemma ae_ne_zero : ∀ᵐ y : R3, y ≠ 0 := by simp [ae_iff]

/-- A function with a simple pole at the origin and bounded support is in `L²`. -/
lemma memLp_of_le_inv {g : R3 → E} (hg : AEStronglyMeasurable g volume)
    (h : ∀ᵐ y, ‖g y‖ ≤ C * ‖y‖⁻¹) (h0 : ∀ y, r < ‖y‖ → g y = 0) : MemLp g 2 volume := by
  have h1 := (integral_rpow_norm_mul_exp (s := -2) (by norm_num) one_pos).1
  rw [memLp_two_iff_integrable_sq_norm hg]
  refine (h1.const_mul (C ^ 2 * Real.exp r)).mono (hg.norm.pow 2) ?_
  filter_upwards [h] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (by positivity))]
  rcases lt_or_ge r ‖y‖ with h2 | h2
  · rw [h0 y h2, norm_zero, zero_pow two_ne_zero]; positivity
  calc ‖g y‖ ^ 2 ≤ (C * ‖y‖⁻¹) ^ 2 := by gcongr
    _ = C ^ 2 * ‖y‖ ^ (-2 : ℝ) := by
        rw [mul_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_two, inv_pow]
    _ ≤ C ^ 2 * (Real.exp r * Real.exp (-(1 * ‖y‖))) * ‖y‖ ^ (-2 : ℝ) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by linarith))
    _ = _ := by ring

/-! ## The cutoff -/

/-- A cutoff as a function of `s = |y|²`: one for `s ≤ r²/2`, zero for `r² ≤ s`. -/
def cutoff (r s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s / r ^ 2)

/-- The first derivative of the cutoff. -/
def cutoff₁ (r : ℝ) : ℝ → ℝ := deriv (cutoff r)

/-- The second derivative of the cutoff. -/
def cutoff₂ (r : ℝ) : ℝ → ℝ := deriv (cutoff₁ r)

lemma contDiff_cutoff (r : ℝ) : ContDiff ℝ ∞ (cutoff r) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

lemma contDiff_cutoff₁ (r : ℝ) : ContDiff ℝ ∞ (cutoff₁ r) :=
  (contDiff_infty_iff_deriv.1 (contDiff_cutoff r)).2

lemma contDiff_cutoff₂ (r : ℝ) : ContDiff ℝ ∞ (cutoff₂ r) :=
  (contDiff_infty_iff_deriv.1 (contDiff_cutoff₁ r)).2

lemma hasDerivAt_cutoff (r s : ℝ) : HasDerivAt (cutoff r) (cutoff₁ r s) s :=
  ((contDiff_cutoff r).differentiable (by simp) s).hasDerivAt

lemma hasDerivAt_cutoff₁ (r s : ℝ) : HasDerivAt (cutoff₁ r) (cutoff₂ r s) s :=
  ((contDiff_cutoff₁ r).differentiable (by simp) s).hasDerivAt

lemma cutoff_nonneg (r s : ℝ) : 0 ≤ cutoff r s := Real.smoothTransition.nonneg _

lemma cutoff_le_one (r s : ℝ) : cutoff r s ≤ 1 := Real.smoothTransition.le_one _

lemma cutoff_eq_one (hr : 0 < r) {s : ℝ} (hs : s ≤ r ^ 2 / 2) : cutoff r s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 * s / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

lemma cutoff_eq_zero (hr : 0 < r) {s : ℝ} (hs : r ^ 2 ≤ s) : cutoff r s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 2 * s / r ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma deriv_eq_zero_of_eq {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ} (h : ∀ s ∈ U, f s = c)
    {s : ℝ} (hs : s ∈ U) : deriv f s = 0 := by
  have h1 : f =ᶠ[𝓝 s] fun _ => c := by
    filter_upwards [hU.mem_nhds hs] with x hx using h x hx
  rw [h1.deriv_eq, deriv_const]

lemma cutoff₁_eq_zero (hr : 0 < r) {s : ℝ} (hs : s < r ^ 2 / 2 ∨ r ^ 2 < s) : cutoff₁ r s = 0 := by
  rcases hs with hs | hs
  · exact deriv_eq_zero_of_eq isOpen_Iio (fun x hx => cutoff_eq_one hr (le_of_lt hx)) hs
  · exact deriv_eq_zero_of_eq isOpen_Ioi (fun x hx => cutoff_eq_zero hr (le_of_lt hx)) hs

lemma cutoff₂_eq_zero (hr : 0 < r) {s : ℝ} (hs : s < r ^ 2 / 2 ∨ r ^ 2 < s) : cutoff₂ r s = 0 := by
  rcases hs with hs | hs
  · exact deriv_eq_zero_of_eq isOpen_Iio (fun x hx => cutoff₁_eq_zero hr (.inl hx)) hs
  · exact deriv_eq_zero_of_eq isOpen_Ioi (fun x hx => cutoff₁_eq_zero hr (.inr hx)) hs

lemma exists_cutoff_bound (hr : 0 < r) :
    ∃ K, 0 ≤ K ∧ ∀ s, |cutoff₁ r s| ≤ K ∧ |cutoff₂ r s| ≤ K := by
  obtain ⟨K₁, h1⟩ := (isCompact_Icc (a := r ^ 2 / 2) (b := r ^ 2)).exists_bound_of_continuousOn
    (contDiff_cutoff₁ r).continuous.continuousOn
  obtain ⟨K₂, h2⟩ := (isCompact_Icc (a := r ^ 2 / 2) (b := r ^ 2)).exists_bound_of_continuousOn
    (contDiff_cutoff₂ r).continuous.continuousOn
  refine ⟨max 0 (max K₁ K₂), le_max_left _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (r ^ 2 / 2) (r ^ 2)
  · exact ⟨(h1 s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h2 s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have h3 : s < r ^ 2 / 2 ∨ r ^ 2 < s := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs; exact hs
    rw [cutoff₁_eq_zero hr h3, cutoff₂_eq_zero hr h3]
    simp

/-! ## The test function -/

/-- `4 s f'' + (4 m + 6) f'` for `f(s) = e^{-κ w} χ(s)` and `w = (s + ε²)^(1/2)`. -/
def radialPart (r κ m s w : ℝ) : ℝ :=
  Real.exp (-(κ * w)) * ((s * κ ^ 2 / w ^ 2 + s * κ / w ^ 3 - (2 * m + 3) * κ / w) * cutoff r s -
    4 * s * κ / w * cutoff₁ r s + 4 * s * cutoff₂ r s + (4 * m + 6) * cutoff₁ r s)

variable {𝓕 : Frame} {κ ε : ℝ}

/-- The radial factor of the test function. -/
def radialTest (r κ ε s : ℝ) : ℝ := Real.exp (-(κ * √(s + ε ^ 2))) * cutoff r s

/-- The Laplacian of a radial function times a monomial. -/
lemma laplacian_radial_smul_mono {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ s, 0 ≤ s → HasDerivAt f (f₁ s) s)
    (h2 : ∀ s, 0 ≤ s → HasDerivAt f₁ (f₂ s) s) (hf : ContDiff ℝ ∞ fun y : R3 => f (‖y‖ ^ 2))
    (i j k : ℕ) (y : R3) :
    Δ (fun y : R3 => f (‖y‖ ^ 2) • 𝓕.mono i j k y) y =
      (4 * ‖y‖ ^ 2 * f₂ (‖y‖ ^ 2) + (4 * (i + j + k) + 6) * f₁ (‖y‖ ^ 2)) • 𝓕.mono i j k y +
      f (‖y‖ ^ 2) • (4 * i * j * 𝓕.mono (i - 1) (j - 1) k y +
        k * (k - 1) * 𝓕.mono i j (k - 2) y) := by
  have h3 := laplacian_radial (ι := Fin 3) (c := 0) h1 h2 (by simpa using hf) y
  simp only [sub_zero, Fintype.card_fin] at h3
  have h4 : ∀ a, partialDeriv a (fun y : R3 => f (‖y‖ ^ 2)) y = 2 * f₁ (‖y‖ ^ 2) * y a := by
    intro a
    have h5 := (h1 _ (sq_nonneg ‖y‖)).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    rw [partialDeriv]
    refine (congrFun (congrArg DFunLike.coe h5.fderiv) _).trans ?_
    simp [EuclideanSpace.inner_single_right]
    ring
  have h5 := 𝓕.sum_mul_partialDeriv_mono i j k y
  rw [laplacian_smul_eq hf (𝓕.contDiff_mono i j k), h3, 𝓕.laplacian_mono]
  have h6 : ∑ a, partialDeriv a (fun y : R3 => f (‖y‖ ^ 2)) y • partialDeriv a (𝓕.mono i j k) y =
      (2 * f₁ (‖y‖ ^ 2) : ℝ) • ((i + j + k) * 𝓕.mono i j k y) := by
    rw [← h5, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h4, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [h6]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma contDiff_radialTest (hε : 0 < ε) :
    ContDiff ℝ ∞ fun y : R3 => radialTest r κ ε (‖y‖ ^ 2) := by
  have h1 : ContDiff ℝ ∞ fun y : R3 => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun y : R3 => √(‖y‖ ^ 2 + ε ^ 2) :=
    (h1.add contDiff_const).sqrt fun y => by positivity
  exact (Real.contDiff_exp.comp (contDiff_const.mul h2).neg).mul ((contDiff_cutoff r).comp h1)

/-- The Laplacian of the test function. -/
lemma laplacian_test (hε : 0 < ε) (i j k : ℕ) (y : R3) :
    Δ (fun y : R3 => radialTest r κ ε (‖y‖ ^ 2) • 𝓕.mono i j k y) y =
      radialPart r κ (i + j + k) (‖y‖ ^ 2) √(‖y‖ ^ 2 + ε ^ 2) • 𝓕.mono i j k y +
      radialTest r κ ε (‖y‖ ^ 2) • (4 * i * j * 𝓕.mono (i - 1) (j - 1) k y +
        k * (k - 1) * 𝓕.mono i j (k - 2) y) := by
  have hw : ∀ s : ℝ, 0 ≤ s → 0 < √(s + ε ^ 2) := fun s hs => Real.sqrt_pos.2 (by positivity)
  have h0 : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => √(s + ε ^ 2)) (1 / (2 * √(s + ε ^ 2))) s :=
    fun s hs => ((hasDerivAt_id s).add_const (ε ^ 2)).sqrt (by simp; positivity)
  have he : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => Real.exp (-(κ * √(s + ε ^ 2))))
      (Real.exp (-(κ * √(s + ε ^ 2))) * -(κ * (1 / (2 * √(s + ε ^ 2))))) s := fun s hs =>
    ((h0 s hs).const_mul κ).neg.exp
  have h1 : ∀ s : ℝ, 0 ≤ s → HasDerivAt (radialTest r κ ε)
      (Real.exp (-(κ * √(s + ε ^ 2))) *
        (-(κ / 2) * (√(s + ε ^ 2))⁻¹ * cutoff r s + cutoff₁ r s)) s := fun s hs => by
    refine ((he s hs).mul (hasDerivAt_cutoff r s)).congr_deriv ?_
    have := (hw s hs).ne'
    field_simp
  have h2 : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun s => Real.exp (-(κ * √(s + ε ^ 2))) *
        (-(κ / 2) * (√(s + ε ^ 2))⁻¹ * cutoff r s + cutoff₁ r s))
      (Real.exp (-(κ * √(s + ε ^ 2))) * ((κ ^ 2 / 4 * (√(s + ε ^ 2))⁻¹ ^ 2 +
        κ / 4 * (√(s + ε ^ 2))⁻¹ ^ 3) * cutoff r s - κ * (√(s + ε ^ 2))⁻¹ * cutoff₁ r s +
        cutoff₂ r s)) s := fun s hs => by
    refine ((he s hs).mul ((((h0 s hs).inv (hw s hs).ne').const_mul (-(κ / 2))).mul
      (hasDerivAt_cutoff r s) |>.add (hasDerivAt_cutoff₁ r s))).congr_deriv ?_
    have := (hw s hs).ne'
    simp only [Pi.inv_apply, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  rw [laplacian_radial_smul_mono h1 h2 (contDiff_radialTest hε)]
  congr 2
  have := (hw _ (sq_nonneg ‖y‖)).ne'
  rw [radialPart]
  field_simp
  ring

/-! ## The equation for the integrals -/

variable {Z B : ℝ} {V : R3 → ℝ} {u F : R3 → ℂ} {φ b : R3 → ℂ}

lemma ae_norm_pos : ∀ᵐ y : R3, 0 < ‖y‖ := ae_ne_zero.mono fun _ hy => norm_pos_iff.2 hy

/-- A bounded function with bounded support is below a multiple of `1/|y|`. -/
lemma ae_le_inv_of_le {g : R3 → E} (hr : 0 < r) (h : ∀ y, ‖y‖ ≤ r → ‖g y‖ ≤ C)
    (h0 : ∀ y, r < ‖y‖ → g y = 0) : ∀ᵐ y, ‖g y‖ ≤ C * r * ‖y‖⁻¹ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (by simpa using hr.le))
  filter_upwards [ae_norm_pos] with y hy
  rcases lt_or_ge r ‖y‖ with h1 | h1
  · rw [h0 y h1, norm_zero]; positivity
  · calc ‖g y‖ ≤ C := h y h1
      _ = C * ‖y‖ * ‖y‖⁻¹ := by field_simp
      _ ≤ _ := by gcongr

lemma integrable_mul_of_le_inv (hb : AEStronglyMeasurable b volume)
    (h : ∀ᵐ y, ‖b y‖ ≤ C * ‖y‖⁻¹) (h0 : ∀ y, r < ‖y‖ → b y = 0) (hu : MemLp u 2 volume) :
    Integrable (fun y => b y * u y) volume :=
  (memLp_of_le_inv hb h h0).integrable_mul hu

/-- Dominated convergence for functions with a simple pole against a function in `L²`. -/
lemma tendsto_integral_mul_of_le_inv {g : ℕ → R3 → ℂ} (hg : ∀ n, AEStronglyMeasurable (g n) volume)
    (h : ∀ n, ∀ᵐ y, ‖g n y‖ ≤ C * ‖y‖⁻¹) (h0 : ∀ n y, r < ‖y‖ → g n y = 0)
    (hl : ∀ᵐ y, Tendsto (fun n => g n y) atTop (𝓝 (b y))) (hu : MemLp u 2 volume) :
    Tendsto (fun n => ∫ y, g n y * u y) atTop (𝓝 (∫ y, b y * u y)) := by
  have h1 : MemLp ((Metric.closedBall (0 : R3) r).indicator fun y => C * ‖y‖⁻¹) 2 volume := by
    refine memLp_of_le_inv (r := r) (C := |C|) (Measurable.aestronglyMeasurable ?_)
      (ae_of_all _ fun y => ?_) fun y hy => ?_
    · exact (measurable_norm.inv.const_mul C).indicator Metric.isClosed_closedBall.measurableSet
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, norm_inv, norm_norm, Real.norm_eq_abs]
    · exact indicator_of_notMem (by simpa using hy) _
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hg n).mul hu.aestronglyMeasurable)
    (h1.integrable_mul hu.norm) (fun n => ?_) (hl.mono fun y hy => hy.mul_const _)
  filter_upwards [h n] with y hy
  rw [norm_mul, Pi.mul_apply]
  gcongr
  rcases lt_or_ge r ‖y‖ with h2 | h2
  · rw [h0 n y h2, indicator_of_notMem (by simpa using h2), norm_zero]
  · rwa [indicator_of_mem (by simpa using h2)]

/-- A bounded function that is zero for `|y| > r` against a function that is integrable near the
origin. -/
lemma integrable_mul_of_ball {F : R3 → ℂ} (hb : AEStronglyMeasurable b volume)
    (h : ∀ y, ‖b y‖ ≤ C) (h0 : ∀ y, r < ‖y‖ → b y = 0)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) : Integrable (fun y => b y * F y) := by
  have h1 : IntegrableOn (fun y => b y * F y) (Metric.closedBall 0 r) volume :=
    hF.bdd_mul hb.restrict (ae_of_all _ h)
  refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 h1 |>.congr
    (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall (0 : R3) r
  · exact indicator_of_mem hy _
  · simp only [indicator_of_notMem hy, h0 y (by simpa using hy), zero_mul]

lemma integrableOn_ball (hu : MemLp u 2 volume) :
    IntegrableOn u (Metric.closedBall 0 r) volume :=
  (hu.locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall _ _)

/-- The operator `h` on complex test functions. -/
def nuclearOperator (Z : ℝ) (V : R3 → ℝ) (φ : R3 → ℂ) (y : R3) : ℂ :=
  (-(1 / 2 : ℝ)) • Δ φ y - (Z / ‖y‖ + V y) • φ y

lemma aestronglyMeasurable_nuclearOperator (hV : Measurable V) (hφ : ContDiff ℝ ∞ φ) :
    AEStronglyMeasurable (nuclearOperator Z V φ) volume := by
  have h1 : Continuous (Δ φ) := (contDiff_laplacian hφ).continuous
  have h2 : Measurable fun y => (-(1 / 2 : ℝ)) • Δ φ y :=
    Continuous.measurable (by fun_prop)
  have h3 : Measurable fun y : R3 => (Z / ‖y‖ + V y) • φ y :=
    ((measurable_const.div measurable_norm).add hV).smul hφ.continuous.measurable
  exact (h2.sub h3).aestronglyMeasurable

lemma laplacian_eq_zero_of_notMem {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : R3 → G} (h0 : ∀ y, r ≤ ‖y‖ → φ y = 0) {y : R3} (hy : r < ‖y‖) : Δ φ y = 0 := by
  have h1 : φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with x hx
      using h0 x (le_of_lt hx)
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- `h φ` has a simple pole at the origin. -/
lemma exists_nuclearOperator_le (hr : 0 < r) (hVb : ∀ y, ‖y‖ ≤ r → |V y| ≤ B)
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, r ≤ ‖y‖ → φ y = 0) :
    (∃ C, ∀ᵐ y, ‖nuclearOperator Z V φ y‖ ≤ C * ‖y‖⁻¹) ∧
      ∀ y, r < ‖y‖ → nuclearOperator Z V φ y = 0 := by
  constructor
  · obtain ⟨C₁, h1⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn
      (contDiff_laplacian hφ).continuous.continuousOn
    obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0 (by simpa using hr.le))
    refine ⟨(1 / 2 * C₁ + B * C₂) * r + |Z| * C₂, ?_⟩
    have h3 := ae_le_inv_of_le (g := fun y => (-(1 / 2 : ℝ)) • Δ φ y - V y • φ y)
      (C := 1 / 2 * C₁ + B * C₂) hr (fun y hy => ?_) fun y hy => ?_
    · filter_upwards [h3, ae_norm_pos] with y hy hy0
      have h4 : nuclearOperator Z V φ y =
          ((-(1 / 2 : ℝ)) • Δ φ y - V y • φ y) - (Z / ‖y‖) • φ y := by
        rw [nuclearOperator, add_smul]; abel
      rw [h4, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add hy ?_)
      rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs]
      have h5 : ‖φ y‖ ≤ C₂ := by
        rcases lt_or_ge r ‖y‖ with h | h
        · rw [h0 y h.le, norm_zero]; exact hC₂
        · exact h2 y (by simpa using h)
      calc _ ≤ |Z| / ‖y‖ * C₂ := by gcongr
        _ = _ := by ring
    · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        refine mul_le_mul (by norm_num) (h1 y (by simpa using hy)) (norm_nonneg _) (by norm_num)
      · rw [norm_smul, Real.norm_eq_abs]
        have h6 := hVb y hy
        exact mul_le_mul h6 (h2 y (by simpa using hy)) (norm_nonneg _) ((abs_nonneg _).trans h6)
    · simp only [laplacian_eq_zero_of_notMem h0 hy, h0 y hy.le, smul_zero, sub_zero]
  · intro y hy
    rw [nuclearOperator, laplacian_eq_zero_of_notMem h0 hy, h0 y hy.le]
    simp

/-- The equation holds for complex test functions. -/
lemma SolvesNear.complex (h : SolvesNear Z V r u F) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, ‖y‖ ≤ r → |V y| ≤ B) (hu : MemLp u 2 volume)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume)
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, r ≤ ‖y‖ → φ y = 0) :
    ∫ y, nuclearOperator Z V φ y * u y = ∫ y, φ y * F y := by
  have hc : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) r) fun y hy =>
      h0 y (by simp at hy; exact hy.le)
  obtain ⟨⟨C, h1⟩, h2⟩ := exists_nuclearOperator_le (Z := Z) hr hVb hφ h0
  have hL := memLp_of_le_inv (aestronglyMeasurable_nuclearOperator hV hφ) h1 h2
  have key : ∀ L : ℂ →L[ℝ] ℝ, ∫ y, L (nuclearOperator Z V φ y) • u y = ∫ y, L (φ y) • F y := by
    intro L
    have h3 := h (L ∘ φ) ⟨L.contDiff.comp hφ, hc.comp_left (map_zero L)⟩ fun y hy => by
      simp [h0 y hy]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h3
    simp only [nuclearOperator, map_sub, map_smul, smul_eq_mul]
    rw [(hφ.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left]
    rfl
  have h4 : ∀ {a v : R3 → ℂ}, (∀ L : ℂ →L[ℝ] ℝ, Integrable fun y => L (a y) • v y) →
      ∫ y, a y * v y = (∫ y, Complex.reCLM (a y) • v y) +
        Complex.I * ∫ y, Complex.imCLM (a y) • v y := fun {a v} h => by
    rw [← integral_const_mul, ← integral_add (h _) ((h _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (a y)]
    ring
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hc
  rw [h4 fun L => L2Limit.integrable_smul (L.comp_memLp' hL) hu, h4 fun L => ?_, key, key]
  refine (integrable_mul_of_ball (b := fun y => (L (φ y) : ℂ)) (C := ‖L‖ * M) ?_ (fun y => ?_)
    (fun y hy => ?_) hF).congr (ae_of_all _ fun y => (Complex.real_smul).symm)
  · exact (Complex.continuous_ofReal.comp
      (L.continuous.comp hφ.continuous)).aestronglyMeasurable
  · rw [Complex.norm_real]
    exact (L.le_opNorm _).trans (by gcongr; exact hM y)
  · rw [h0 y hy.le]; simp

/-- The limit of the radial part of the Laplacian. -/
lemma radialPart_self (r κ m : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : radialPart r κ m (ρ ^ 2) ρ =
    Real.exp (-(κ * ρ)) * ((κ ^ 2 - 2 * (m + 1) * κ * ρ⁻¹) * cutoff r (ρ ^ 2) -
      4 * κ * (ρ * cutoff₁ r (ρ ^ 2)) + 4 * ρ ^ 2 * cutoff₂ r (ρ ^ 2) +
      (4 * m + 6) * cutoff₁ r (ρ ^ 2)) := by
  rw [radialPart]
  congr 1
  field_simp
  ring

/-- The radial part of the Laplacian has a simple pole, uniformly in `ε`. -/
lemma exists_radialPart_le (hr : 0 < r) (hκ : 0 ≤ κ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ ρ w, 0 < ρ → ρ ≤ r → ρ ≤ w → |radialPart r κ m (ρ ^ 2) w| ≤ C * ρ⁻¹ := by
  obtain ⟨K, hK, hb⟩ := exists_cutoff_bound hr
  refine ⟨κ ^ 2 * r + κ + (2 * m + 3) * κ + 4 * r ^ 2 * κ * K + 4 * r ^ 3 * K +
    (4 * m + 6) * K * r, by positivity, fun ρ w hρ hρr hw => ?_⟩
  have hw0 := hρ.trans_le hw
  have hρ' : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ.ne'
  have h1 : 1 ≤ r * ρ⁻¹ := by rw [← div_eq_mul_inv, one_le_div hρ]; exact hρr
  have a1 : ρ ^ 2 * κ ^ 2 / w ^ 2 ≤ κ ^ 2 * r * ρ⁻¹ := by
    calc ρ ^ 2 * κ ^ 2 / w ^ 2 ≤ κ ^ 2 * 1 := by
          rw [div_le_iff₀ (by positivity), mul_one, mul_comm]; gcongr
      _ ≤ κ ^ 2 * (r * ρ⁻¹) := by gcongr
      _ = _ := by ring
  have a2 : ρ ^ 2 * κ / w ^ 3 ≤ κ * ρ⁻¹ := by
    calc ρ ^ 2 * κ / w ^ 3 ≤ ρ ^ 2 * κ / ρ ^ 3 := by gcongr
      _ = _ := by field_simp
  have a3 : (2 * m + 3) * κ / w ≤ (2 * m + 3) * κ * ρ⁻¹ := by
    rw [← div_eq_mul_inv]; gcongr
  have a4 : 4 * ρ ^ 2 * κ / w ≤ 4 * r ^ 2 * κ * ρ⁻¹ := by
    rw [← div_eq_mul_inv]; gcongr
  have a5 : 4 * ρ ^ 2 ≤ 4 * r ^ 3 * ρ⁻¹ := by
    calc 4 * ρ ^ 2 ≤ 4 * r ^ 2 * 1 := by rw [mul_one]; gcongr
      _ ≤ 4 * r ^ 2 * (r * ρ⁻¹) := by gcongr
      _ = _ := by ring
  have a6 : 4 * m + 6 ≤ (4 * m + 6) * r * ρ⁻¹ := by
    calc 4 * m + 6 = (4 * m + 6) * 1 := (mul_one _).symm
      _ ≤ (4 * m + 6) * (r * ρ⁻¹) := by gcongr
      _ = _ := by ring
  have hχ : |cutoff r (ρ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (cutoff_nonneg _ _)]; exact cutoff_le_one _ _
  obtain ⟨hχ₁, hχ₂⟩ := hb (ρ ^ 2)
  have b0 : ∀ {x c z d : ℝ}, 0 ≤ x → x ≤ c → |z| ≤ d → |x * z| ≤ c * d := by
    intro x c z d h h' h''
    rw [abs_mul, abs_of_nonneg h]
    exact mul_le_mul h' h'' (abs_nonneg _) (h.trans h')
  rw [radialPart, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have he : Real.exp (-(κ * w)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  have c1 := b0 (by positivity) a1 hχ
  have c2 := b0 (by positivity) a2 hχ
  have c3 := b0 (by positivity) a3 hχ
  have c4 := b0 (by positivity) a4 hχ₁
  have c5 := b0 (by positivity) a5 hχ₂
  have c6 := b0 (by positivity) a6 hχ₁
  rw [sub_mul, add_mul]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add c1 c2)) c3)) c4)) c5)) c6).trans (le_of_eq ?_))
  ring

/-- `b` has at most a simple pole at the origin and is zero for `|y| > r`. -/
structure HasSimplePole (r : ℝ) (b : R3 → ℂ) : Prop where
  measurable : AEStronglyMeasurable b volume
  bound : ∃ C, ∀ᵐ y, ‖b y‖ ≤ C * ‖y‖⁻¹
  zero : ∀ y, r < ‖y‖ → b y = 0

namespace HasSimplePole

variable {b' : R3 → ℂ}

lemma add (h : HasSimplePole r b) (h' : HasSimplePole r b') :
    HasSimplePole r fun y => b y + b' y where
  measurable := h.measurable.add h'.measurable
  bound := by
    obtain ⟨C, h1⟩ := h.bound
    obtain ⟨C', h2⟩ := h'.bound
    refine ⟨C + C', ?_⟩
    filter_upwards [h1, h2] with y h3 h4
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h3 h4)
  zero y hy := by rw [h.zero y hy, h'.zero y hy, add_zero]

lemma const_mul (h : HasSimplePole r b) (c : ℂ) : HasSimplePole r fun y => c * b y where
  measurable := h.measurable.const_mul c
  bound := by
    obtain ⟨C, h1⟩ := h.bound
    refine ⟨‖c‖ * C, h1.mono fun y hy => ?_⟩
    rw [norm_mul, mul_assoc]
    gcongr
  zero y hy := by rw [h.zero y hy, mul_zero]

lemma of_bounded (hr : 0 < r) (hb : Measurable b) (h : ∃ C, ∀ y, ‖y‖ ≤ r → ‖b y‖ ≤ C)
    (h0 : ∀ y, r < ‖y‖ → b y = 0) : HasSimplePole r b := by
  obtain ⟨C, hC⟩ := h
  exact ⟨hb.aestronglyMeasurable, ⟨C * r, ae_le_inv_of_le hr hC h0⟩, h0⟩

lemma integrable (h : HasSimplePole r b) (hu : MemLp u 2 volume) :
    Integrable (fun y => b y * u y) volume := by
  obtain ⟨C, h1⟩ := h.bound
  exact integrable_mul_of_le_inv h.measurable h1 h.zero hu

lemma integrable_exp (h : HasSimplePole r b) (hu : MemLp u 2 volume) (κ : ℝ) :
    Integrable (fun y => Real.exp (-(κ * ‖y‖)) • (b y * u y)) volume :=
  integrable_exp_smul (r := r) (h.integrable hu) (fun y hy => by rw [h.zero y hy, zero_mul]) κ

lemma laplace_add (h : HasSimplePole r b) (h' : HasSimplePole r b') (hu : MemLp u 2 volume)
    (κ : ℝ) : laplaceIntegral (fun y => (b y + b' y) * u y) κ =
      laplaceIntegral (fun y => b y * u y) κ + laplaceIntegral (fun y => b' y * u y) κ := by
  rw [laplaceIntegral, laplaceIntegral, laplaceIntegral,
    ← integral_add (h.integrable_exp hu κ) (h'.integrable_exp hu κ)]
  simp only [add_mul, smul_add]

lemma laplace_const_mul (c : ℂ) (κ : ℝ) : laplaceIntegral (fun y => c * b y * u y) κ =
    c * laplaceIntegral (fun y => b y * u y) κ := by
  rw [laplaceIntegral, laplaceIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

lemma laplace_sum {ι : Type*} (s : Finset ι) {b : ι → R3 → ℂ}
    (h : ∀ i ∈ s, HasSimplePole r (b i)) (hu : MemLp u 2 volume) (κ : ℝ) :
    HasSimplePole r (fun y => ∑ i ∈ s, b i y) ∧
      laplaceIntegral (fun y => (∑ i ∈ s, b i y) * u y) κ =
        ∑ i ∈ s, laplaceIntegral (fun y => b i y * u y) κ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨aestronglyMeasurable_const, ⟨0, by simp⟩, by simp⟩, by simp [laplaceIntegral]⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨h3.add h1, by rw [laplace_add h3 h1 hu, h2]⟩

/-- Multiplication by a bounded function. -/
lemma mul_bounded {g : R3 → ℂ} {M : ℝ} (h : HasSimplePole r b) (hg : Measurable g)
    (hM : ∀ y, ‖g y‖ ≤ M) : HasSimplePole r fun y => b y * g y where
  measurable := h.measurable.mul hg.aestronglyMeasurable
  bound := by
    obtain ⟨C, h1⟩ := h.bound
    refine ⟨C * M, h1.mono fun y hy => ?_⟩
    rw [norm_mul]
    exact (mul_le_mul hy (hM y) (norm_nonneg _) ((norm_nonneg _).trans hy)).trans
      (le_of_eq (by ring))
  zero y hy := by rw [h.zero y hy, zero_mul]

end HasSimplePole

/-- The equation with the test function `e^{-κ|y|} χ X`. -/
theorem SolvesNear.integral_equation (h : SolvesNear Z V r u F) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, ‖y‖ ≤ r → |V y| ≤ B) (hu : MemLp u 2 volume)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume)
    (hκ : 0 ≤ κ) (i j k : ℕ) :
    ∫ y, ((-(1 / 2 : ℝ)) • (radialPart r κ (i + j + k) (‖y‖ ^ 2) ‖y‖ • 𝓕.mono i j k y +
      radialTest r κ 0 (‖y‖ ^ 2) • (4 * i * j * 𝓕.mono (i - 1) (j - 1) k y +
        k * (k - 1) * 𝓕.mono i j (k - 2) y)) -
      (Z / ‖y‖ + V y) • (radialTest r κ 0 (‖y‖ ^ 2) • 𝓕.mono i j k y)) * u y =
    ∫ y, radialTest r κ 0 (‖y‖ ^ 2) • 𝓕.mono i j k y * F y := by
  set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set φ : ℕ → R3 → ℂ := fun n y => radialTest r κ (ε n) (‖y‖ ^ 2) • 𝓕.mono i j k y with hφdef
  have hφ : ∀ n, ContDiff ℝ ∞ (φ n) := fun n =>
    (contDiff_radialTest (hε n)).smul (𝓕.contDiff_mono i j k)
  have hT0 : ∀ ε (y : R3), r ≤ ‖y‖ → radialTest r κ ε (‖y‖ ^ 2) = 0 := fun ε y hy => by
    rw [radialTest, cutoff_eq_zero hr (by gcongr), mul_zero]
  have hT1 : ∀ ε (y : R3), |radialTest r κ ε (‖y‖ ^ 2)| ≤ 1 := fun ε y => by
    rw [radialTest, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (cutoff_nonneg _ _))]
    refine (mul_le_of_le_one_left (cutoff_nonneg _ _) (Real.exp_le_one_iff.2 ?_)).trans
      (cutoff_le_one _ _)
    nlinarith [Real.sqrt_nonneg (‖y‖ ^ 2 + ε ^ 2)]
  have h0 : ∀ n y, r ≤ ‖y‖ → φ n y = 0 := fun n y hy => by
    simp only [hφdef]; rw [hT0 _ y hy, zero_smul]
  have hw : ∀ y : R3, Tendsto (fun n => √(‖y‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖y‖) := fun y => by
    have h1 : Tendsto (fun n => √(‖y‖ ^ 2 + ε n ^ 2)) atTop (𝓝 √(‖y‖ ^ 2 + 0 ^ 2)) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hεl.pow 2))
    simpa using h1
  have hTl : ∀ y : R3, Tendsto (fun n => radialTest r κ (ε n) (‖y‖ ^ 2)) atTop
      (𝓝 (radialTest r κ 0 (‖y‖ ^ 2))) := fun y => by
    have h1 : radialTest r κ 0 (‖y‖ ^ 2) = Real.exp (-(κ * ‖y‖)) * cutoff r (‖y‖ ^ 2) := by
      simp [radialTest]
    rw [h1]
    exact ((Real.continuous_exp.tendsto _).comp ((hw y).const_mul κ).neg).mul_const _
  set X : R3 → ℂ := 𝓕.mono i j k with hX
  set Y : R3 → ℂ := fun y => 4 * i * j * 𝓕.mono (i - 1) (j - 1) k y +
    k * (k - 1) * 𝓕.mono i j (k - 2) y with hY
  have hXc : Continuous X := (𝓕.contDiff_mono i j k).continuous
  have hYc : Continuous Y := (continuous_const.mul (𝓕.contDiff_mono _ _ _).continuous).add
    (continuous_const.mul (𝓕.contDiff_mono _ _ _).continuous)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hXc.continuousOn
  obtain ⟨M', hM'⟩ :=
    (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hYc.continuousOn
  have h00 : (0 : R3) ∈ Metric.closedBall (0 : R3) r := by simpa using hr.le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h00)
  have hM0' : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 h00)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hVb 0 (by simpa using hr.le))
  obtain ⟨C, hC, hCb⟩ := exists_radialPart_le (m := i + j + k) hr hκ (by positivity)
  -- the operator on the test function
  have hop : ∀ n y, nuclearOperator Z V (φ n) y =
      (-(1 / 2 : ℝ)) • (radialPart r κ (i + j + k) (‖y‖ ^ 2) √(‖y‖ ^ 2 + ε n ^ 2) • X y +
        radialTest r κ (ε n) (‖y‖ ^ 2) • Y y) -
      (Z / ‖y‖ + V y) • (radialTest r κ (ε n) (‖y‖ ^ 2) • X y) := fun n y => by
    rw [nuclearOperator, laplacian_test (hε n)]
  have hl1 : Tendsto (fun n => ∫ y, nuclearOperator Z V (φ n) y * u y) atTop (𝓝 (∫ y,
      ((-(1 / 2 : ℝ)) • (radialPart r κ (i + j + k) (‖y‖ ^ 2) ‖y‖ • X y +
        radialTest r κ 0 (‖y‖ ^ 2) • Y y) -
      (Z / ‖y‖ + V y) • (radialTest r κ 0 (‖y‖ ^ 2) • X y)) * u y)) := by
    refine tendsto_integral_mul_of_le_inv (r := r)
      (C := 1 / 2 * (C * M + M' * r) + (|Z| + B * r) * M)
      (fun n => aestronglyMeasurable_nuclearOperator hV (hφ n)) (fun n => ?_)
      (fun n => (exists_nuclearOperator_le (Z := Z) hr hVb (hφ n) (h0 n)).2) ?_ hu
    · filter_upwards [ae_norm_pos] with y hy
      rcases lt_or_ge r ‖y‖ with h1 | h1
      · rw [(exists_nuclearOperator_le (Z := Z) hr hVb (hφ n) (h0 n)).2 y h1, norm_zero]
        positivity
      have h2 := hM y (by simpa using h1)
      have h3 := hM' y (by simpa using h1)
      have h4 : 1 ≤ r * ‖y‖⁻¹ := by rw [← div_eq_mul_inv, one_le_div hy]; exact h1
      have h5 := hCb ‖y‖ √(‖y‖ ^ 2 + ε n ^ 2) hy h1 (Real.le_sqrt_of_sq_le (by
        linarith [sq_nonneg (ε n)]))
      have h6 : |Z / ‖y‖ + V y| ≤ (|Z| + B * r) * ‖y‖⁻¹ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_norm, add_mul, div_eq_mul_inv, mul_assoc B]
        gcongr
        exact (hVb y h1).trans (le_mul_of_one_le_right hB0 h4)
      rw [hop]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add ?_ ?_
      · rw [norm_smul, mul_assoc]
        refine mul_le_mul (by norm_num) ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
        rw [norm_smul, norm_smul, add_mul]
        refine add_le_add ?_ ?_
        · calc _ ≤ (C * ‖y‖⁻¹) * M := mul_le_mul h5 h2 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        · calc _ ≤ 1 * M' := mul_le_mul (hT1 _ y) h3 (norm_nonneg _) zero_le_one
            _ ≤ (r * ‖y‖⁻¹) * M' := by gcongr
            _ = _ := by ring
      · rw [norm_smul, norm_smul]
        calc _ ≤ ((|Z| + B * r) * ‖y‖⁻¹) * (1 * M) := mul_le_mul h6
              (mul_le_mul (hT1 _ y) h2 (norm_nonneg _) zero_le_one) (by positivity) (by positivity)
          _ = _ := by ring
    · filter_upwards [ae_norm_pos] with y hy
      simp only [hop]
      have h1 : Tendsto (fun n => radialPart r κ (i + j + k) (‖y‖ ^ 2) √(‖y‖ ^ 2 + ε n ^ 2)) atTop
          (𝓝 (radialPart r κ (i + j + k) (‖y‖ ^ 2) ‖y‖)) := by
        have h2 : ContinuousAt (radialPart r κ (i + j + k) (‖y‖ ^ 2)) ‖y‖ := by
          unfold radialPart
          have h3 := hy.ne'
          fun_prop (disch := positivity)
        exact h2.tendsto.comp (hw y)
      exact (((h1.smul_const _).add ((hTl y).smul_const _)).const_smul _).sub
        (((hTl y).smul_const _).const_smul _)
  have hl2 : Tendsto (fun n => ∫ y, φ n y * F y) atTop
      (𝓝 (∫ y, radialTest r κ 0 (‖y‖ ^ 2) • X y * F y)) := by
    have hφM : ∀ n y, ‖φ n y‖ ≤ M := fun n y => by
      rcases lt_or_ge r ‖y‖ with hy | hy
      · rwa [h0 n y hy.le, norm_zero]
      simp only [hφdef, norm_smul]
      calc _ ≤ 1 * M :=
            mul_le_mul (hT1 _ y) (hM y (by simpa using hy)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    refine tendsto_integral_of_dominated_convergence
      ((Metric.closedBall 0 r).indicator fun y => M * ‖F y‖) (fun n => (integrable_mul_of_ball
        (hφ n).continuous.aestronglyMeasurable (hφM n)
          (fun y hy => h0 n y hy.le) hF).aestronglyMeasurable)
      ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (hF.norm.const_mul M)) (fun n => ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => ((hTl y).smul_const _).mul_const _)
    by_cases hy : y ∈ Metric.closedBall (0 : R3) r
    · rw [indicator_of_mem hy, norm_mul]
      gcongr
      exact hφM n y
    · rw [indicator_of_notMem hy, h0 n y (by simp at hy; exact hy.le), zero_mul, norm_zero]
  refine tendsto_nhds_unique hl1 (hl2.congr fun n => ?_)
  exact (h.complex hr hV hVb hu hF (hφ n) (h0 n)).symm

end MolecularGround
