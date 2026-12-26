module

public import MolecularGround.Analysis.NearNucleus
public import MolecularGround.Analysis.MomentBounds

/-!
# The moments of a solution near a nucleus

The moments `∫ |y|^{q-1} e^{-κ|y|} χ ξ^i η^j t^k u` of a solution of `h u = F` near the origin
satisfy the triangular system of `IsMomentSystem` (`isMomentSystem_moment`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable (𝓕 : Frame) (r : ℝ)

/-- The factor `|y|^{q-1} χ ξ^i η^j t^k` of a moment. -/
def momentKernel (i j k q : ℕ) (y : R3) : ℂ :=
  ((‖y‖ ^ q * ‖y‖⁻¹ * cutoff r (‖y‖ ^ 2) : ℝ) : ℂ) * 𝓕.mono i j k y

/-- The moment `∫ |y|^{q-1} e^{-κ|y|} χ ξ^i η^j t^k u`. -/
def moment (u : R3 → ℂ) (i j k q : ℕ) : ℝ → ℂ :=
  laplaceIntegral fun y => momentKernel 𝓕 r i j k q y * u y

/-- The first of the two terms with derivatives of the cutoff. -/
def cutoffKernel (i j k q : ℕ) (y : R3) : ℂ :=
  ((‖y‖ ^ q * (2 * ‖y‖ ^ 2 * cutoff₂ r (‖y‖ ^ 2) +
    (2 * (i + j + k) + 3) * cutoff₁ r (‖y‖ ^ 2)) : ℝ) : ℂ) * 𝓕.mono i j k y

/-- The second of the two terms with derivatives of the cutoff. -/
def cutoffKernel' (i j k q : ℕ) (y : R3) : ℂ :=
  ((‖y‖ ^ q * (‖y‖ * cutoff₁ r (‖y‖ ^ 2)) : ℝ) : ℂ) * 𝓕.mono i j k y

/-- The terms with derivatives of the cutoff. -/
def cutoffError (u : R3 → ℂ) (i j k q : ℕ) (κ : ℝ) : ℂ :=
  laplaceIntegral (fun y => cutoffKernel 𝓕 r i j k q y * u y) κ -
    2 * κ * laplaceIntegral (fun y => cutoffKernel' 𝓕 r i j k q y * u y) κ +
    2 * q * laplaceIntegral (fun y => cutoffKernel' 𝓕 r i j k (q - 1) y * u y) κ

/-- The source of the system for the moments of a solution of `h u = F`, with the energy
`-κ_c²/2`. -/
def momentSource (V : R3 → ℝ) (κc : ℝ) (u F : R3 → ℂ) (i j k q : ℕ) (κ : ℝ) : ℂ :=
  moment 𝓕 r F i j k (q + 1) κ + moment 𝓕 r (fun y => V y * u y) i j k (q + 1) κ +
    κc ^ 2 / 2 * moment 𝓕 r u i j k (q + 1) κ + cutoffError 𝓕 r u i j k q κ

variable {𝓕 r} {u F : R3 → ℂ} {V : R3 → ℝ} {Z B κc : ℝ}

lemma measurable_mono (i j k : ℕ) : Measurable (𝓕.mono i j k) :=
  (𝓕.contDiff_mono i j k).continuous.measurable

lemma exists_mono_bound (r : ℝ) (i j k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ y, ‖y‖ ≤ r → ‖𝓕.mono i j k y‖ ≤ M := by
  refine ⟨|r| ^ (i + j + k), by positivity, fun y hy => (𝓕.norm_mono_le i j k y).trans ?_⟩
  gcongr
  exact hy.trans (le_abs_self r)

lemma hasSimplePole_momentKernel (hr : 0 < r) (i j k q : ℕ) :
    HasSimplePole r (momentKernel 𝓕 r i j k q) where
  measurable := by
    refine Measurable.aestronglyMeasurable
      ((Measurable.complex_ofReal ?_).mul (measurable_mono i j k))
    have := (contDiff_cutoff r).continuous.measurable
    fun_prop
  bound := by
    obtain ⟨M, hM, h⟩ := exists_mono_bound (𝓕 := 𝓕) r i j k
    refine ⟨r ^ q * M, ae_of_all _ fun y => ?_⟩
    rcases lt_or_ge r ‖y‖ with h1 | h1
    · rw [momentKernel, cutoff_eq_zero hr (by gcongr)]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    rw [momentKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (cutoff_nonneg _ _))]
    calc _ ≤ (r ^ q * ‖y‖⁻¹ * 1) * M := by
          gcongr
          · exact cutoff_nonneg _ _
          · exact cutoff_le_one _ _
          · exact h y h1
      _ = _ := by ring
  zero y hy := by rw [momentKernel, cutoff_eq_zero hr (by gcongr)]; simp

lemma cutoff₁_eq_zero' (hr : 0 < r) {y : R3} (hy : r < ‖y‖) :
    cutoff₁ r (‖y‖ ^ 2) = 0 ∧ cutoff₂ r (‖y‖ ^ 2) = 0 := by
  have h : r ^ 2 < ‖y‖ ^ 2 := by gcongr
  exact ⟨cutoff₁_eq_zero hr (.inr h), cutoff₂_eq_zero hr (.inr h)⟩

lemma hasSimplePole_of_continuous (hr : 0 < r) {b : R3 → ℂ} (hb : Continuous b)
    (h0 : ∀ y, r < ‖y‖ → b y = 0) : HasSimplePole r b := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hb.continuousOn
  exact .of_bounded hr hb.measurable ⟨C, fun y hy => hC y (by simpa using hy)⟩ h0

lemma hasSimplePole_cutoffKernel (hr : 0 < r) (i j k q : ℕ) :
    HasSimplePole r (cutoffKernel 𝓕 r i j k q) := by
  refine hasSimplePole_of_continuous hr ?_ fun y hy => ?_
  · have h1 := (contDiff_cutoff₁ r).continuous
    have h2 := (contDiff_cutoff₂ r).continuous
    have h3 := (𝓕.contDiff_mono i j k).continuous
    unfold cutoffKernel
    fun_prop
  · rw [cutoffKernel, (cutoff₁_eq_zero' hr hy).1, (cutoff₁_eq_zero' hr hy).2]; simp

lemma hasSimplePole_cutoffKernel' (hr : 0 < r) (i j k q : ℕ) :
    HasSimplePole r (cutoffKernel' 𝓕 r i j k q) := by
  refine hasSimplePole_of_continuous hr ?_ fun y hy => ?_
  · have h1 := (contDiff_cutoff₁ r).continuous
    have h3 := (𝓕.contDiff_mono i j k).continuous
    unfold cutoffKernel'
    fun_prop
  · rw [cutoffKernel', (cutoff₁_eq_zero' hr hy).1]; simp

lemma HasSimplePole.hasDerivAt_laplace {b b' : R3 → ℂ} (hb : HasSimplePole r b)
    (h : ∀ y, b' y = ‖y‖ * b y) (hu : MemLp u 2 volume) (κ : ℝ) :
    HasDerivAt (laplaceIntegral fun y => b y * u y)
      (-laplaceIntegral (fun y => b' y * u y) κ) κ := by
  refine (hasDerivAt_laplaceIntegral (r := r) (hb.integrable hu)
    (fun y hy => by rw [hb.zero y hy, zero_mul]) κ).congr_deriv ?_
  congr 2
  funext y
  rw [h, Complex.real_smul, mul_assoc]

lemma hasDerivAt_moment (hr : 0 < r) (hu : MemLp u 2 volume) (i j k q : ℕ) (κ : ℝ) :
    HasDerivAt (moment 𝓕 r u i j k q) (-moment 𝓕 r u i j k (q + 1) κ) κ :=
  (hasSimplePole_momentKernel hr i j k q).hasDerivAt_laplace (fun y => by
    simp only [momentKernel, pow_succ]; push_cast; ring) hu κ

/-- With one more factor `|y|` it is enough that `F` is integrable near the origin. -/
lemma integrable_moment_succ (hr : 0 < r)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) (i j k q : ℕ) :
    Integrable fun y => momentKernel 𝓕 r i j k (q + 1) y * F y := by
  obtain ⟨M, hM, h⟩ := exists_mono_bound (𝓕 := 𝓕) r i j k
  have h0 := (hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k (q + 1)).zero
  refine integrable_mul_of_ball (C := r ^ q * M)
    (hasSimplePole_momentKernel hr i j k (q + 1)).measurable (fun y => ?_) h0 hF
  rcases lt_or_ge r ‖y‖ with h1 | h1
  · rw [h0 y h1, norm_zero]; positivity
  rw [momentKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (cutoff_nonneg _ _)), pow_succ, mul_assoc (‖y‖ ^ q)]
  calc _ ≤ (r ^ q * 1 * 1) * M := by
        gcongr
        · exact cutoff_nonneg _ _
        · exact mul_inv_le_one
        · exact cutoff_le_one _ _
        · exact h y h1
    _ = _ := by ring

lemma hasDerivAt_moment_succ (hr : 0 < r)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) (i j k q : ℕ) (κ : ℝ) :
    HasDerivAt (moment 𝓕 r F i j k (q + 1)) (-moment 𝓕 r F i j k (q + 2) κ) κ := by
  refine (hasDerivAt_laplaceIntegral (r := r) (integrable_moment_succ hr hF i j k q)
    (fun y hy => by rw [(hasSimplePole_momentKernel hr i j k _).zero y hy, zero_mul])
      κ).congr_deriv ?_
  rw [moment]
  congr 2
  funext y
  simp only [momentKernel, pow_succ, Complex.real_smul]
  push_cast; ring

lemma hasDerivAt_cutoffError (hr : 0 < r) (hu : MemLp u 2 volume) (i j k q : ℕ) (κ : ℝ) :
    HasDerivAt (cutoffError 𝓕 r u i j k q) (-cutoffError 𝓕 r u i j k (q + 1) κ) κ := by
  have h1 := (hasSimplePole_cutoffKernel (𝓕 := 𝓕) hr i j k q).hasDerivAt_laplace
    (b' := cutoffKernel 𝓕 r i j k (q + 1)) (fun y => by
      simp only [cutoffKernel, pow_succ]; push_cast; ring) hu κ
  have h2 : ∀ q, HasDerivAt (laplaceIntegral fun y => cutoffKernel' 𝓕 r i j k q y * u y)
      (-laplaceIntegral (fun y => cutoffKernel' 𝓕 r i j k (q + 1) y * u y) κ) κ := fun q =>
    (hasSimplePole_cutoffKernel' (𝓕 := 𝓕) hr i j k q).hasDerivAt_laplace (fun y => by
      simp only [cutoffKernel', pow_succ]; push_cast; ring) hu κ
  have h3 : HasDerivAt (fun κ : ℝ => (2 * κ : ℂ)) 2 κ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := κ)).const_mul (2 : ℂ)
  have h4 := (h1.sub (h3.mul (h2 q))).add ((h2 (q - 1)).const_mul (2 * q : ℂ))
  refine h4.congr_deriv ?_
  rcases q with _ | q <;> simp [cutoffError] <;> ring

lemma memLp_potential_mul (hV : Measurable V) (hVb : ∀ y, |V y| ≤ B) (hu : MemLp u 2 volume) :
    MemLp (fun y => V y * u y) 2 volume := by
  refine (hu.const_mul (B : ℂ)).mono ((Complex.measurable_ofReal.comp
    hV).aestronglyMeasurable.mul hu.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg ((abs_nonneg _).trans (hVb 0))]
  gcongr
  exact hVb y

/-- The equation for the moments with `q = 0`. -/
lemma SolvesNear.moment_equation_zero (h : SolvesNear Z V r u F) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, |V y| ≤ B) (hu : MemLp u 2 volume)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) {κ : ℝ} (hκ : 0 ≤ κ)
    (i j k : ℕ) :
    ((κ ^ 2 - κc ^ 2) / 2 : ℂ) * -moment 𝓕 r u i j k 1 κ +
        ((i + j + k + 1) * κ - Z : ℂ) * moment 𝓕 r u i j k 0 κ =
      (2 * i * j : ℂ) * moment 𝓕 r u (i - 1) (j - 1) k 1 κ +
      ((k * (k - 1) / 2 : ℂ) * moment 𝓕 r u i j (k - 2) 1 κ +
        momentSource 𝓕 r V κc u F i j k 0 κ) := by
  have h1 := h.integral_equation (𝓕 := 𝓕) hr hV (fun y _ => hVb y) hu hF hκ i j k
  have hP := fun i j k q => hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k q
  have hE := hasSimplePole_cutoffKernel (𝓕 := 𝓕) hr i j k 0
  have hE' := hasSimplePole_cutoffKernel' (𝓕 := 𝓕) hr i j k 0
  have hVu := memLp_potential_mul hV hVb hu
  -- the left side as a sum of moments
  have h2 : ∫ y, ((-(1 / 2 : ℝ)) • (radialPart r κ (i + j + k) (‖y‖ ^ 2) ‖y‖ • 𝓕.mono i j k y +
      radialTest r κ 0 (‖y‖ ^ 2) • (4 * i * j * 𝓕.mono (i - 1) (j - 1) k y +
        k * (k - 1) * 𝓕.mono i j (k - 2) y)) -
      (Z / ‖y‖ + V y) • (radialTest r κ 0 (‖y‖ ^ 2) • 𝓕.mono i j k y)) * u y =
      ((-(κ ^ 2 / 2) : ℂ) * moment 𝓕 r u i j k 1 κ +
        ((i + j + k + 1) * κ - Z : ℂ) * moment 𝓕 r u i j k 0 κ +
        (2 * κ : ℂ) * laplaceIntegral (fun y => cutoffKernel' 𝓕 r i j k 0 y * u y) κ) +
      ((-1 : ℂ) * laplaceIntegral (fun y => cutoffKernel 𝓕 r i j k 0 y * u y) κ +
        (-(2 * i * j) : ℂ) * moment 𝓕 r u (i - 1) (j - 1) k 1 κ +
        (-(k * (k - 1) / 2) : ℂ) * moment 𝓕 r u i j (k - 2) 1 κ) +
      (-1 : ℂ) * moment 𝓕 r (fun y => V y * u y) i j k 1 κ := by
    have a1 := ((hP i j k 1).const_mul (-(κ ^ 2 / 2) : ℂ)).add
      ((hP i j k 0).const_mul ((i + j + k + 1) * κ - Z : ℂ))
    have a2 := (hE.const_mul (-1)).add ((hP (i - 1) (j - 1) k 1).const_mul (-(2 * i * j) : ℂ))
    unfold moment
    simp only [← HasSimplePole.laplace_const_mul]
    rw [← HasSimplePole.laplace_add ((hP i j k 1).const_mul _) ((hP i j k 0).const_mul _) hu,
      ← HasSimplePole.laplace_add a1 (hE'.const_mul _) hu,
      ← HasSimplePole.laplace_add (hE.const_mul _) ((hP _ _ _ 1).const_mul _) hu,
      ← HasSimplePole.laplace_add a2 ((hP _ _ _ 1).const_mul _) hu,
      ← HasSimplePole.laplace_add (a1.add (hE'.const_mul _)) (a2.add ((hP _ _ _ 1).const_mul _)) hu]
    rw [laplaceIntegral, laplaceIntegral, ← integral_add
      (((a1.add (hE'.const_mul _)).add (a2.add ((hP _ _ _ 1).const_mul _))).integrable_exp hu κ)
      (((hP i j k 1).const_mul _).integrable_exp hVu κ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_pos] with y hy
    have hy' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    simp only [radialPart_self _ _ _ hy, radialTest, momentKernel, cutoffKernel, cutoffKernel',
      Complex.real_smul]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le]
    push_cast
    field_simp
    ring
  have h3 : ∫ y, radialTest r κ 0 (‖y‖ ^ 2) • 𝓕.mono i j k y * F y = moment 𝓕 r F i j k 1 κ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_pos] with y hy
    simp only [radialTest, momentKernel, Complex.real_smul]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy.le, pow_one, mul_inv_cancel₀ hy.ne']
    push_cast
    ring
  rw [h2, h3] at h1
  rw [momentSource, ← h1, cutoffError]
  push_cast
  ring

lemma hasDerivAt_momentSource (hr : 0 < r) (hV : Measurable V) (hVb : ∀ y, |V y| ≤ B)
    (hu : MemLp u 2 volume)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) (i j k q : ℕ) (κ : ℝ) :
    HasDerivAt (momentSource 𝓕 r V κc u F i j k q)
      (-momentSource 𝓕 r V κc u F i j k (q + 1) κ) κ := by
  refine ((((hasDerivAt_moment_succ hr hF i j k q κ).add
    (hasDerivAt_moment hr (memLp_potential_mul hV hVb hu) i j k (q + 1) κ)).add
    ((hasDerivAt_moment hr hu i j k (q + 1) κ).const_mul (κc ^ 2 / 2 : ℂ))).add
    (hasDerivAt_cutoffError hr hu i j k q κ)).congr_deriv ?_
  rw [momentSource]
  ring

/-- The equation for all moments. The case `q + 1` is the derivative of the case `q`. -/
lemma SolvesNear.moment_equation (h : SolvesNear Z V r u F) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, |V y| ≤ B) (hu : MemLp u 2 volume)
    (hF : IntegrableOn F (Metric.closedBall 0 r) volume) (i j k q : ℕ) :
    ∀ κ : ℝ, 0 < κ → ((κ ^ 2 - κc ^ 2) / 2 : ℂ) * -moment 𝓕 r u i j k (q + 1) κ +
        ((i + j + k + 1 + q) * κ - Z : ℂ) * moment 𝓕 r u i j k q κ =
      (q * (i + j + k + 1 + (q - 1) / 2) : ℂ) * moment 𝓕 r u i j k (q - 1) κ +
      ((2 * i * j : ℂ) * moment 𝓕 r u (i - 1) (j - 1) k (q + 1) κ +
      ((k * (k - 1) / 2 : ℂ) * moment 𝓕 r u i j (k - 2) (q + 1) κ +
        momentSource 𝓕 r V κc u F i j k q κ)) := by
  induction q with
  | zero =>
    intro κ hκ
    have h1 := h.moment_equation_zero (𝓕 := 𝓕) (κc := κc) hr hV hVb hu hF hκ.le i j k
    push_cast
    rw [add_zero, zero_mul, zero_mul, zero_add]
    exact h1
  | succ q ih =>
    intro κ hκ
    have hd := fun i j k q => hasDerivAt_moment (𝓕 := 𝓕) hr hu i j k q κ
    have h0 : HasDerivAt (fun κ : ℝ => (κ : ℂ)) 1 κ := Complex.ofRealCLM.hasDerivAt
    have h1 := ((((h0.pow 2).sub_const (κc ^ 2 : ℂ)).div_const 2).mul (hd i j k (q + 1)).neg).add
      (((h0.const_mul (i + j + k + 1 + q : ℂ)).sub_const (Z : ℂ)).mul (hd i j k q))
    have h2 := ((hd i j k (q - 1)).const_mul (q * (i + j + k + 1 + (q - 1) / 2) : ℂ)).add
      (((hd (i - 1) (j - 1) k (q + 1)).const_mul (2 * i * j : ℂ)).add
      (((hd i j (k - 2) (q + 1)).const_mul (k * (k - 1) / 2 : ℂ)).add
        (hasDerivAt_momentSource (𝓕 := 𝓕) (κc := κc) hr hV hVb hu hF i j k q κ)))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hκ] with x hx using ih x hx))
    have h4 : (q : ℂ) * moment 𝓕 r u i j k (q - 1 + 1) κ = q * moment 𝓕 r u i j k q κ := by
      rcases q with _ | q <;> simp
    simp only [Pi.neg_apply, Pi.pow_apply] at h3
    push_cast at h3 ⊢
    linear_combination -h3 + (i + j + k + 1 + (q - 1) / 2) * h4

/-- **The moments of a family of solutions solve the triangular system.** -/
theorem isMomentSystem_moment {P : Type*} {u F : P → R3 → ℂ} {κc : P → ℝ}
    (h : ∀ p, SolvesNear Z V r (u p) (F p)) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, |V y| ≤ B) (hu : ∀ p, MemLp (u p) 2 volume)
    (hF : ∀ p, IntegrableOn (F p) (Metric.closedBall 0 r) volume)
    (hκ : ∀ p, 0 < κc p) : IsMomentSystem Z κc (fun p => moment 𝓕 r (u p))
      fun p => momentSource 𝓕 r V (κc p) (u p) (F p) where
  hasDerivAt p i j k q κ _ := hasDerivAt_moment hr (hu p) i j k q κ
  eq p i j k q κ hp := by
    have h1 := (h p).moment_equation (𝓕 := 𝓕) (κc := κc p) hr hV hVb (hu p) (hF p) i j k q κ
      ((hκ p).trans_le hp)
    simp only [Complex.real_smul]
    push_cast
    exact h1

end MolecularGround
