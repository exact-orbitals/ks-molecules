module

public import MolecularGround.Analysis.PositiveSolutions
public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.Analysis.Hardy

/-!
# Bounded gradients from the Laplacian

Let `w` be in `H²`. If the integrals of `|Δw| / |x - c|²` are bounded uniformly in `c`, then the
gradient of `w` is bounded (`HasH2Laplacian.exists_gradient_le`). By Hardy's inequality a product of
two functions in `H¹` has this property (`IsPotentialBounded.of_mul`). So `|Δw| ≤ |f|²` with `f` in
`H¹` is enough.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']

/-- The integrals of `|l| / |x - c|²` are bounded uniformly in `c`. -/
def IsPotentialBounded {G : Type*} [NormedAddCommGroup G] (l : R3 → G) : Prop :=
  ∃ B, ∀ c, Integrable (fun x => (‖x - c‖ ^ 2)⁻¹ * ‖l x‖) ∧ ∫ x, (‖x - c‖ ^ 2)⁻¹ * ‖l x‖ ≤ B

lemma isRelative_id : IsRelative (ContinuousLinearMap.id ℝ R3) id := fun _ => rfl

/-- A product of two functions in `H¹`. -/
lemma IsPotentialBounded.of_mul {G : Type*} [NormedAddCommGroup G] {l : R3 → G} {f : R3 → F}
    {g : Fin 3 → R3 → F} {f' : R3 → F'} {g' : Fin 3 → R3 → F'} (hf : HasH1Gradient f g)
    (hf' : HasH1Gradient f' g') (hlm : AEStronglyMeasurable l volume)
    (hl : ∀ᵐ x, ‖l x‖ ≤ ‖f x‖ * ‖f' x‖) : IsPotentialBounded l := by
  refine ⟨1 / 2 * (4 * ∑ a, ∫ x, ‖g a x‖ ^ 2) + 1 / 2 * (4 * ∑ a, ∫ x, ‖g' a x‖ ^ 2), fun c => ?_⟩
  obtain ⟨m1, h1⟩ := hf.hardy isRelative_id c
  obtain ⟨m2, h2⟩ := hf'.hardy isRelative_id c
  simp only [ContinuousLinearMap.id_apply, id] at m1 h1 m2 h2
  have i1 := (m1.integrable_norm_pow two_ne_zero).const_mul (1 / 2)
  have i2 := (m2.integrable_norm_pow two_ne_zero).const_mul (1 / 2)
  have h3 : ∀ᵐ x, (‖x - c‖ ^ 2)⁻¹ * ‖l x‖ ≤
      1 / 2 * ‖‖x - c‖⁻¹ • f x‖ ^ 2 + 1 / 2 * ‖‖x - c‖⁻¹ • f' x‖ ^ 2 := by
    filter_upwards [hl] with x hx
    rw [norm_smul, norm_smul, norm_inv, norm_norm]
    have h4 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (‖x - c‖ ^ 2)⁻¹)
    refine h4.trans ?_
    rw [← inv_pow]
    nlinarith [sq_nonneg (‖x - c‖⁻¹ * ‖f x‖ - ‖x - c‖⁻¹ * ‖f' x‖)]
  have i3 : Integrable fun x => (‖x - c‖ ^ 2)⁻¹ * ‖l x‖ := by
    refine (i1.add i2).mono' ((by fun_prop : Measurable fun x : R3 =>
      (‖x - c‖ ^ 2)⁻¹).aestronglyMeasurable.mul hlm.norm) ?_
    filter_upwards [h3] with x hx
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨i3, (integral_mono_ae i3 (i1.add i2) h3).trans ?_⟩
  have h4 : ∫ x, (1 / 2 * ‖‖x - c‖⁻¹ • f x‖ ^ 2 + 1 / 2 * ‖‖x - c‖⁻¹ • f' x‖ ^ 2) = _ :=
    integral_add i1 i2
  refine h4.trans_le ?_
  rw [integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- The function `1/|x - c|²` near `c`. -/
lemma exists_integral_ball_inv_sq_le : ∃ B, ∀ c : R3,
    Integrable ((ball c 1).indicator fun x => (‖x - c‖ ^ 2)⁻¹) ∧
      ∫ x, (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x ≤ B := by
  have hb : IsTest (bump (0 : R3) 2) := isTest_bump 0 two_pos
  obtain ⟨B, hB⟩ := IsPotentialBounded.of_mul (l := fun x => bump (0 : R3) 2 x ^ 2)
    hb.hasH1Gradient hb.hasH1Gradient (hb.smooth.continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [norm_pow, sq])
  obtain ⟨i1, h1⟩ := hB 0
  set β := expNegInvGlue 1 with hβ
  have hβ0 : 0 < β := expNegInvGlue.pos_of_pos one_pos
  have h2 : ∀ x, (ball (0 : R3) 1).indicator (fun x => (‖x - 0‖ ^ 2)⁻¹) x ≤
      (β ^ 2)⁻¹ * ((‖x - 0‖ ^ 2)⁻¹ * ‖bump (0 : R3) 2 x ^ 2‖) := fun x => by
    by_cases hx : x ∈ ball (0 : R3) 1
    · rw [Set.indicator_of_mem hx, norm_pow, Real.norm_of_nonneg (bump_nonneg _ _ _)]
      rw [mem_ball_iff_norm] at hx
      have h3 : β ≤ bump (0 : R3) 2 x := expNegInvGlue.monotone (by nlinarith [norm_nonneg (x - 0)])
      have h4 : β ^ 2 ≤ bump (0 : R3) 2 x ^ 2 := pow_le_pow_left₀ hβ0.le h3 2
      rw [mul_left_comm]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact h4
    · rw [Set.indicator_of_notMem hx]
      positivity
  have h0 : ∀ x, 0 ≤ (ball (0 : R3) 1).indicator (fun x => (‖x - 0‖ ^ 2)⁻¹) x := fun x =>
    Set.indicator_nonneg (fun _ _ => by positivity) x
  have i2 : Integrable ((ball (0 : R3) 1).indicator fun x => (‖x - 0‖ ^ 2)⁻¹) := by
    refine (i1.const_mul (β ^ 2)⁻¹).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((by fun_prop : Measurable fun x : R3 => (‖x - 0‖ ^ 2)⁻¹).indicator
        measurableSet_ball).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (h0 x)]
      exact h2 x
  have e1 : ∀ c : R3, ((ball c 1).indicator fun x => (‖x - c‖ ^ 2)⁻¹) = fun x =>
      (ball (0 : R3) 1).indicator (fun x => (‖x - 0‖ ^ 2)⁻¹) (x - c) := fun c => by
    ext x
    simp [Set.indicator, dist_eq_norm]
  refine ⟨∫ x, (ball (0 : R3) 1).indicator (fun x => (‖x - 0‖ ^ 2)⁻¹) x, fun c => ?_⟩
  rw [e1 c]
  exact ⟨i2.comp_sub_right c, (integral_sub_right_eq_self _ c).le⟩

/-! ## The derivatives of the pole -/

/-- Partial derivatives of a radial function. -/
lemma partialDeriv_comp_sq_norm_sub {f : ℝ → ℝ} {f' : ℝ} {c x : R3}
    (h : HasDerivAt f f' (‖x - c‖ ^ 2)) (a : Fin 3) :
    partialDeriv a (fun x => f (‖x - c‖ ^ 2)) x = f' * (2 * (x - c) a) := by
  have h3 : HasFDerivAt (fun x => ‖x - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x :=
    ((hasFDerivAt_id x).sub_const c).norm_sq
  rw [partialDeriv]
  refine (congrFun (congrArg DFunLike.coe (h.comp_hasFDerivAt x h3).fderiv) _).trans ?_
  simp [EuclideanSpace.inner_single_right]

/-- Bounds of `exp(-1/t)` and its derivatives. -/
lemma exists_glue_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ 1 / 4,
    |expNegInvGlue t| ≤ B ∧ |glue₁ t| ≤ B ∧ |glue₂ t| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := 0) (b := 1 / 4)).exists_bound_of_continuousOn
    (expNegInvGlue.contDiff (n := 0)).continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := 0) (b := 1 / 4)).exists_bound_of_continuousOn
    continuous_glue₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := 0) (b := 1 / 4)).exists_bound_of_continuousOn
    continuous_glue₂.continuousOn
  refine ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun t ht => ?_⟩
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨e1, e2, e3⟩ := glue_of_nonpos h0
    simp [e1, e2, e3]
  · have ht' : t ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨h0.le, ht⟩
    exact ⟨(hB₀ t ht').trans (by simp), (hB₁ t ht').trans (by simp), (hB₂ t ht').trans (by simp)⟩

/-- The gradient of the pole. -/
lemma exists_partialDeriv_pole_le : ∃ C, 0 ≤ C ∧ ∀ (c : R3) (ε : ℝ), 0 < ε → ∀ a x, x ≠ c →
    |partialDeriv a (pole c 1 4 ε) x| ≤ C * (‖x - c‖ ^ 2)⁻¹ := by
  obtain ⟨B, hB, hglue⟩ := exists_glue_le
  refine ⟨2 * B, by positivity, fun c ε hε a x hx => ?_⟩
  set f := ‖x - c‖ with hf
  have hf0 : 0 < f := norm_pos_iff.2 (sub_ne_zero.2 hx)
  let S : ℝ → ℝ := fun s => √(ε ^ 2 + s)
  let T : ℝ → ℝ := fun s => (1 - S s) / 4
  have hσ0 : 0 < S (f ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS : HasDerivAt S (1 / (2 * S (f ^ 2))) (f ^ 2) :=
    ((hasDerivAt_id (f ^ 2)).const_add (ε ^ 2)).sqrt (by simp only [id]; positivity)
  have hT : HasDerivAt T (-(1 / (2 * S (f ^ 2))) / 4) (f ^ 2) := (hS.const_sub 1).div_const 4
  have h1 : HasDerivAt (fun s => (S s)⁻¹ * expNegInvGlue (T s)) _ (f ^ 2) :=
    (hS.inv hσ0.ne').mul ((hasDerivAt_glue (T (f ^ 2))).comp (f ^ 2) hT)
  have h2 := partialDeriv_comp_sq_norm_sub (c := c) (x := x) h1 a
  have hfσ : f ≤ S (f ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hc : |(x - c) a| ≤ f := by
    have := PiLp.norm_apply_le (x - c) a
    rwa [Real.norm_eq_abs] at this
  obtain ⟨g0, g1, -⟩ := hglue (T (f ^ 2)) (by simp only [T]; linarith)
  refine (congrArg abs (h2 : partialDeriv a (pole c 1 4 ε) x = _)).trans_le ?_
  change |(-(1 / (2 * S (f ^ 2))) / S (f ^ 2) ^ 2 * expNegInvGlue (T (f ^ 2)) +
    (S (f ^ 2))⁻¹ * (glue₁ (T (f ^ 2)) * (-(1 / (2 * S (f ^ 2))) / 4))) * (2 * (x - c) a)| ≤ _
  set σ := S (f ^ 2)
  by_cases hσ1 : σ < 1
  · have e1 : (-(1 / (2 * σ)) / σ ^ 2 * expNegInvGlue (T (f ^ 2)) +
        σ⁻¹ * (glue₁ (T (f ^ 2)) * (-(1 / (2 * σ)) / 4))) * (2 * (x - c) a) =
        -((x - c) a / σ) * (expNegInvGlue (T (f ^ 2)) / σ ^ 2 + glue₁ (T (f ^ 2)) / (4 * σ)) := by
      field_simp
      ring
    rw [e1, abs_mul, abs_neg]
    have h3 : |(x - c) a / σ| ≤ 1 := by
      rw [abs_div, abs_of_pos hσ0, div_le_one hσ0]
      exact hc.trans hfσ
    have h4 : |expNegInvGlue (T (f ^ 2)) / σ ^ 2 + glue₁ (T (f ^ 2)) / (4 * σ)| ≤
        2 * B * (σ ^ 2)⁻¹ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < σ ^ 2),
        abs_of_pos (by positivity : 0 < 4 * σ)]
      have h5 : |expNegInvGlue (T (f ^ 2))| / σ ^ 2 ≤ B * (σ ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h6 : |glue₁ (T (f ^ 2))| / (4 * σ) ≤ B * (σ ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        have : (4 * σ)⁻¹ ≤ (σ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        gcongr
      linarith
    have h5 : 2 * B * (σ ^ 2)⁻¹ ≤ 2 * B * (f ^ 2)⁻¹ := by gcongr
    calc _ ≤ 1 * (2 * B * (σ ^ 2)⁻¹) := mul_le_mul h3 h4 (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · obtain ⟨e1, e2, e3⟩ := glue_of_nonpos (by simp only [T]; linarith : T (f ^ 2) ≤ 0)
    rw [e1, e2]
    simp only [mul_zero, zero_mul, add_zero, abs_zero]
    positivity

/-- The Laplacian of the pole is a kernel that concentrates at the pole, up to a term that is
bounded by `1/|x - c|²`. -/
lemma exists_laplacian_pole_eq : ∃ C j₀ : ℝ, 0 ≤ C ∧ 0 < j₀ ∧
    ∀ (c : R3) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 → ∃ j : R3 → ℝ,
      Integrable j ∧ (∀ x, 0 ≤ j x) ∧ j₀ ≤ ∫ x, j x ∧
      (∀ᵐ x, j x ≤ C * (ball c 1).indicator (pointKernel c ε) x) ∧
      ∀ᵐ x, |Δ (pole c 1 4 ε) x + j x| ≤ C * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x := by
  obtain ⟨B, hB, hglue⟩ := exists_glue_le
  obtain ⟨Λ, hΛ, hker⟩ := exists_integral_pointKernel_le
  set β := expNegInvGlue (1 / 8) with hβ
  have hβ0 : 0 < β := expNegInvGlue.pos_of_pos (by norm_num)
  set V := volume.real (ball (0 : R3) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨3 * B, β / 2 * V, by positivity, by positivity, fun c ε hε hε' => ?_⟩
  let σ : R3 → ℝ := fun x => √(ε ^ 2 + ‖x - c‖ ^ 2)
  have hσ : ∀ x, σ x ^ 2 = ε ^ 2 + ‖x - c‖ ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hσ0 : ∀ x, 0 < σ x := fun x => Real.sqrt_pos.2 (by positivity)
  have hσf : ∀ x, ‖x - c‖ ≤ σ x := fun x => Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hσc : Continuous σ := by fun_prop
  let j : R3 → ℝ := fun x => 3 * ε ^ 2 * expNegInvGlue ((1 - σ x) / 4) / σ x ^ 5
  have hj0 : ∀ x, 0 ≤ j x := fun x =>
    div_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _)) (pow_nonneg (hσ0 x).le 5)
  have hjm : AEStronglyMeasurable j volume :=
    ((continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
      ((continuous_const.sub hσc).div_const 4))).div (hσc.pow 5) fun x =>
        (pow_pos (hσ0 x) 5).ne').aestronglyMeasurable
  have hj1 : ∀ᵐ x, j x ≤ 3 * B * (ball c 1).indicator (pointKernel c ε) x := by
    filter_upwards [ae_norm_sub_pos c] with x hx
    by_cases hx1 : x ∈ ball c 1
    · rw [Set.indicator_of_mem hx1]
      have h1 : expNegInvGlue ((1 - σ x) / 4) ≤ B :=
        (le_abs_self _).trans (hglue _ (by linarith [hσ0 x])).1
      have h2 : ‖x - c‖ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2 ≤ σ x ^ 5 := by
        rw [add_comm (‖x - c‖ ^ 2), ← hσ x]
        calc ‖x - c‖ * (σ x ^ 2) ^ 2 ≤ σ x * (σ x ^ 2) ^ 2 := by gcongr; exact hσf x
          _ = σ x ^ 5 := by ring
      calc j x ≤ 3 * ε ^ 2 * B / (‖x - c‖ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2) := by
            simp only [j]
            gcongr
        _ = _ := by rw [pointKernel]; ring
    · rw [Set.indicator_of_notMem hx1, mul_zero]
      rw [mem_ball_iff_norm, not_lt] at hx1
      have h1 : (1 - σ x) / 4 ≤ 0 := by linarith [hσf x]
      simp [j, expNegInvGlue.zero_of_nonpos h1]
  have ij : Integrable j := by
    refine ((((hker c ε hε).1.indicator (measurableSet_ball (x := c) (ε := 1))).const_mul
      (3 * B)).mono' hjm ?_)
    filter_upwards [hj1] with x hx
    rwa [Real.norm_of_nonneg (hj0 x)]
  refine ⟨j, ij, hj0, ?_, hj1, ?_⟩
  · have h1 : ∀ x ∈ ball c ε, β / 2 * (ε ^ 3)⁻¹ ≤ j x := fun x hx => by
      rw [mem_ball_iff_norm] at hx
      have h2 : σ x ^ 2 ≤ 2 * ε ^ 2 := by
        rw [hσ x]
        nlinarith [norm_nonneg (x - c)]
      have h3 : σ x ≤ 3 / 2 * ε := abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
      have h4 : β ≤ expNegInvGlue ((1 - σ x) / 4) := expNegInvGlue.monotone (by linarith)
      have h5 : σ x ^ 5 ≤ 6 * ε ^ 5 := by
        calc σ x ^ 5 = (σ x ^ 2) ^ 2 * σ x := by ring
          _ ≤ (2 * ε ^ 2) ^ 2 * (3 / 2 * ε) := by gcongr
          _ = 6 * ε ^ 5 := by ring
      calc β / 2 * (ε ^ 3)⁻¹ = 3 * ε ^ 2 * β / (6 * ε ^ 5) := by
            field_simp
            ring
        _ ≤ j x := by
            simp only [j]
            have h6 := pow_pos (hσ0 x) 5
            have h7 := expNegInvGlue.nonneg ((1 - σ x) / 4)
            gcongr
    have h2 : volume.real (ball c ε) = ε ^ 3 * V := by
      rw [Measure.real, Measure.addHaar_ball volume c hε.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [hV, Measure.real]
    calc β / 2 * V = ∫ x in ball c ε, β / 2 * (ε ^ 3)⁻¹ := by
          rw [setIntegral_const, h2, smul_eq_mul]
          field_simp
      _ ≤ ∫ x in ball c ε, j x := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          ij.integrableOn measurableSet_ball h1
      _ ≤ _ := setIntegral_le_integral ij (ae_of_all _ hj0)
  · filter_upwards [ae_norm_sub_pos c] with x hx
    have h1 := laplacian_pole (c := c) (R := 1) (by simp) four_pos hε x (σ := σ x) rfl rfl
    have hs := hσ0 x
    have e1 : Δ (pole c 1 4 ε) x + j x = (4⁻¹ ^ 2 * glue₂ ((1 - σ x) / 4) * σ x -
        ε ^ 2 / σ x ^ 2 * (4⁻¹ ^ 2 * glue₂ ((1 - σ x) / 4) * σ x +
          3 * (4⁻¹ * glue₁ ((1 - σ x) / 4)))) * (σ x ^ 2)⁻¹ := by
      rw [h1]
      simp only [j]
      field_simp
      ring
    by_cases hx1 : σ x < 1
    · have h2 : x ∈ ball c 1 := mem_ball_iff_norm.2 ((hσf x).trans_lt hx1)
      rw [Set.indicator_of_mem h2, e1, abs_mul, abs_of_pos (by positivity : 0 < (σ x ^ 2)⁻¹)]
      obtain ⟨-, g1, g2⟩ := hglue ((1 - σ x) / 4) (by linarith)
      have h3 : ε ^ 2 / σ x ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), hσ x]
        nlinarith [sq_nonneg ‖x - c‖]
      have h4 : (σ x ^ 2)⁻¹ ≤ (‖x - c‖ ^ 2)⁻¹ := by
        gcongr
        exact hσf x
      have h5 : |4⁻¹ ^ 2 * glue₂ ((1 - σ x) / 4) * σ x| ≤ 1 / 16 * B := by
        rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹ ^ 2)]
        nlinarith [mul_le_mul g2 hx1.le hs.le hB]
      have h6 : |3 * (4⁻¹ * glue₁ ((1 - σ x) / 4))| ≤ 3 / 4 * B := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
        linarith
      refine mul_le_mul ?_ h4 (by positivity) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (ε ^ 2 / σ x ^ 2), abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / σ x ^ 2)]
      have h7 := mul_le_mul h3 ((abs_add_le _ _).trans (add_le_add h5 h6)) (abs_nonneg _)
        zero_le_one
      linarith
    · obtain ⟨-, g1, g2⟩ := glue_of_nonpos (by linarith : (1 - σ x) / 4 ≤ 0)
      rw [e1, g1, g2]
      simp only [mul_zero, zero_mul, add_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) x)

omit [CompleteSpace F] in
/-- The equation for a partial derivative, against a test function. -/
lemma HasH2Laplacian.integral_laplacian_smul {w : R3 → F} {g : Fin 3 → R3 → F} {l : R3 → F}
    (h : HasH2Laplacian w g l) {η : R3 → ℝ} (hη : IsTest η) (a : Fin 3) :
    ∫ x, Δ η x • g a x = -∫ x, partialDeriv a η x • l x := by
  have h2 := h.hasH1Gradient.weak _ hη.laplacian a
  rw [partialDeriv_laplacian hη.smooth, h.weak _ (hη.partialDeriv a)] at h2
  rw [h2, neg_neg]

/-- **Bounded gradients.** -/
theorem HasH2Laplacian.exists_gradient_le {w : R3 → F} {g : Fin 3 → R3 → F} {l : R3 → F}
    (h : HasH2Laplacian w g l) (hl : IsPotentialBounded l) : ∃ C, ∀ a, ∀ᵐ x, ‖g a x‖ ≤ C := by
  obtain ⟨u, H, hu, -⟩ := h.exists_testLimit
  obtain ⟨C, j₀, hC, hj₀, hpole⟩ := exists_laplacian_pole_eq
  obtain ⟨C', hC', hgrad⟩ := exists_partialDeriv_pole_le
  obtain ⟨B, hB⟩ := hl
  obtain ⟨A, hA⟩ := exists_integral_ball_inv_sq_le
  -- one derivative
  have key : ∀ a, ∃ K, ∀ᵐ x, ‖g a x‖ ≤ K := fun a => by
    have hga := hu.hasH1Gradient_gradient a
    obtain ⟨B', hB'⟩ := IsPotentialBounded.of_mul (l := fun x => ‖g a x‖ ^ 2) hga hga
      (hga.memLp.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun x => by rw [norm_pow, norm_norm, sq])
    set K := C * (1 / 2 * A + 1 / 2 * B') + C' * B with hK
    refine ⟨K / j₀, ?_⟩
    have hloc : LocallyIntegrable (g a) volume := hga.memLp.locallyIntegrable (by norm_num)
    filter_upwards [ae_tendsto_integral_kernel hloc 1] with c hc
    obtain ⟨hc1, hc2⟩ := hc
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), j₀ * ‖g a c‖ ≤ K + C * ∫ x, pointKernel c ε x *
        (ball c 1).indicator (fun x => ‖g a x - g a c‖) x := by
      filter_upwards [hc1, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε i1 hε
      obtain ⟨j, ij, hj0, hj1, hj2, hj3⟩ := hpole c ε hε.1 hε.2
      have hP : IsTest (pole c 1 4 ε) := isTest_pole four_pos hε.1
      -- the equation, tested with the pole
      have e1 := h.integral_laplacian_smul hP a
      have n1 : ‖∫ x, Δ (pole c 1 4 ε) x • g a x‖ ≤ C' * B := by
        rw [e1, norm_neg]
        obtain ⟨i2, h2⟩ := hB c
        refine (norm_integral_le_of_norm_le (i2.const_mul C') ?_).trans ?_
        · filter_upwards [ae_norm_sub_pos c] with x hx
          rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hgrad c ε hε.1 a x (sub_ne_zero.1 (norm_pos_iff.1 hx)))
            (norm_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h2 hC'
      obtain ⟨i3, h3⟩ := hA c
      obtain ⟨i4, h4⟩ := hB' c
      have hbd : ∀ᵐ x, ‖(Δ (pole c 1 4 ε) x + j x) • g a x‖ ≤
          C * (1 / 2 * (ball c 1).indicator (fun x => (‖x - c‖ ^ 2)⁻¹) x +
            1 / 2 * ((‖x - c‖ ^ 2)⁻¹ * ‖‖g a x‖ ^ 2‖)) := by
        filter_upwards [hj3] with x hx
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [norm_pow, norm_norm]
        by_cases hx1 : x ∈ ball c 1
        · rw [Set.indicator_of_mem hx1]
          have : 0 ≤ (‖x - c‖ ^ 2)⁻¹ := by positivity
          nlinarith [mul_nonneg this (sq_nonneg (‖g a x‖ - 1))]
        · rw [Set.indicator_of_notMem hx1]
          simp only [zero_mul, mul_zero, zero_add]
          positivity
      have ib := ((i3.const_mul (1 / 2)).add (i4.const_mul (1 / 2))).const_mul C
      have n2 : ‖∫ x, (Δ (pole c 1 4 ε) x + j x) • g a x‖ ≤ C * (1 / 2 * A + 1 / 2 * B') := by
        refine (norm_integral_le_of_norm_le ib hbd).trans ?_
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ hC
        have e2 := integral_add (i3.const_mul (1 / 2)) (i4.const_mul (1 / 2))
        refine e2.trans_le ?_
        rw [integral_const_mul, integral_const_mul]
        linarith
      have i5 : Integrable fun x => (Δ (pole c 1 4 ε) x + j x) • g a x :=
        ib.mono' ((hP.laplacian.smooth.continuous.aestronglyMeasurable.add
          ij.aestronglyMeasurable).smul hga.memLp.aestronglyMeasurable) hbd
      have i6 : Integrable fun x => Δ (pole c 1 4 ε) x • g a x :=
        L2Limit.integrable_smul hP.laplacian.memLp hga.memLp
      have i7 : Integrable fun x => j x • g a x := by
        refine (i5.sub i6).congr (ae_of_all _ fun x => ?_)
        simp only [Pi.sub_apply, add_smul, add_sub_cancel_left]
      have e5 : ∫ x, j x • g a x = (∫ x, (Δ (pole c 1 4 ε) x + j x) • g a x) -
          ∫ x, Δ (pole c 1 4 ε) x • g a x := by
        rw [← integral_sub i5 i6]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [add_smul, add_sub_cancel_left]
      have n3 : ‖∫ x, j x • g a x‖ ≤ K := by
        rw [e5]
        exact (norm_sub_le _ _).trans (add_le_add n2 n1)
      -- the value at the point
      have hbd' : ∀ᵐ x, ‖j x • (g a x - g a c)‖ ≤
          C * (pointKernel c ε x * (ball c 1).indicator (fun x => ‖g a x - g a c‖) x) := by
        filter_upwards [hj2] with x hx
        rw [norm_smul, Real.norm_of_nonneg (hj0 x)]
        refine (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (le_of_eq ?_)
        by_cases hx1 : x ∈ ball c 1
        · rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx1, mul_assoc]
        · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx1]
          simp
      have n4 : ‖∫ x, j x • (g a x - g a c)‖ ≤ C * ∫ x, pointKernel c ε x *
          (ball c 1).indicator (fun x => ‖g a x - g a c‖) x := by
        rw [← integral_const_mul]
        exact norm_integral_le_of_norm_le (i1.const_mul C) hbd'
      have e6 : (∫ x, j x) • g a c = (∫ x, j x • g a x) - ∫ x, j x • (g a x - g a c) := by
        have i8 : Integrable fun x => j x • g a c := ij.smul_const _
        have e7 : ∫ x, j x • (g a x - g a c) = (∫ x, j x • g a x) - ∫ x, j x • g a c := by
          rw [← integral_sub i7 i8]
          simp only [smul_sub]
        rw [e7, sub_sub_cancel, integral_smul_const]
      calc j₀ * ‖g a c‖ ≤ (∫ x, j x) * ‖g a c‖ := by gcongr
        _ = ‖(∫ x, j x) • g a c‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hj₀.le.trans hj1)]
        _ ≤ _ := by
            rw [e6]
            exact (norm_sub_le _ _).trans (add_le_add n3 n4)
    have h2 : Tendsto (fun ε => K + C * ∫ x, pointKernel c ε x *
        (ball c 1).indicator (fun x => ‖g a x - g a c‖) x) (𝓝[>] 0) (𝓝 (K + C * 0)) :=
      (hc2.const_mul C).const_add K
    have h3 := ge_of_tendsto h2 h1
    rw [le_div_iff₀ hj₀]
    linarith
  choose K hK using key
  refine ⟨∑ a, |K a|, fun a => ?_⟩
  filter_upwards [hK a] with x hx
  exact hx.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))

end MolecularGround
