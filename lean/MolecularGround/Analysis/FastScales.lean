module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.FastEstimate

/-!
# The weighted estimate over all scales

The right side of the weighted estimate is a sum over the scales `(3/2)^k` of integrals over one
patch. The bound in the sector of complex scales makes this sum finite.
-/

open MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {q S : ℝ}

lemma complexRadius_mul {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    complexRadius (a * w) (a * s) = a * complexRadius w s := by
  have h1 : 0 < ((a : ℂ) * w).re := by simpa using mul_pos ha hw
  have h2 := complexRadius_sq h1 (a * s)
  have h3 := complexRadius_sq hw s
  have h4 := complexRadius_re_pos h1 (a * s)
  have h5 : 0 < ((a : ℂ) * complexRadius w s).re := by
    simpa using mul_pos ha (complexRadius_re_pos hw s)
  have h6 : complexRadius (a * w) (a * s) ^ 2 = (a * complexRadius w s) ^ 2 := by
    rw [h2, mul_pow (a : ℂ) (complexRadius w s), h3]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h7 | h7
  · exact h7
  · rw [h7, Complex.neg_re] at h4
    linarith

lemma fastRadius_rescale {e : ℂ} (hϑ : 0 < e.re) (hq : 0 < q) (hS : 0 < S) {y : Config n}
    (hy : 0 < ‖others j y‖) : fastRadius j e (rescale j (q * S) S y) =
      S * complexRadius ((q * e : ℂ) * ‖others j y‖) ‖pos y j‖ := by
  have h1 : ‖others j (rescale j (q * S) S y)‖ = q * S * ‖others j y‖ := by
    rw [others_rescale, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖pos (rescale j (q * S) S y) j‖ = S * ‖pos y j‖ := by
    rw [pos_rescale_self, norm_smul, Real.norm_of_nonneg hS.le]
  have h3 : 0 < q * S * ‖others j y‖ := by positivity
  have h4 : 0 < ((q * e : ℂ) * ‖others j y‖).re := by
    simpa using mul_pos (mul_pos hq hϑ) hy
  rw [fastRadius, fastAngle, h1, h2, ← complexRadius_mul h3 hϑ, ← complexRadius_mul hS h4,
    mul_div_cancel₀ _ h3.ne']
  congr 1
  push_cast
  ring

lemma atScale_rescale (u : ℝ → Config n → ℂ) (hq : 0 < q) (S : ℝ) (e : ℂ) (y : Config n) :
    atScale j u e (rescale j (q * S) S y) = atScale j u (q * e) (S • y) := by
  have h1 : ((q : ℂ) * e).re = q * e.re := by simp
  have h2 : ((q : ℂ) * e).im = q * e.im := by simp
  have h3 : -(q * e.im) / (q * e.re) = -e.im / e.re := by
    rw [← mul_neg, mul_div_mul_left _ _ hq.ne']
  rw [atScale_smul, atScale, stretch_eq, rescale_rescale, one_mul, h1, h2, h3, mul_comm q e.re,
    mul_assoc]

/-- On a patch the two functions differ by the factor with the logarithm. -/
lemma turnedWave_rescale (D γ : ℝ) (u : ℝ → Config n → ℂ) (r₀ : ℝ) {e : ℂ} (hϑ : 0 < e.re)
    (hq : 0 < q) (hS : 0 < S) {y : Config n} (hy : 0 < ‖others j y‖) :
    turnedWave j D γ e u r₀ (rescale j (q * S) S y) =
      Complex.exp (-(γ * e * fastLog j r₀ (rescale j (q * S) S y))) *
        scaledWave D j u S (q * e) y := by
  rw [turnedWave, scaledWave, fastRadius_rescale hϑ hq hS hy, atScale_rescale u hq,
    ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  ring

/-- Integrals over the image of a set under `rescale`. -/
lemma lintegral_image_rescale {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (A : Set (Config n))
    (F : Config n → ℝ≥0∞) : ∫⁻ x in A, F (rescale j a b x) ≤ ∫⁻ x in rescale j a b '' A, F x ∧
      ∀ M, a ≤ M → b ≤ M → ∫⁻ x in rescale j a b '' A, F x ≤
        ENNReal.ofReal (M ^ Module.finrank ℝ (Config n)) * ∫⁻ x in A, F (rescale j a b x) := by
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  set d := |LinearMap.det (rescaleL j a b)| with hd
  have hd1 : 1 ≤ d := one_le_abs_det_rescaleL ha hb
  have h1 : ∫⁻ x in A, F (rescale j a b x) =
      ENNReal.ofReal d⁻¹ * ∫⁻ x in rescale j a b '' A, F x := by
    have h2 := (rescaleHomeo j ha0 hb0).measurableEmbedding.lintegral_map (μ := volume.restrict A) F
    change ∫⁻ x, F x ∂((volume.restrict A).map (rescale j a b)) =
      ∫⁻ x in A, F (rescale j a b x) at h2
    rw [← h2, map_rescale_restrict ha0 hb0, lintegral_smul_measure, smul_eq_mul, abs_inv]
  rw [h1]
  constructor
  · refine mul_le_of_le_one_left' ?_
    rw [ENNReal.ofReal_le_one]
    exact inv_le_one_of_one_le₀ hd1
  · intro M haM hbM
    have hM : 0 ≤ M := by linarith
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left' ?_
    rw [ENNReal.one_le_ofReal, ← div_eq_mul_inv, one_le_div (by linarith)]
    exact abs_det_rescaleL_le (by linarith) (by linarith) haM hbM

variable {mol : Molecule} {D c C : ℝ} {u : ℝ → Config n → ℂ} {δ ρ r₀ γ : ℝ} {e : ℂ}

lemma conePatch_distances {y : Config n} (hy : y ∈ conePatch j X₀ δ) :
    1 ≤ ‖others j y‖ ∧ ‖others j y‖ ≤ 3 / 2 ∧ ‖others j y‖⁻¹ • y ∈ closedBall X₀ δ := by
  obtain ⟨⟨τ, z⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := hy
  have h0 : 0 < τ := by
    have : (1 : ℝ) ≤ τ := h1
    linarith
  have h5 : ‖others j (τ • z)‖ = τ := by
    rw [others_smul, norm_smul, Real.norm_of_nonneg h0.le, show ‖others j z‖ = 1 from h3, mul_one]
  beta_reduce
  rw [h5, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  exact ⟨h1, h2, h4⟩

/-- The function in turned coordinates on one patch. -/
lemma lintegral_turnedWave_le (hγ : 0 ≤ γ) (hϑ : 0 < e.re) (hq : 1 ≤ q) (hS : 1 ≤ S)
    (h0 : 0 < r₀) (hr₀ : r₀ ≤ q * S) (hP : IsPatch j c (conePatch j X₀ δ)) {B : ℝ}
    (hB : eLpNorm (scaledWave D j u S (q * e)) 2 (volume.restrict (conePatch j X₀ δ)) ≤
      ENNReal.ofReal (Real.exp B)) :
    ∫⁻ x in rescale j (q * S) S '' conePatch j X₀ δ, ‖turnedWave j D γ e u r₀ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((q * S) ^ Module.finrank ℝ (Config n) * Real.exp (2 * B)) := by
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := by linarith
  have hqS : 1 ≤ q * S := one_le_mul_of_one_le_of_one_le hq hS
  refine ((lintegral_image_rescale hqS hS _ _).2 (q * S) le_rfl
    (le_mul_of_one_le_left hS0.le hq)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  have h1 : ∫⁻ y in conePatch j X₀ δ, ‖turnedWave j D γ e u r₀ (rescale j (q * S) S y)‖ₑ ^ 2 ≤
      ∫⁻ y in conePatch j X₀ δ, ‖scaledWave D j u S (q * e) y‖ₑ ^ 2 := by
    refine setLIntegral_mono' hP.compact.measurableSet fun y hy => ?_
    have hy1 := (conePatch_distances hy).1
    have hy0 : 0 < ‖others j y‖ := by linarith
    refine pow_le_pow_left' ?_ 2
    rw [turnedWave_rescale D γ u r₀ hϑ hq0 hS0 hy0, eNorm_mul]
    refine mul_le_of_le_one_left' ?_
    rw [← ofReal_norm, ENNReal.ofReal_le_one, Complex.norm_exp, Real.exp_le_one_iff]
    have h2 : 0 ≤ fastLog j r₀ (rescale j (q * S) S y) := by
      refine mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div h0).2 (hr₀.trans ?_)))
      rw [others_rescale, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hy1
    have h3 : (-(γ * e * fastLog j r₀ (rescale j (q * S) S y) : ℂ)).re =
        -(γ * e.re * fastLog j r₀ (rescale j (q * S) S y)) := by simp
    rw [h3, neg_nonpos]
    positivity
  refine h1.trans ?_
  have h2 : MemLp (scaledWave D j u S (q * e)) 2 (volume.restrict (conePatch j X₀ δ)) :=
    hB.trans_lt ENNReal.ofReal_lt_top
  rw [← eLpNorm_two_sq h2.aestronglyMeasurable, two_mul, Real.exp_add, ← sq,
    ENNReal.ofReal_pow (Real.exp_pos B).le]
  exact pow_le_pow_left' hB 2

section Cut

variable {L M R₁ T k κ ϑ : ℝ} {η b : Config n → ℝ} {g : ℝ → ℝ} {x : Config n}

/-- The terms with derivatives of the cutoff. -/
def cutTerm (j : Fin n) (q D ϑ : ℝ) (b : Config n → ℝ) (g : ℝ → ℝ) (x : Config n) : ℝ :=
  21 * (∑ p, partialDeriv p (fastCutoff j q b g) x ^ 2) / ϑ + 2 * D * fastCutoff j q b g x *
    |∑ p, x p / ‖others j x‖ * partialDeriv p (fastCutoff j q b g) x|

variable (hc : IsDirectionCut X₀ ρ L η b) (hg : IsRadialCut r₀ R₁ M g) (hD : 0 ≤ D) (hq : 1 ≤ q)
  (hϑ : 0 < ϑ) (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖)

include hc hg hD hq hϑ hs

lemma cutTerm_le (hr : 1 ≤ ‖others j x‖) (hM : 0 ≤ M) (hϑ1 : ϑ ≤ 1) :
    cutTerm j q D ϑ b g x ≤
      (42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M) * (q ^ 2 / (ϑ * ‖others j x‖)) := by
  have hr0 : 0 < ‖others j x‖ := by linarith
  set r := ‖others j x‖ with hrd
  have hb := hc.right_mem (fastDirection j q x)
  have hg1 := hg.mem r
  have hg2 := hg.deriv_le r hr0
  have h1 := sum_sq_partialDeriv_fastCutoff_le hr0 hc.smooth_right hg.smooth hq hs
    (hc.right_le (fastDirection j q x))
  have h3 : |b (fastDirection j q x) * deriv g r| ≤ M / r := by
    rw [abs_mul, abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans hg2
  have hri : (1 / r) ^ 2 ≤ 1 / r := by
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hr0).2 hr)
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have h4 : ∑ p, partialDeriv p (fastCutoff j q b g) x ^ 2 ≤
      (2 * M ^ 2 + 32 * L ^ 2) * q ^ 2 * (1 / r) := by
    refine h1.trans ?_
    rw [← hrd]
    have e1 : (b (fastDirection j q x) * deriv g r) ^ 2 ≤ M ^ 2 * q ^ 2 * (1 / r) := by
      calc _ = |b (fastDirection j q x) * deriv g r| ^ 2 := (sq_abs _).symm
        _ ≤ (M / r) ^ 2 := by gcongr
        _ = M ^ 2 * 1 * (1 / r) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have e2 : (g r * (4 * L * q / r)) ^ 2 ≤ 16 * L ^ 2 * q ^ 2 * (1 / r) := by
      calc _ = g r ^ 2 * (16 * L ^ 2 * q ^ 2) * (1 / r) ^ 2 := by ring
        _ ≤ 1 * (16 * L ^ 2 * q ^ 2) * (1 / r) := by
            gcongr
            exact pow_le_one₀ hg1.1 hg1.2
        _ = _ := by ring
    linarith
  have h5 : fastCutoff j q b g x ≤ 1 := by
    rw [fastCutoff]
    exact (mul_le_of_le_one_right hb.1 hg1.2).trans hb.2
  rw [cutTerm, sum_mul_partialDeriv_fastCutoff hr0 hc.smooth_right hg.smooth, ← hrd]
  calc _ ≤ 21 * ((2 * M ^ 2 + 32 * L ^ 2) * q ^ 2 * (1 / r)) / ϑ + 2 * D * 1 * (M / r) := by
        gcongr
    _ = (42 * M ^ 2 + 672 * L ^ 2) * (q ^ 2 / (ϑ * r)) + 2 * D * M * (1 / r) := by
        field_simp
        ring
    _ ≤ (42 * M ^ 2 + 672 * L ^ 2) * (q ^ 2 / (ϑ * r)) + 2 * D * M * (q ^ 2 / (ϑ * r)) := by
        gcongr
        nlinarith
    _ = _ := by ring

omit hD hϑ in
/-- The terms with derivatives of the cutoff vanish in the inner cone between the two ends. -/
lemma cutTerm_eq_zero (hr0 : 0 < ‖others j x‖) (h1 : 2 * r₀ < ‖others j x‖)
    (h2 : ‖others j x‖ < R₁) (hx : fastDirection j q x ∈ ball X₀ (2 * ρ)) :
    cutTerm j q D ϑ b g x = 0 := by
  have e1 : deriv g ‖others j x‖ = 0 := by
    have : g =ᶠ[𝓝 ‖others j x‖] fun _ => 1 := by
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy using hg.eq_one y ⟨hy.1.le, hy.2.le⟩
    rw [this.deriv_eq, deriv_const]
  have e2 : fderiv ℝ b (fastDirection j q x) = 0 := by
    have : b =ᶠ[𝓝 (fastDirection j q x)] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hc.right_eq_one y (ball_subset_closedBall hy)
    rw [this.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have e3 := sum_sq_partialDeriv_fastCutoff_le hr0 hc.smooth_right hg.smooth hq hs
    (by rw [e2, norm_zero] : ‖fderiv ℝ b (fastDirection j q x)‖ ≤ 0)
  have e4 : ∑ p, partialDeriv p (fastCutoff j q b g) x ^ 2 = 0 := by
    refine le_antisymm (e3.trans_eq ?_) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    rw [e1]
    ring
  rw [cutTerm, sum_mul_partialDeriv_fastCutoff hr0 hc.smooth_right hg.smooth, e1, e4]
  simp

/-- The weight where the cutoff varies. -/
lemma exp_mul_cutTerm_le (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ ‖others j x‖) (hM : 0 ≤ M) (hϑ1 : ϑ ≤ 1)
    (hk : 0 ≤ k) (hκ : 0 ≤ κ) :
    Real.exp (-fastWeight j q k κ T r₀ η x) * cutTerm j q D ϑ b g x ≤
      (42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M) * (q ^ 2 / (ϑ * ‖others j x‖)) *
        (Real.exp (-(2 * κ * ‖others j x‖)) * (Real.exp (4 * κ * r₀) +
          if R₁ ≤ ‖others j x‖ then Real.exp (2 * κ * T) else 0)) := by
  have hr1 : 1 ≤ ‖others j x‖ := hr₀.trans hr
  have hr0 : 0 < ‖others j x‖ := by linarith
  have h1 := cutTerm_le hc hg hD hq hϑ hs hr1 hM hϑ1
  set r := ‖others j x‖ with hrd
  have h2 : 0 ≤ cutTerm j q D ϑ b g x := by
    have := mul_nonneg (hc.right_mem (fastDirection j q x)).1 (hg.mem r).1
    have h3 : 0 ≤ fastCutoff j q b g x := this
    rw [cutTerm]
    positivity
  have hlog : 0 ≤ k * Real.log (r / r₀) :=
    mul_nonneg hk (Real.log_nonneg ((one_le_div (by linarith)).2 hr))
  have hη := hc.left_mem (fastDirection j q x)
  have hT1 : r ≤ √(T ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg T])
  have hT2 : T ≤ √(T ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  have hif : 0 ≤ if R₁ ≤ r then Real.exp (2 * κ * T) else 0 := by
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  -- A lower bound of the weight gives the claim.
  have key : Real.exp (-fastWeight j q k κ T r₀ η x) ≤ Real.exp (-(2 * κ * r)) *
      (Real.exp (4 * κ * r₀) + if R₁ ≤ r then Real.exp (2 * κ * T) else 0) →
      Real.exp (-fastWeight j q k κ T r₀ η x) * cutTerm j q D ϑ b g x ≤ _ := fun h =>
    (mul_le_mul h h1 h2 (by positivity)).trans_eq (mul_comm _ _)
  have hrη : 0 ≤ r * η (fastDirection j q x) ^ 2 := by positivity
  by_cases c1 : r ≤ 2 * r₀
  · refine key ?_
    calc _ ≤ Real.exp 0 := by
          refine Real.exp_le_exp.2 ?_
          rw [fastWeight, ← hrd]
          have : 0 ≤ 2 * κ * (r * η (fastDirection j q x) ^ 2 + (√(T ^ 2 + r ^ 2) - T)) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
      _ ≤ Real.exp (-(2 * κ * r)) * Real.exp (4 * κ * r₀) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith
      _ ≤ _ := by gcongr; linarith
  · by_cases c2 : R₁ ≤ r
    · refine key ?_
      rw [ite_eq_left c2]
      calc _ ≤ Real.exp (-(2 * κ * r)) * Real.exp (2 * κ * T) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            rw [fastWeight, ← hrd]
            have : 2 * κ * (r - T) ≤
                2 * κ * (r * η (fastDirection j q x) ^ 2 + (√(T ^ 2 + r ^ 2) - T)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
        _ ≤ _ := by
            gcongr
            linarith [Real.exp_pos (4 * κ * r₀)]
    · by_cases c3 : fastDirection j q x ∈ ball X₀ (2 * ρ)
      · rw [cutTerm_eq_zero hc hg hq hs hr0 (not_le.1 c1) (not_le.1 c2) c3, mul_zero]
        positivity
      · refine key ?_
        calc _ ≤ Real.exp (-(2 * κ * r)) * 1 := by
              rw [mul_one]
              refine Real.exp_le_exp.2 ?_
              rw [fastWeight, ← hrd, hc.left_eq_one _ c3]
              have : 2 * κ * r ≤ 2 * κ * (r * 1 ^ 2 + (√(T ^ 2 + r ^ 2) - T)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              linarith
          _ ≤ _ := by
              gcongr
              have : 1 ≤ Real.exp (4 * κ * r₀) := Real.one_le_exp (by positivity)
              linarith

end Cut

/-! ### Growth in the scale -/

/-- A cube root is small against a linear term, up to a constant. -/
lemma cube_root_le {A a z : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hq : 0 < q) (hz : 0 ≤ z) :
    A * z ^ (1 / 3 : ℝ) ≤ a * (z / q ^ 2) + A * √(A / a) * q := by
  set y := z ^ (1 / 3 : ℝ) / q with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : z ^ (1 / 3 : ℝ) = y * q := by rw [hy]; field_simp
  have h2 : z = y ^ 3 * q ^ 3 := by
    rw [← mul_pow, ← h1, ← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  have h3 : z / q ^ 2 = y ^ 3 * q := by
    rw [h2]
    field_simp
  rw [h1, h3]
  have h4 : A * y ≤ a * y ^ 3 + A * √(A / a) := by
    by_cases hc : y ≤ √(A / a)
    · have : 0 ≤ a * y ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hc hA
      linarith
    · have h5 : A / a ≤ y ^ 2 := (Real.sqrt_le_left hy0).1 (not_le.1 hc).le
      rw [div_le_iff₀ ha] at h5
      have h6 : A * y ≤ y ^ 2 * a * y := by gcongr
      have : 0 ≤ A * √(A / a) := by positivity
      linarith
  calc _ = A * y * q := by ring
    _ ≤ (a * y ^ 3 + A * √(A / a)) * q := by gcongr
    _ = _ := by ring

lemma pow_mul_exp_neg_le {β z : ℝ} (hβ : 0 < β) (hz : 0 ≤ z) (N : ℕ) :
    z ^ N * Real.exp (-(β * z)) ≤ N.factorial * (1 / β) ^ N := by
  have h1 := Real.pow_div_factorial_le_exp (β * z) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc z ^ N = (1 / β) ^ N * (β * z) ^ N := by rw [← mul_pow]; field_simp
    _ ≤ (1 / β) ^ N * (Real.exp (β * z) * N.factorial) := by gcongr
    _ = _ := by ring

/-- The product of all factors on the scale `z = q S`. -/
lemma scale_factor_le {a K ϑ z T R₁ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hq : 1 ≤ q) (hϑ : 0 < ϑ)
    (hz : 1 ≤ z) (N : ℕ)
    (hR : 2 / 3 * R₁ ≤ z → z ^ N * Real.exp (-(a * ϑ / (2 * q ^ 2) * z)) *
      (Real.exp (12 * C * √(24 * C / a) * ϑ * q) * Real.exp (2 * (a * ϑ / q ^ 2) * T)) ≤ 1) :
    Real.exp (-(2 * (a * ϑ / q ^ 2) * z)) * (Real.exp (4 * (a * ϑ / q ^ 2) * (K * q ^ 3)) +
      if 2 / 3 * R₁ ≤ z then Real.exp (2 * (a * ϑ / q ^ 2) * T) else 0) *
      (z ^ N * Real.exp (2 * (ϑ * (6 * C * z ^ (1 / 3 : ℝ) + a / 2 * (z / q ^ 2))))) ≤
    N.factorial * (2 * q ^ 2 / (a * ϑ)) ^ N *
      Real.exp ((4 * a * K + 12 * C * √(24 * C / a)) * ϑ * q) + 1 := by
  have hq0 : 0 < q := by linarith
  have hz0 : 0 ≤ z := by linarith
  set β := a * ϑ / (2 * q ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  set E := Real.exp (12 * C * √(24 * C / a) * ϑ * q) with hE
  have h1 : Real.exp (-(2 * (a * ϑ / q ^ 2) * z)) *
      Real.exp (2 * (ϑ * (6 * C * z ^ (1 / 3 : ℝ) + a / 2 * (z / q ^ 2)))) ≤
      Real.exp (-(β * z)) * E := by
    rw [← Real.exp_add, hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := cube_root_le (A := 12 * C) (a := a / 2) (by positivity) (by positivity) hq0 hz0
    have h3 : 12 * C / (a / 2) = 24 * C / a := by field_simp; ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 hϑ.le
    have h5 : β * z = ϑ * (a / 2 * (z / q ^ 2)) := by rw [hβ]; field_simp
    have h6 : 2 * (a * ϑ / q ^ 2) * z = 4 * (ϑ * (a / 2 * (z / q ^ 2))) := by field_simp; ring
    rw [h5, h6]
    linarith
  have h7 := pow_mul_exp_neg_le hβ0 hz0 N
  have h8 : 1 / β = 2 * q ^ 2 / (a * ϑ) := by rw [hβ]; field_simp
  rw [h8] at h7
  have h9 : 0 ≤ if 2 / 3 * R₁ ≤ z then Real.exp (2 * (a * ϑ / q ^ 2) * T) else 0 := by
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  calc _ = z ^ N * (Real.exp (-(2 * (a * ϑ / q ^ 2) * z)) *
        Real.exp (2 * (ϑ * (6 * C * z ^ (1 / 3 : ℝ) + a / 2 * (z / q ^ 2))))) *
        (Real.exp (4 * (a * ϑ / q ^ 2) * (K * q ^ 3)) +
          if 2 / 3 * R₁ ≤ z then Real.exp (2 * (a * ϑ / q ^ 2) * T) else 0) := by ring
    _ ≤ z ^ N * (Real.exp (-(β * z)) * E) * (Real.exp (4 * (a * ϑ / q ^ 2) * (K * q ^ 3)) +
          if 2 / 3 * R₁ ≤ z then Real.exp (2 * (a * ϑ / q ^ 2) * T) else 0) := by gcongr
    _ = z ^ N * Real.exp (-(β * z)) * (Real.exp (4 * (a * ϑ / q ^ 2) * (K * q ^ 3)) * E) +
        z ^ N * Real.exp (-(β * z)) * (E *
          if 2 / 3 * R₁ ≤ z then Real.exp (2 * (a * ϑ / q ^ 2) * T) else 0) := by ring
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [hE, ← Real.exp_add]
          have h10 : 4 * (a * ϑ / q ^ 2) * (K * q ^ 3) + 12 * C * √(24 * C / a) * ϑ * q =
              (4 * a * K + 12 * C * √(24 * C / a)) * ϑ * q := by field_simp
          rw [h10]
          gcongr
        · split_ifs with h11
          · exact hR h11
          · simp

lemma cutTerm_of_notMem {D ϑ : ℝ} {b : Config n → ℝ} {g : ℝ → ℝ} {x : Config n}
    (hx : x ∉ tsupport (fastCutoff j q b g)) : cutTerm j q D ϑ b g x = 0 := by
  have h1 : ∀ p, partialDeriv p (fastCutoff j q b g) x = 0 := fun p =>
    partialDeriv_eq_zero_of_notMem_tsupport hx p
  simp [cutTerm, h1]

/-- The scales of the patches. -/
lemma exists_scale {r₀ r : ℝ} (h0 : 0 < r₀) (hr : r₀ ≤ r) :
    ∃ i : ℕ, (3 / 2 : ℝ) ^ i * r₀ ≤ r ∧ r ≤ 3 / 2 * ((3 / 2 : ℝ) ^ i * r₀) := by
  obtain ⟨i, h1, h2⟩ := exists_nat_pow_near ((one_le_div h0).2 hr) (by norm_num : (1 : ℝ) < 3 / 2)
  rw [le_div_iff₀ h0] at h1
  rw [div_lt_iff₀ h0, pow_succ] at h2
  exact ⟨i, h1, by linarith⟩

section Sum

variable {L M R₁ T a K k : ℝ} {η b : Config n → ℝ} {g : ℝ → ℝ}

/-- **The right side of the weighted estimate.** -/
theorem lintegral_cutTerm_le (hγ : 0 ≤ γ) (hϑ : 0 < e.re) (hϑ1 : e.re ≤ 1) (hq : 1 ≤ q)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hM : 0 ≤ M) (hk : 0 ≤ k)
    (hP : IsPatch j c (conePatch j X₀ (3 * ρ))) (hX : ‖pos X₀ j‖ = 1) (hδ : 3 * ρ ≤ 1 / 20)
    (hc : IsDirectionCut X₀ ρ L η b) (hg : IsRadialCut (K * q ^ 3) R₁ M g)
    (hB : ∀ S ≥ q ^ 2, eLpNorm (scaledWave D j u S (q * e)) 2
      (volume.restrict (conePatch j X₀ (3 * ρ))) ≤ ENNReal.ofReal (Real.exp
        (e.re * (6 * C * (q * S) ^ (1 / 3 : ℝ) + a / 2 * (S / q)))))
    (hR : ∀ z, 1 ≤ z → 2 / 3 * R₁ ≤ z → z ^ Module.finrank ℝ (Config n) *
      Real.exp (-(a * e.re / (2 * q ^ 2) * z)) * (Real.exp (12 * C * √(24 * C / a) * e.re * q) *
        Real.exp (2 * (a * e.re / q ^ 2) * T)) ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-fastWeight j q k (a * e.re / q ^ 2) T (K * q ^ 3) η x) *
      ‖turnedWave j D γ e u (K * q ^ 3) x‖ ^ 2 * cutTerm j q D e.re b g x) ≤
    ENNReal.ofReal (3 * ((42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M) * (q ^ 2 / e.re) *
      ((Module.finrank ℝ (Config n)).factorial * (2 * q ^ 2 / (a * e.re)) ^
        Module.finrank ℝ (Config n) *
        Real.exp ((4 * a * K + 12 * C * √(24 * C / a)) * e.re * q) + 1))) := by
  set N := Module.finrank ℝ (Config n) with hN
  set ϑ := e.re with hϑd
  set κ := a * ϑ / q ^ 2 with hκd
  set r₀ := K * q ^ 3 with hr₀d
  set A₃ := 42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M with hA₃
  set Q := N.factorial * (2 * q ^ 2 / (a * ϑ)) ^ N *
    Real.exp ((4 * a * K + 12 * C * √(24 * C / a)) * ϑ * q) + 1 with hQ
  have hq0 : 0 < q := by linarith
  have hκ0 : 0 ≤ κ := by positivity
  have hA0 : 0 ≤ A₃ := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hq3 : q ^ 3 ≤ r₀ := le_mul_of_one_le_left (by positivity) hK
  have hr₀ : 1 ≤ r₀ := (one_le_pow₀ hq).trans hq3
  have hr₀0 : 0 < r₀ := by linarith
  set F : Config n → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-fastWeight j q k κ T r₀ η x) *
      ‖turnedWave j D γ e u r₀ x‖ ^ 2 * cutTerm j q D ϑ b g x) with hF
  set z : ℕ → ℝ := fun i => (3 / 2 : ℝ) ^ i * r₀ with hz
  have hz1 : ∀ i, 1 ≤ z i := fun i =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hr₀
  set I : ℕ → Set (Config n) := fun i =>
    rescale j (q * (z i / q)) (z i / q) '' conePatch j X₀ (3 * ρ) with hI
  set A := coneSet j q X₀ (3 * ρ) r₀ (2 * R₁) with hA
  have hIm : ∀ i, MeasurableSet (I i) := fun i =>
    (hP.compact.image (continuous_rescale _ _)).measurableSet
  have hAm : MeasurableSet A := (isCompact_coneSet hq0 hr₀0 _).measurableSet
  have hcover : A ⊆ ⋃ i, I i ∩ A := fun x hx => by
    obtain ⟨i, i1, i2⟩ := exists_scale hr₀0 hx.1
    have i3 : q * (z i / q) = z i := mul_div_cancel₀ _ hq0.ne'
    refine mem_iUnion.2 ⟨i, mem_image_conePatch hq0 (by have := hz1 i; positivity) ?_ ?_ hx.2.2, hx⟩
    · rwa [i3]
    · rwa [i3]
  -- The integrand vanishes outside of the cone.
  have h1 : ∫⁻ x, F x ≤ ∫⁻ x in ⋃ i, I i ∩ A, F x := by
    rw [← lintegral_indicator (.iUnion fun i => (hIm i).inter hAm)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ⋃ i, I i ∩ A
    · rw [indicator_of_mem hx]
    · have hx1 : x ∉ tsupport (fastCutoff j q b g) := fun h =>
        hx (hcover (tsupport_fastCutoff_subset hc hg hq0 hr₀0 h))
      simp [hF, cutTerm_of_notMem hx1]
  -- One scale.
  have h2 : ∀ i, ∫⁻ x in I i ∩ A, F x ≤ ENNReal.ofReal (A₃ * (q ^ 2 / ϑ) * Q * (2 / 3) ^ i) := by
    intro i
    have hzi := hz1 i
    have hz0 : 0 < z i := by linarith
    have i3 : q * (z i / q) = z i := mul_div_cancel₀ _ hq0.ne'
    have hzr : r₀ ≤ z i := le_mul_of_one_le_left hr₀0.le (one_le_pow₀ (by norm_num))
    have hSi : q ^ 2 ≤ z i / q := by
      rw [le_div_iff₀ hq0]
      linarith
    have hS1 : 1 ≤ z i / q := (one_le_pow₀ hq).trans hSi
    set W := A₃ * (q ^ 2 / (ϑ * z i)) * (Real.exp (-(2 * κ * z i)) * (Real.exp (4 * κ * r₀) +
      if 2 / 3 * R₁ ≤ z i then Real.exp (2 * κ * T) else 0)) with hW
    have hif : 0 ≤ if 2 / 3 * R₁ ≤ z i then Real.exp (2 * κ * T) else 0 := by
      split_ifs
      exacts [(Real.exp_pos _).le, le_rfl]
    have hW0 : 0 ≤ W := by positivity
    have w1 : ∀ x ∈ I i ∩ A, F x ≤ ENNReal.ofReal W * ‖turnedWave j D γ e u r₀ x‖ₑ ^ 2 := by
      rintro x ⟨⟨y, hy, rfl⟩, hxA⟩
      obtain ⟨y1, y2, -⟩ := conePatch_distances hy
      obtain ⟨-, -, -, d4⟩ := coneSet_distances hX hδ hq0 hr₀0 hxA
      have e1 : ‖others j (rescale j (q * (z i / q)) (z i / q) y)‖ = z i * ‖others j y‖ := by
        rw [others_rescale, norm_smul, i3, Real.norm_of_nonneg hz0.le]
      have k1 := exp_mul_cutTerm_le (T := T) (k := k) (κ := κ) hc hg hD hq hϑ d4 hr₀ hxA.1 hM hϑ1
        hk hκ0
      set x := rescale j (q * (z i / q)) (z i / q) y with hx
      have r1 : z i ≤ ‖others j x‖ := by rw [e1]; exact le_mul_of_one_le_right hz0.le y1
      have r2 : ‖others j x‖ ≤ 3 / 2 * z i := by rw [e1]; nlinarith
      have k2 : (if R₁ ≤ ‖others j x‖ then Real.exp (2 * κ * T) else 0) ≤
          if 2 / 3 * R₁ ≤ z i then Real.exp (2 * κ * T) else 0 := by
        split_ifs with c1 c2 c2
        · rfl
        · exact absurd (by linarith) c2
        · exact (Real.exp_pos _).le
        · rfl
      have k3 : Real.exp (-fastWeight j q k κ T r₀ η x) * cutTerm j q D ϑ b g x ≤ W := by
        refine k1.trans ?_
        rw [hW]
        gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ = Real.exp (-fastWeight j q k κ T r₀ η x) * cutTerm j q D ϑ b g x *
            ‖turnedWave j D γ e u r₀ x‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have w2 := lintegral_turnedWave_le (S := z i / q) hγ hϑ hq hS1 hr₀0 (by rw [i3]; exact hzr) hP
      (hB _ hSi)
    refine (setLIntegral_mono' ((hIm i).inter hAm) w1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right ((lintegral_mono_set inter_subset_left).trans w2) _).trans ?_
    rw [← ENNReal.ofReal_mul hW0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [i3, div_div, ← sq]
    have w3 := scale_factor_le (K := K) hC ha hq hϑ hzi N (hR (z i) hzi)
    calc _ = A₃ * (q ^ 2 / (ϑ * z i)) * (Real.exp (-(2 * κ * z i)) * (Real.exp (4 * κ * r₀) +
          if 2 / 3 * R₁ ≤ z i then Real.exp (2 * κ * T) else 0) * (z i ^ N *
          Real.exp (2 * (ϑ * (6 * C * z i ^ (1 / 3 : ℝ) + a / 2 * (z i / q ^ 2)))))) := by
          rw [hW]
          ring
      _ ≤ A₃ * (q ^ 2 / (ϑ * z i)) * Q := by gcongr
      _ = A₃ * (q ^ 2 / ϑ) * Q * (1 / z i) := by field_simp
      _ ≤ A₃ * (q ^ 2 / ϑ) * Q * (2 / 3) ^ i := by
          gcongr
          rw [hz]
          beta_reduce
          calc 1 / ((3 / 2 : ℝ) ^ i * r₀) ≤ 1 / ((3 / 2 : ℝ) ^ i * 1) := by gcongr
            _ = (2 / 3) ^ i := by
                rw [mul_one, one_div, ← inv_pow]
                norm_num
  refine h1.trans ((lintegral_iUnion_le _ _).trans ((tsum_le_tsum h2).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  norm_num
  ring

end Sum

end MolecularGround
