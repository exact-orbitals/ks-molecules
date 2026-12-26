module

public import MolecularGround.Analysis.LeadingMoments
public import MolecularGround.Analysis.DerivativeResolvent
public import MolecularGround.Analysis.NucleusPotential

/-!
# The leading moments of a derivative and of its source

Let `G` be an eigenfunction without moments of an order below `N`, and `D = ζ · ∇G`. The leading
coefficients of the moments of `D` follow from those of `G` (`tendsto_nullDerivative`). The source
in the equation of `D` is the potential's derivative times `G`. Its part `ξ |y|⁻³ G` from the
nucleus at the origin is not in `L²`, but its moments are integrals of moments of `G`
(`exists_tendsto_pole`).
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z b : ℝ} {V : R3 → ℝ} {v w : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {mol : Molecule}
  {u D F F' S : R3 → ℂ}

/-- The moments of a function in `L²` tend to zero. -/
lemma tendsto_moment (hu : MemLp u 2 volume) (i j k q : ℕ) :
    Tendsto (moment 𝓕 r u i j k q) atTop (𝓝 0) := by
  have hs : -(3 / 2) < (q : ℝ) - 1 + (i + j + k) := by
    have : (0 : ℝ) ≤ q + (i + j + k) := by positivity
    linarith
  obtain ⟨C, hC, h⟩ := exists_norm_laplaceIntegral_le hs
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun κ hκ =>
    h _ u 1 zero_le_one (norm_momentKernel_le (r := r) i j k q) hu κ hκ) ?_
  simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (q : ℝ) - 1 + (i + j + k) +
    3 / 2)).const_mul (C * 1 * l2Norm u)

section Integrable

variable (hr : 0 < r) (hF : IntegrableOn F (Metric.closedBall 0 r) volume)
include hr hF

lemma tendsto_moment_succ (i j k q : ℕ) : Tendsto (moment 𝓕 r F i j k (q + 1)) atTop (𝓝 0) := by
  have h1 := integrable_moment_succ (𝓕 := 𝓕) hr hF i j k q
  have h2 : Tendsto (moment 𝓕 r F i j k (q + 1)) atTop (𝓝 (∫ _ : R3, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      ((eventually_ge_atTop 0).mono fun κ _ => ?_) ((eventually_ge_atTop 0).mono fun κ hκ =>
        ae_of_all _ fun y => ?_) h1.norm ?_
    · exact (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun y : R3 => Real.exp (-(κ * ‖y‖)))).smul h1.aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hκ (norm_nonneg y); linarith))
    · filter_upwards [ae_norm_pos] with y hy
      have h3 : Tendsto (fun κ : ℝ => Real.exp (-(κ * ‖y‖))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hy)
      simpa using h3.smul_const (momentKernel 𝓕 r i j k (q + 1) y * F y)
  simpa using h2

/-- Two integrations from infinity. -/
lemma tendsto_moment_one {i j k e : ℕ} (he : 0 < e) {l : ℂ}
    (h : Tendsto (fun κ : ℝ => (κ : ℂ) ^ (e + 2) * moment 𝓕 r F i j k 3 κ) atTop (𝓝 l)) :
    Tendsto (fun κ : ℝ => (κ : ℂ) ^ (e + 1) * moment 𝓕 r F i j k 2 κ) atTop
        (𝓝 (l / (e + 1 : ℕ))) ∧
      Tendsto (fun κ : ℝ => (κ : ℂ) ^ e * moment 𝓕 r F i j k 1 κ) atTop
        (𝓝 (l / (e + 1 : ℕ) / e)) := by
  have h1 := tendsto_of_deriv e.succ_pos (fun κ _ => hasDerivAt_moment_succ hr hF i j k 1 κ)
    (tendsto_moment_succ hr hF i j k 1) h
  exact ⟨h1, tendsto_of_deriv he (fun κ _ => hasDerivAt_moment_succ hr hF i j k 0 κ)
    (tendsto_moment_succ hr hF i j k 0) h1⟩

end Integrable

/-- The part of the source that comes from the nucleus at the origin. -/
def poleSource (𝓕 : Frame) (u : R3 → ℂ) (y : R3) : ℂ := 𝓕.ξ y * (‖y‖⁻¹ ^ 3 : ℝ) * u y

lemma moment_poleSource (i j k q : ℕ) :
    moment 𝓕 r (poleSource 𝓕 u) i j k (q + 3) = moment 𝓕 r u (i + 1) j k q := by
  funext κ
  rw [moment, moment]
  congr 1
  funext y
  rcases eq_or_ne ‖y‖ 0 with h | h
  · simp [momentKernel, h]
  · have h1 : ‖y‖ ^ (q + 3) * ‖y‖⁻¹ * cutoff r (‖y‖ ^ 2) * ‖y‖⁻¹ ^ 3 =
        ‖y‖ ^ q * ‖y‖⁻¹ * cutoff r (‖y‖ ^ 2) := by field_simp; ring
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) h1
    simp only [momentKernel, poleSource, Frame.mono, pow_succ (𝓕.ξ y) i]
    rw [← h1]
    push_cast
    ring

lemma integrableOn_poleSource (hu : ∃ C, ∀ y, ‖y‖ ≤ r → ‖u y‖ ≤ C) (hum : Measurable u) :
    IntegrableOn (poleSource 𝓕 u) (Metric.closedBall 0 r) volume := by
  obtain ⟨C, hC⟩ := hu
  have hS := (Metric.isClosed_closedBall (x := (0 : R3)) (ε := r)).measurableSet
  set S := Metric.closedBall (0 : R3) r
  have hξ : Measurable 𝓕.ξ := by unfold Frame.ξ linearForm; fun_prop
  have h0 : ∀ (f : R3 → ℂ) y, r < ‖y‖ → S.indicator f y = 0 := fun f y hy =>
    indicator_of_notMem (by simpa [S] using hy) f
  have h1 : MemLp (S.indicator fun y => 𝓕.ξ y * (‖y‖⁻¹ ^ 2 : ℝ)) 2 volume := by
    refine memLp_of_le_inv (C := 1) (Measurable.aestronglyMeasurable (Measurable.indicator
      (by fun_prop) hS)) (ae_of_all _ fun y => (norm_indicator_le_norm_self _ _).trans ?_) (h0 _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ‖y‖ * ‖y‖⁻¹ ^ 2 := by gcongr; exact 𝓕.norm_ξ_le y
      _ = 1 * ‖y‖⁻¹ := by
        rcases eq_or_ne ‖y‖ 0 with h | h
        · simp [h]
        · field_simp
  have h2 : MemLp (S.indicator fun y => (‖y‖⁻¹ : ℝ) * u y) 2 volume := by
    refine memLp_of_le_inv (C := |C|) (Measurable.aestronglyMeasurable (Measurable.indicator
      (by fun_prop) hS)) (ae_of_all _ fun y => ?_) (h0 _)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_comm]
      gcongr
      exact (hC y (by simpa [S] using hy)).trans (le_abs_self C)
    · rw [indicator_of_notMem hy, norm_zero]
      positivity
  refine (integrable_indicator_iff hS).1 ((h1.integrable_mul h2).congr (ae_of_all _ fun y => ?_))
  by_cases hy : y ∈ S
  · simp only [Pi.mul_apply, indicator_of_mem hy, poleSource]
    push_cast; ring
  · simp [indicator_of_notMem hy]

namespace IsLevelZero

variable (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N) (h : IsLevelZero mol 𝓕 r Z V N b u)
include hV hN h

omit hV hN in
lemma integrableOn_pole : IntegrableOn (poleSource 𝓕 u) (Metric.closedBall 0 r) volume :=
  integrableOn_poleSource ((isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn
    h.level.continuous.continuousOn |>.imp fun C hC y hy => hC y (by simpa using hy))
    h.level.continuous.measurable

/-- The leading coefficients of the pole. -/
theorem exists_tendsto_pole (i j k q : ℕ) : ∃ l, Tendsto (fun κ : ℝ =>
    (κ : ℂ) ^ momentExponent N i k q * moment 𝓕 r (poleSource 𝓕 u) i j k (q + 1) κ) atTop
      (𝓝 l) := by
  have h1 : ∀ q, momentExponent N i k (q + 2) = momentExponent N (i + 1) k q := fun q => by
    unfold momentExponent; ring
  have h2 := h.tendsto_leadingMoment hV hN (i + 1) j k 0
  rw [← h1, ← moment_poleSource, show momentExponent N i k (0 + 2) = momentExponent N i k 0 + 2 by
    unfold momentExponent; ring] at h2
  obtain ⟨h3, h4⟩ := tendsto_moment_one hV.pos (h.integrableOn_pole)
    (by unfold momentExponent; omega) h2
  rcases q with _ | _ | q
  · exact ⟨_, h4⟩
  · refine ⟨_, h3.congr fun κ => ?_⟩
    rw [show momentExponent N i k (0 + 1) = momentExponent N i k 0 + 1 by
      unfold momentExponent; ring]
  · refine ⟨_, (h.tendsto_leadingMoment hV hN (i + 1) j k q).congr fun κ => ?_⟩
    rw [← h1, ← moment_poleSource]

/-- The next coefficient of the pole vanishes for the monomials `ξ^m` and `ξ^m t`. -/
theorem tendsto_pole_zero (m : ℕ) {k : ℕ} (hk : k < 2) (hkN : k < N k) : Tendsto (fun κ : ℝ =>
    (κ : ℂ) ^ (momentExponent N m k 0 + 1) * moment 𝓕 r (poleSource 𝓕 u) m 0 k 1 κ) atTop
      (𝓝 0) := by
  have h2 := h.tendsto_next_zero hV hN (m + 1) hk hkN
  rw [← moment_poleSource, show momentExponent N (m + 1) k 0 + 1 = momentExponent N m k 0 + 1 + 2 by
    unfold momentExponent; ring] at h2
  simpa using (tendsto_moment_one hV.pos (h.integrableOn_pole) (Nat.succ_pos _) h2).2

/-- The equation for the moments of the derivative `D`. -/
theorem tendsto_nullDerivative_one (hξ : MemLp (fun y => 𝓕.ξ y * u y) 2 volume)
    (hD : MemLp D 2 volume)
    (h2 : SolvesNear Z V r (fun y => 𝓕.ξ y * u y) fun y => b * (𝓕.ξ y * u y) + (-1) * D y)
    (i j k : ℕ) : Tendsto (fun κ : ℝ =>
      (κ : ℂ) ^ (momentExponent N i k 0 + 1) * moment 𝓕 r D i j k 1 κ) atTop
        (𝓝 (leadingMoment 𝓕 r N u (i + 1) j k 0 -
          2 * j * leadingMoment 𝓕 r N u i (j - 1) k 1)) := by
  set e := momentExponent N i k 0 with he
  have e1 : momentExponent N (i + 1) k 0 = e + 2 := by rw [he]; unfold momentExponent; ring
  have e2 : momentExponent N i k 1 = e + 1 := by rw [he]; unfold momentExponent; ring
  have h3 := h.tendsto_leadingMoment hV hN (i + 1) j k 0
  have h4 := (h.tendsto_leadingMoment hV hN i (j - 1) k 1).const_mul (2 * j : ℂ)
  rw [e1] at h3
  rw [e2] at h4
  have h5 := fun {w : R3 → ℂ} (hw : MemLp w 2 volume) i =>
    tendsto_pow_mul_isBigO (E := e + 1)
      (cutoffError_isBigO (𝓕 := 𝓕) hV.pos hw i j k 0 ((e + 1 : ℕ) + 1))
  have h6 := ((h3.sub h4).add (h5 hξ i)).sub (h5 h.memLp (i + 1))
  rw [add_zero, sub_zero] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  rw [moment_derivative hV h.memLp hξ hD h.solves h2 i j k 0 hκ]
  push_cast
  ring

/-- The derivative has no moments of an order below `N`. At the order `N` its homogeneous part comes
from the moments of `u` with one more factor `ξ`. -/
theorem tendsto_nullDerivative (hξ : MemLp (fun y => 𝓕.ξ y * u y) 2 volume)
    (hD : MemLp D 2 volume)
    (h2 : SolvesNear Z V r (fun y => 𝓕.ξ y * u y) fun y => b * (𝓕.ξ y * u y) + (-1) * D y)
    {i j k : ℕ} (hX : 2 * j + k ≤ N k) : Tendsto (fun κ : ℝ =>
      κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r D i j k 0 κ) atTop
        (𝓝 (if 2 * j + k = N k then
          leadingMoment 𝓕 r N u (i + 1) j k 0 / (2 * (i + j + k + 1)) else 0)) := by
  have h3 := tendsto_of_deriv (by unfold momentExponent; omega)
    (fun κ _ => hasDerivAt_moment hV.pos hD i j k 0 κ) (f := moment 𝓕 r D i j k 0) ?_
    (h.tendsto_nullDerivative_one hV hN hξ hD h2 i j k)
  · have h4 : ∀ κ : ℝ, κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r D i j k 0 κ =
        (κ : ℂ) ^ (2 * (i + j + k + 1)) * moment 𝓕 r D i j k 0 κ := fun κ => by
      rw [show 2 * ((i : ℝ) + j + k + 1) = ((2 * (i + j + k + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Complex.real_smul, Complex.ofReal_pow]
    simp only [h4]
    split_ifs with h5
    · have h6 : (j : ℂ) * leadingMoment 𝓕 r N u i (j - 1) k 1 = 0 := by
        rcases j with _ | j
        · simp
        · rw [h.leadingMoment_eq_zero hV hN (by omega), mul_zero]
      have h7 : momentExponent N i k 0 = 2 * (i + j + k + 1) := by unfold momentExponent; omega
      rw [h7, mul_assoc, h6, mul_zero, sub_zero] at h3
      push_cast at h3
      exact h3
    · exact tendsto_pow_mul_of_le (by unfold momentExponent; omega) h3
  · exact tendsto_moment hD i j k 0

end IsLevelZero

/-- The source in the equation of the derivative. -/
lemma HasNucleusExpansion.source_eq {c : ℕ → ℝ} (hE : HasNucleusExpansion mol 𝓕 r V v S w c)
    {y : R3} (hy : ‖y‖ ≤ r) : potentialSlope 𝓕 mol y * u y =
      S y * u y + (-mol.originCharge : ℂ) * poleSource 𝓕 u y := by
  rw [hE.slope y hy, poleSource]
  ring

end MolecularGround
