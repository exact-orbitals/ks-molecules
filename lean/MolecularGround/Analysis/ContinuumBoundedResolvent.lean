module

public import MolecularGround.Analysis.ContinuumThreshold

/-! # Bounded construction of the nonreal physical resolvent

Given a bounded self-adjoint inverse (B=(h+c)^{-1}), put (S_w=1-wB).
For nonreal (w), testing (S_w u) against (Bu) controls (|Bu|), then
(|u|). The same estimate for (S_{\bar w}) gives dense range of (S_w),
which is already closed. Thus (B S_w^{-1}) is the nonreal resolvent.
This does not assume the unbounded spectral theorem, positivity of the resolvent,
or a spectral gap at the real threshold.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded operator whose inverse produces the physical nonreal resolvent. -/
def continuumDenominator (B : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - w • B

theorem continuumDenominator_apply (B : H →L[ℂ] H) (w : ℂ) (x : H) :
    continuumDenominator B w x = x - w • B x := rfl

private theorem continuumDenominator_inner (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (x y : H) :
    inner ℂ (continuumDenominator B w x) y =
      inner ℂ x (continuumDenominator B (star w) y) := by
  have h := B.adjoint_inner_right x y
  rw [hB.adjoint_eq] at h
  simp [continuumDenominator_apply, h, mul_comm]

/-- Key imaginary-part estimate, using only bounded self-adjointness. -/
theorem continuumDenominator_B_bound (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (x : H) :
    |w.im| * ‖B x‖ ≤ ‖continuumDenominator B w x‖ := by
  have hh := B.adjoint_inner_right x x
  rw [hB.adjoint_eq] at hh
  have hc := inner_conj_symm (𝕜 := ℂ) (B x) x
  rw [hh] at hc
  have hreal := congrArg Complex.im hc
  rw [Complex.conj_im] at hreal
  have hzero : (inner ℂ (B x) x).im = 0 := by linarith
  have him : (inner ℂ (B x) (continuumDenominator B w x)).im = -w.im * ‖B x‖^2 := by
    rw [continuumDenominator_apply, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change (inner ℂ (B x) x - w * (↑‖B x‖ : ℂ)^2).im = _
    rw [Complex.sub_im, hzero, ← Complex.ofReal_pow, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub, neg_mul]
  have h := (Complex.abs_im_le_norm (inner ℂ (B x) (continuumDenominator B w x))).trans
    (norm_inner_le_norm _ _)
  rw [him, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖B x‖)] at h
  by_cases hx : ‖B x‖ = 0
  · simp [hx]
  · have hx' : 0 < ‖B x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right hn hx'
    have h' : (|w.im| * ‖B x‖) * ‖B x‖ ≤ ‖continuumDenominator B w x‖ * ‖B x‖ := by
      convert h using 1 <;> ring
    linarith

/-- The whole denominator is bounded below at each nonreal energy. -/
theorem continuumDenominator_bound (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) (x : H) :
    ‖x‖ ≤ (1 + ‖w‖ / |w.im|) * ‖continuumDenominator B w x‖ := by
  have hw' : 0 < |w.im| := abs_pos.2 hw
  have h := continuumDenominator_B_bound B hB w x
  have h' : ‖B x‖ ≤ ‖continuumDenominator B w x‖ / |w.im| :=
    (le_div_iff₀ hw').2 (by simpa [mul_comm] using h)
  calc
    _ = ‖continuumDenominator B w x + w • B x‖ := by
      rw [continuumDenominator_apply, sub_add_cancel]
    _ ≤ ‖continuumDenominator B w x‖ + ‖w • B x‖ := norm_add_le _ _
    _ ≤ ‖continuumDenominator B w x‖ + ‖w‖ * (‖continuumDenominator B w x‖ / |w.im|) := by
      rw [norm_smul]
      gcongr
    _ = _ := by ring

/-- Nonreal denominators have a bounded inverse, without invoking a spectral measure. -/
theorem continuumDenominator_bijective (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) : Function.Bijective (continuumDenominator B w) := by
  let S := continuumDenominator B w
  let K := S.toLinearMap.range
  have hbar : (star w).im ≠ 0 := by rw [Complex.star_def, Complex.conj_im]; exact neg_ne_zero.2 hw
  have hK : Kᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have hh := (Submodule.mem_orthogonal K y).1 hy
      (S (continuumDenominator B (star w) y)) ⟨continuumDenominator B (star w) y, rfl⟩
    change inner ℂ (continuumDenominator B w (continuumDenominator B (star w) y)) y = 0 at hh
    rw [continuumDenominator_inner B hB, inner_self_eq_zero] at hh
    have hn := continuumDenominator_bound B hB (star w) hbar y
    rw [hh, norm_zero, mul_zero] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hK]
    simp
  refine (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz S).2 ⟨htop, ?_⟩
  let L : NNReal := ⟨1 + ‖w‖ / |w.im|, by positivity⟩
  exact ⟨L, S.antilipschitz_of_bound (continuumDenominator_bound B hB w hw)⟩

/-- The bounded denominator as a continuous linear equivalence. -/
def continuumDenominatorEquiv (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective (continuumDenominator B w)
    (LinearMap.ker_eq_bot.2 (continuumDenominator_bijective B hB w hw).1)
    (LinearMap.range_eq_top.2 (continuumDenominator_bijective B hB w hw).2)

/-- Nonreal resolvent built from a single bounded self-adjoint inverse. -/
def continuumBoundedResolvent (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) : H →L[ℂ] H :=
  B.comp (continuumDenominatorEquiv B hB w hw).symm.toContinuousLinearMap

theorem continuumBoundedResolvent_on_denominator (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) (x : H) :
    continuumBoundedResolvent B hB w hw (continuumDenominator B w x) = B x := by
  unfold continuumBoundedResolvent continuumDenominatorEquiv
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.ofBijective_symm_apply_apply]

/-- Sharp nonreal resolvent norm estimate. -/
theorem continuumBoundedResolvent_norm_le (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) :
    ‖continuumBoundedResolvent B hB w hw‖ ≤ |w.im|⁻¹ := by
  have hp := abs_pos.2 hw
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let u := (continuumDenominatorEquiv B hB w hw).symm x
  have hu : continuumDenominator B w u = x := by
    unfold u continuumDenominatorEquiv
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ _
  rw [← hu, continuumBoundedResolvent_on_denominator, hu]
  have h := continuumDenominator_B_bound B hB w u
  rw [hu] at h
  calc
    _ ≤ ‖x‖ / |w.im| := (le_div_iff₀ hp).2 (by simpa [mul_comm] using h)
    _ = _ := by ring

/-- Resolvent identity on the range of any other real or complex denominator.
For (B=(h+c)^{-1}), taking (c) real gives exactly the identity used in the
bounded proof of the threshold strong limit. -/
theorem continuumBoundedResolvent_on_other (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) (v : ℂ) (x : H) :
    continuumBoundedResolvent B hB w hw (continuumDenominator B v x) =
      B x + (w - v) • continuumBoundedResolvent B hB w hw (B x) := by
  have h : continuumDenominator B v x =
      continuumDenominator B w x + (w - v) • B x := by
    simp only [continuumDenominator_apply, sub_smul]
    abel
  rw [h, map_add, map_smul, continuumBoundedResolvent_on_denominator]

/-- For a real spectral parameter, the bounded denominator is symmetric and an
injective one has dense range. The injectivity must come from the physical absence of
a zero eigenvector, not from a presumed spectral gap. -/
theorem continuumDenominator_real_denseRange (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) (hinj : Function.Injective (continuumDenominator B (c : ℂ))) :
    DenseRange (continuumDenominator B (c : ℂ)) := by
  let S := continuumDenominator B (c : ℂ)
  let K := S.toLinearMap.range
  have hK : Kᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have hh := (Submodule.mem_orthogonal K y).1 hy (S (S y)) ⟨S y, rfl⟩
    change inner ℂ (continuumDenominator B (c : ℂ) (S y)) y = 0 at hh
    rw [continuumDenominator_inner B hB] at hh
    have hzero : inner ℂ (S y) (S y) = 0 := by simpa [S] using hh
    have hzy := inner_self_eq_zero.mp hzero
    exact hinj (by simpa [S] using hzy)
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hK]
    simp
  intro y
  have hy : y ∈ K.topologicalClosure := by rw [htop]; simp
  exact (show y ∈ closure (K : Set H) by
    rwa [← Submodule.topologicalClosure_coe])

theorem continuum_nonreal (c t : ℝ) (ht : 0 < t) :
    ((c : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by
  simpa using ht.ne'

/-- The scaled nonreal resolvent, extended by zero on the irrelevant nonpositive
filter parameters. -/
def continuumScaledResolvent (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (c : ℝ) (t : ℝ) :
    H →L[ℂ] H :=
  if ht : 0 < t then (t : ℂ) • continuumBoundedResolvent B hB
    ((c : ℂ) + (t : ℂ) * Complex.I) (continuum_nonreal c t ht)
  else 0

/-- The threshold estimate follows from the bounded resolvent if zero has no eigenvector, that is,
if `S_c` is injective. -/
theorem continuumBoundedResolvent_threshold (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) (hinj : Function.Injective (continuumDenominator B (c : ℂ))) (x : H) :
    Tendsto (fun t => continuumScaledResolvent B hB c t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine continuum_threshold_limit B (continuumDenominator B (c : ℂ))
    (continuumDenominator_real_denseRange B hB c hinj)
    (continuumScaledResolvent B hB c) ?_ ?_ x
  · intro t ht
    rw [continuumScaledResolvent, dite_eq_left ht, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    have hb := continuumBoundedResolvent_norm_le B hB
      ((c : ℂ) + (t : ℂ) * Complex.I) (continuum_nonreal c t ht)
    have hh : |((c : ℂ) + (t : ℂ) * Complex.I).im| = t := by simp [abs_of_pos ht]
    rw [hh] at hb
    calc
      _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left hb ht.le
      _ = 1 := mul_inv_cancel₀ ht.ne'
  · intro t ht y
    rw [continuumScaledResolvent, dite_eq_left ht]
    simp only [smul_apply]
    rw [continuumBoundedResolvent_on_other, smul_add, add_sub_cancel_left]
    simp only [smul_smul]
    congr 1
    congr 1
    ring

end MolecularGround
