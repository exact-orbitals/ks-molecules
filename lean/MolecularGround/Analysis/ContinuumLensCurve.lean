module
public import MolecularGround.Analysis.ContinuumLensPrimitive
public import MolecularGround.Analysis.ContinuumSharedSlope
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLensLogPoint (θ : ℝ→ℝ) (α r : ℝ) : ℂ :=
  (Real.log r:ℂ)+((θ r-α:ℝ):ℂ)*Complex.I

def continuumLensLogTangent (θ : ℝ→ℝ) (r : ℝ) : ℂ :=
  ((r⁻¹:ℝ):ℂ)+((deriv θ r:ℝ):ℂ)*Complex.I

theorem continuumLensLogPoint_hasDerivAt (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (α r : ℝ) (hr : 0<r) :
    HasDerivAt (continuumLensLogPoint θ α) (continuumLensLogTangent θ r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').ofReal_comp
  have hθr := ((hθ.differentiable (by simp) r).hasDerivAt.sub_const α).ofReal_comp.mul_const Complex.I
  exact hlog.add hθr

theorem continuumLensLogPoint_continuousOn (θ : ℝ→ℝ) (hθ : Continuous θ) (α : ℝ) :
    ContinuousOn (continuumLensLogPoint θ α) (Ioi (0:ℝ)) := by
  intro x hx
  have h := Real.continuousAt_log (ne_of_gt hx)
  exact ((Complex.continuous_ofReal.continuousAt.comp h).add
    ((Complex.continuous_ofReal.continuousAt.comp (hθ.continuousAt.sub continuousAt_const)).mul continuousAt_const)).continuousWithinAt

theorem continuumLensLogTangent_continuousOn (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) :
    ContinuousOn (continuumLensLogTangent θ) (Ioi (0:ℝ)) := by
  intro x hx
  unfold continuumLensLogTangent
  exact ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ (ne_of_gt hx))).add
    ((Complex.continuous_ofReal.continuousAt.comp ((hθ.continuous_deriv (by simp)).continuousAt)).mul continuousAt_const)).continuousWithinAt

theorem continuumLensLogPoint_mem (θ : ℝ→ℝ) (α β a b r : ℝ) (hr : 0<r)
    (ha : a≤Real.log r) (hb : Real.log r≤b)
    (hθ : min 0 β ≤ θ r-α ∧ θ r-α ≤ max 0 β) :
    continuumLensLogPoint θ α r∈continuumLogRect a b (min 0 β) (max 0 β) := by
  exact ⟨by simpa [continuumLensLogPoint,Complex.mul_re] using ha,
    by simpa [continuumLensLogPoint,Complex.mul_re] using hb,
    by simpa [continuumLensLogPoint,Complex.mul_im] using hθ.1,
    by simpa [continuumLensLogPoint,Complex.mul_im] using hθ.2⟩

/-- All log-path integrals of a holomorphic integrand are determined by
the endpoints, with smooth angle functions and the lifted rectangle. -/
theorem continuumLensCurve_integral_eq (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (α β a b s t : ℝ) (hs : 0<s) (hst : s≤t)
    (ha : a<Real.log s) (hb : Real.log t<b)
    (hθrange₀ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₀ u-α ∧ θ₀ u-α ≤ max 0 β)
    (hθrange₁ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₁ u-α ∧ θ₁ u-α ≤ max 0 β)
    (hLeft : θ₀ s=θ₁ s) (hRight : θ₀ t=θ₁ t)
    (f : ℂ→ℂ) (hf : AnalyticOnNhd ℂ f (continuumLogRect a b (min 0 β) (max 0 β))) :
    (∫ r in s..t,f (continuumLensLogPoint θ₀ α r)*continuumLensLogTangent θ₀ r)=
    (∫ r in s..t,f (continuumLensLogPoint θ₁ α r)*continuumLensLogTangent θ₁ r) := by
  let U := continuumLogRect a b (min 0 β) (max 0 β)
  have ht : 0<t := hs.trans_le hst
  have hMem (θ : ℝ→ℝ) (hθ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ u-α ∧ θ u-α ≤ max 0 β)
      (r : ℝ) (hr : r∈uIcc s t) : continuumLensLogPoint θ α r∈U := by
    rw [uIcc_of_le hst] at hr
    have hr0 := hs.trans_le hr.1
    exact continuumLensLogPoint_mem θ α β a b r hr0 (ha.le.trans (Real.log_le_log hs hr.1))
      ((Real.log_le_log hr0 hr.2).trans hb.le) (hθ r hr).self_of_nhds
  let p := continuumLensLogPoint θ₀ α s
  have hp : p∈U := hMem θ₀ hθrange₀ s (left_mem_uIcc)
  have hEach (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
      (hθ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ u-α ∧ θ u-α ≤ max 0 β) :
      (∫ r in s..t,f (continuumLensLogPoint θ α r)*continuumLensLogTangent θ r)=
        p.wedgeIntegral (continuumLensLogPoint θ α t) f-p.wedgeIntegral (continuumLensLogPoint θ α s) f := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      have hr' : r∈Icc s t := by rwa [uIcc_of_le hst] at hr
      have hr0 : 0<r := hs.trans_le hr'.1
      have h1 : a<Real.log r := ha.trans_le (Real.log_le_log hs hr'.1)
      have h2 : Real.log r<b := (Real.log_le_log hr0 hr'.2).trans_lt hb
      apply continuumLogRect_wedge_path_deriv a b (min 0 β) (max 0 β) f hf p hp _ r _
        (continuumLensLogPoint_hasDerivAt θ hθs α r hr0) (hMem θ hθ r hr)
      have hlog := Real.continuousAt_log hr0.ne'
      filter_upwards [(lt_mem_nhds hr0),hlog.eventually (lt_mem_nhds h1),hlog.eventually (gt_mem_nhds h2),hθ r hr'] with u hu hu1 hu2 huθ
      exact continuumLensLogPoint_mem θ α β a b u hu hu1.le hu2.le huθ
    · apply ContinuousOn.intervalIntegrable
      have hsub : uIcc s t⊆Ioi (0:ℝ) := by
        rw [uIcc_of_le hst]
        exact fun r hr=>hs.trans_le hr.1
      exact (hf.continuousOn.comp ((continuumLensLogPoint_continuousOn θ hθs.continuous α).mono hsub) (hMem θ hθ)).mul
        ((continuumLensLogTangent_continuousOn θ hθs).mono hsub)
  rw [hEach θ₀ hθ₀ hθrange₀,hEach θ₁ hθ₁ hθrange₁]
  unfold continuumLensLogPoint
  rw [hLeft,hRight]

end MolecularGround
