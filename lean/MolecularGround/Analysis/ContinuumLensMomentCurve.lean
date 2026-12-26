module
public import MolecularGround.Analysis.ContinuumLensCurve
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLensValue (θ : ℝ→ℝ) (α : ℝ) (F : ℂ→ℂ) (r : ℝ) : ℂ :=
  Complex.exp (((θ r-α:ℝ):ℂ)*Complex.I)*F (continuumLensLogPoint θ α r)

theorem continuumLensExp (θ : ℝ→ℝ) (α r : ℝ) (hr : 0<r) :
    Complex.exp (continuumLensLogPoint θ α r)=(r:ℂ)*Complex.exp (((θ r-α:ℝ):ℂ)*Complex.I) := by
  unfold continuumLensLogPoint
  rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log hr]

theorem continuumLensRay (θ : ℝ→ℝ) (α r : ℝ) (hr : 0<r) :
    continuumMomentRay θ r=Complex.exp ((α:ℂ)*Complex.I)*Complex.exp (continuumLensLogPoint θ α r) := by
  rw [continuumLensExp θ α r hr]
  unfold continuumMomentRay
  rw [show ((θ r:ℝ):ℂ)*Complex.I=(α:ℂ)*Complex.I+(((θ r-α:ℝ):ℂ)*Complex.I) by push_cast;ring,Complex.exp_add]
  ring

theorem continuumLensSlope (θ : ℝ→ℝ) (r : ℝ) (hr : 0<r) :
    continuumPhysicalSlope θ r=continuumMomentRay θ r*continuumLensLogTangent θ r := by
  unfold continuumPhysicalSlope continuumContourQP continuumMomentRay continuumLensLogTangent
  push_cast
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']

theorem continuumLensMoment_integrand (θ : ℝ→ℝ) (α r : ℝ) (hr : 0<r) (F : ℂ→ℂ) (m : ℕ) :
    continuumPhysicalSlope θ r*((r:ℂ)*continuumLensValue θ α F r)/(continuumMomentRay θ r)^m =
      (Complex.exp ((α:ℂ)*Complex.I)/(Complex.exp ((α:ℂ)*Complex.I))^m)*
        (((Complex.exp (continuumLensLogPoint θ α r))^2*F (continuumLensLogPoint θ α r) /
          (Complex.exp (continuumLensLogPoint θ α r))^m)*continuumLensLogTangent θ r) := by
  rw [continuumLensSlope θ r hr,continuumLensRay θ α r hr]
  unfold continuumLensValue
  rw [←mul_assoc (r:ℂ) _ _,←continuumLensExp θ α r hr,mul_pow]
  field_simp [Complex.exp_ne_zero]

theorem continuumLensMoment_curve_eq (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (α β a b s t : ℝ) (hs : 0<s) (hst : s≤t) (ha : a<Real.log s) (hb : Real.log t<b)
    (hθrange₀ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₀ u-α ∧ θ₀ u-α ≤ max 0 β)
    (hθrange₁ : ∀ r∈Icc s t, ∀ᶠ u in 𝓝 r, min 0 β ≤ θ₁ u-α ∧ θ₁ u-α ≤ max 0 β)
    (hLeft : θ₀ s=θ₁ s) (hRight : θ₀ t=θ₁ t)
    (F : ℂ→ℂ) (hF : AnalyticOnNhd ℂ F (continuumLogRect a b (min 0 β) (max 0 β))) (m : ℕ) :
    (∫ r in s..t,continuumPhysicalSlope θ₀ r*((r:ℂ)*continuumLensValue θ₀ α F r)/(continuumMomentRay θ₀ r)^m)=
    (∫ r in s..t,continuumPhysicalSlope θ₁ r*((r:ℂ)*continuumLensValue θ₁ α F r)/(continuumMomentRay θ₁ r)^m) := by
  let f := fun z : ℂ=>(Complex.exp z)^2*F z/(Complex.exp z)^m
  have hf : AnalyticOnNhd ℂ f (continuumLogRect a b (min 0 β) (max 0 β)) := by
    intro z hz
    unfold f
    exact ((analyticAt_cexp.pow 2).mul (hF z hz)).div (analyticAt_cexp.pow m) (pow_ne_zero _ (Complex.exp_ne_zero _))
  let k := Complex.exp ((α:ℂ)*Complex.I)/(Complex.exp ((α:ℂ)*Complex.I))^m
  have hEq (θ : ℝ→ℝ) :
      (∫ r in s..t,continuumPhysicalSlope θ r*((r:ℂ)*continuumLensValue θ α F r)/(continuumMomentRay θ r)^m)=
        k*(∫ r in s..t,f (continuumLensLogPoint θ α r)*continuumLensLogTangent θ r) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r∈Icc s t := by rwa [uIcc_of_le hst] at hr
    exact continuumLensMoment_integrand θ α r (hs.trans_le hr'.1) F m
  rw [hEq θ₀,hEq θ₁,continuumLensCurve_integral_eq θ₀ θ₁ hθ₀ hθ₁ α β a b s t hs hst ha hb hθrange₀ hθrange₁ hLeft hRight f hf]

end MolecularGround
