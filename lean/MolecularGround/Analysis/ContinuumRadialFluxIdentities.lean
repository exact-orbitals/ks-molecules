module

public import MolecularGround.Analysis.ContinuumRadialFluxContradiction

open Set
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Scalar data for the exact angular-integrated reduced radial equation:
A=mass, B=radial kinetic, C=angular kinetic, D=radial overlap,
P=potential expectation and Q=radial potential derivative expectation. -/
structure ContinuumRadialFluxData where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  D : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ

def ContinuumRadialFluxData.F (w : ContinuumRadialFluxData) (s r : ℝ) : ℝ :=
  w.B r-w.C r/r^2-w.P r-s*w.D r/r

def ContinuumRadialFluxData.H (w : ContinuumRadialFluxData) (g : ℝ → ℝ) (m r : ℝ) : ℝ :=
  w.B r+2*m*w.D r/r+m*(2*m+1)*w.A r/r^2-w.C r/r^2-w.P r-g r*w.A r

def ContinuumRadialFluxData.Bm (w : ContinuumRadialFluxData) (m r : ℝ) : ℝ :=
  w.B r+2*m*w.D r/r+m^2*w.A r/r^2

/-- The derivative of the first radial flux, from the radial equation and Green's formula on the
sphere. -/
theorem ContinuumRadialFluxData.firstFlux_deriv (w : ContinuumRadialFluxData) (s r : ℝ) (hr : 0<r)
    (hA : HasDerivAt w.A (2*w.D r) r)
    (hB : HasDerivAt w.B (deriv w.C r/r^2+deriv w.P r-w.Q r) r)
    (hC : DifferentiableAt ℝ w.C r) (hP : DifferentiableAt ℝ w.P r)
    (hD : HasDerivAt w.D (w.B r+w.C r/r^2+w.P r) r) :
    HasDerivAt (fun t => t*w.F s t)
      ((1-s)*w.B r+(1-s)*w.C r/r^2-(1+s)*w.P r-r*w.Q r) r := by
  have hr0 := hr.ne'
  have hId := hasDerivAt_id r
  have hrSq := hId.pow 2
  unfold ContinuumRadialFluxData.F
  have h := hId.mul (((hB.sub (hC.hasDerivAt.div hrSq (pow_ne_zero _ hr0))).sub hP.hasDerivAt).sub
    ((hD.const_mul s).div hId hr0))
  convert h using 1
  · congr 1
  · simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, id_eq]
    norm_num
    field_simp
    ring

/-- Derivative of r²G_m for G_m=r^{2m}H_m, retaining the exact signed
potential and g terms (specialized d=3 and V2=0 in Fournais–Skibsted). -/
theorem ContinuumRadialFluxData.powerFlux_deriv (w : ContinuumRadialFluxData) (g : ℝ → ℝ)
    (m : ℕ) (r : ℝ) (hr : 0<r)
    (hA : HasDerivAt w.A (2*w.D r) r)
    (hB : HasDerivAt w.B (deriv w.C r/r^2+deriv w.P r-w.Q r) r)
    (hC : DifferentiableAt ℝ w.C r) (hP : DifferentiableAt ℝ w.P r)
    (hD : HasDerivAt w.D (w.B r+w.C r/r^2+w.P r) r)
    (hg : DifferentiableAt ℝ g r) :
    HasDerivAt (fun t => t^(2*m+2)*w.H g m t)
      (2*r^(2*m+1)*((2*(m:ℝ)+1)*w.Bm m r-r*g r*(w.D r+m*w.A r/r)-
        w.P r-r*w.Q r/2-(g r+r*deriv g r/2)*w.A r)) r := by
  have hr0 := hr.ne'
  have hId := hasDerivAt_id r
  have hrSq := hId.pow 2
  unfold ContinuumRadialFluxData.H ContinuumRadialFluxData.Bm
  have h := (hId.pow (2*m+2)).mul (((((hB.add ((hD.const_mul (2*(m:ℝ))).div hId hr0)).add
    ((hA.const_mul ((m:ℝ)*(2*(m:ℝ)+1))).div hrSq (pow_ne_zero _ hr0))).sub
    (hC.hasDerivAt.div hrSq (pow_ne_zero _ hr0))).sub hP.hasDerivAt).sub (hg.hasDerivAt.mul hA))
  convert h using 1
  · congr 1
  · simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply, id_eq]
    push_cast
    rw [pow_succ r (2*m+1)]
    field_simp
    ring

/-- Exact relation permitting comparison of the two fluxes at a point
where the inverse-radius mass derivative is nonpositive. -/
theorem ContinuumRadialFluxData.H_le_F (w : ContinuumRadialFluxData) (g : ℝ → ℝ)
    (s m r : ℝ) (hs : 0≤s) (hm : 0≤m) (hr : 0<r) (hA : 0≤w.A r)
    (hD : 2*r*w.D r≤w.A r)
    (hg : (m*(2*m+1)+(2*m+s)/2)/r^2≤g r) :
    w.H g m r≤w.F s r := by
  unfold ContinuumRadialFluxData.H ContinuumRadialFluxData.F
  have h1 := mul_le_mul_of_nonneg_left hD (show 0≤(2*m+s)/(2*r^2) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hg hA
  field_simp at h1 h2 ⊢
  nlinarith only [h1,h2]

end MolecularGround
