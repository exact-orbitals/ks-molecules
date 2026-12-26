module
public import MolecularGround.Analysis.ContinuumRadialFluxKineticBounds
open Set Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSpherePoint_norm (r : ℝ) (hr : 0≤r) (x : R3) (hx : x≠0) :
    ‖scalarSpherePoint r x‖=r := by
  unfold scalarSpherePoint
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg hr,abs_of_nonneg (norm_nonneg x)]
  field_simp [norm_ne_zero_iff.2 hx]

theorem continuumSphereRay_norm (r : ℝ) (hr : 0≤r) (dir : ContinuumSphere) : ‖r • (dir:R3)‖=r := by
  have hdir : ‖(dir:R3)‖=1 := by simp [mem_sphere,dist_zero_right] at dir ⊢
  rw [norm_smul,Real.norm_of_nonneg hr,hdir,mul_one]

theorem continuumRadialExteriorIdentities (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3)
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ x∈U,Δ u x=V x • u x)
    (R : ℝ) (hR : 0≤R) (hExt : ∀ x:R3,R≤‖x‖ → x∈U) (r : ℝ) (hr : R<r) :
    let w := continuumPhysicalRadialFluxData u V
    HasDerivAt w.A (2*w.D r) r ∧
    HasDerivAt w.B (deriv w.C r/r^2+deriv w.P r-w.Q r) r ∧
    DifferentiableAt ℝ w.C r ∧ DifferentiableAt ℝ w.P r ∧
    HasDerivAt w.D (w.B r+w.C r/r^2+w.P r) r := by
  let d := (r-R)/2
  have hd : 0<d := by unfold d;linarith
  have hrd : 0<r-d := by unfold d;linarith
  have hShell (t : ℝ) (ht : t∈Icc (r-d) (r+d)) (dir : ContinuumSphere) : t • (dir:R3)∈U := by
    have htR : R≤t := by unfold d at ht;linarith [ht.1]
    apply hExt
    rwa [continuumSphereRay_norm t (hR.trans htR)]
  have hSphere (x : R3) (hx : x≠0) : scalarSpherePoint r x ∈ U := by
    apply hExt
    rw [continuumSpherePoint_norm r (hR.trans hr.le) x hx]
    exact hr.le
  exact continuumRadialFluxIdentities u V U hU hu hV hEq r d hd hrd hShell hSphere

end MolecularGround
