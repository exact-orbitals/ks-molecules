module
public import MolecularGround.Analysis.ContinuumRadialFluxAngular
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialFlux_ABD_deriv (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (hV : ContinuousOn V U)
    (hEq : ∀ x∈U,Δ u x=V x • u x)
    (r d : ℝ) (hd : 0<d) (hR : 0<r-d)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U)
    (hSphere : ∀ x:R3,x≠0 → scalarSpherePoint r x∈U) :
    let w := continuumPhysicalRadialFluxData u V
    HasDerivAt w.A (2*w.D r) r ∧
    HasDerivAt w.B (deriv w.C r/r^2+2*continuumSpherePair (continuumEigenRadialFirst u r)
      (fun dir=>V (r • (dir:R3)) • continuumEigenRadialValue u r dir)) r ∧
    HasDerivAt w.D (w.B r+w.C r/r^2+w.P r) r := by
  intro w
  let W := continuumEigenRadialValue u
  let Y := continuumEigenRadialFirst u
  let Z := continuumEigenRadialSecond u V
  let L := continuumEigenRadialValue (angularLaplacian u)
  let P := fun dir : ContinuumSphere=>V (r • (dir:R3)) • W r dir
  have hr : 0<r := by linarith
  have hri : r∈Icc (r-d) (r+d) := by constructor <;> linarith
  have hW := continuumRadialValue_continuousOn u U hu.continuousOn r d hShell
  have hY := continuumRadialFirst_continuousOn u U hU hu r d hShell
  have hZ := continuumRadialSecond_continuousOn u V U hU hu hV r d hR hShell
  have hL := continuumRadialValue_continuousOn _ U (continuumLaplacian_smooth_local hU hu).continuousOn r d hShell
  have hP := (continuumSphereField_continuousOn V U hV r d hShell).smul hW
  have hWD : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>W s dir) (Y t dir) t :=
    fun t ht dir=>continuumEigenRadial_hasDerivAt u U hU hu t dir (hShell t ht dir)
  have hYD : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>Y s dir) (Z t dir) t :=
    fun t ht dir=>continuumEigenRadialFirst_hasDerivAt u V U hU hu hEq t (hR.trans_le ht.1) dir (hShell t ht dir)
  have hslice (K : ℝ → ContinuumSphere → ℂ)
      (hK : ContinuousOn (fun p : ℝ × ContinuumSphere=>K p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ)) : Continuous (K r) := by
    rw [←continuousOn_univ]
    exact hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun dir _=>⟨hri,mem_univ _⟩)
  have hWc : Continuous (W r) := hslice W hW
  have hYc : Continuous (Y r) := hslice Y hY
  have hLc : Continuous (L r) := hslice L hL
  have hPc : Continuous P := hslice (fun t dir=>V (t • (dir:R3)) • W t dir) hP
  have hSL : Continuous (fun dir : ContinuumSphere => (1/r^2:ℝ) • L r dir) := hLc.const_smul (1/r^2:ℝ)
  have hZe : Z r = fun dir=>P dir-(1/r^2:ℝ) • L r dir := by
    funext dir
    unfold Z P L continuumEigenRadialSecond continuumEigenRadialValue
    unfold W continuumEigenRadialValue
    simp only [smul_smul]
    have he : (1/r^2:ℝ)*r=r⁻¹ := by field_simp
    rw [he]
  have hWL := continuumRadialFluxGreen_self u V U hU hu r hSphere
  have hYL := continuumRadialFluxGreen_mixed u U hU hu r hSphere (hShell r hri)
  have hC := (continuumRadialFluxC_deriv u V U hU hu r d hd hShell).deriv
  have hYL' : continuumSpherePair (Y r) (L r) = -(1/2:ℝ)*deriv w.C r := by
    change deriv w.C r = _ at hC
    rw [hC]
    exact hYL
  have hWZ : continuumSpherePair (W r) (Z r)=w.P r+w.C r/r^2 := by
    rw [hZe,continuumSpherePair_sub_right (W r) P (fun dir=> (1/r^2:ℝ) • L r dir) hWc hPc hSL,continuumSpherePair_smul_right]
    change continuumSpherePair (W r) P - (1/r^2:ℝ)*continuumSpherePair (W r) (L r)=_
    rw [show continuumSpherePair (W r) (L r)= -w.C r from hWL]
    change w.P r - (1/r^2:ℝ)*(-w.C r)=_
    ring
  have hYZ : continuumSpherePair (Y r) (Z r)=continuumSpherePair (Y r) P+deriv w.C r/(2*r^2) := by
    rw [hZe,continuumSpherePair_sub_right (Y r) P (fun dir=> (1/r^2:ℝ) • L r dir) hYc hPc hSL,continuumSpherePair_smul_right,hYL']
    ring
  refine ⟨?_,?_,?_⟩
  · have h := continuumSpherePair_hasDerivAt W W Y Y r d hd hW hW hY hY hWD hWD
    rw [continuumSpherePair_symm (Y r) (W r),←two_mul] at h
    exact h
  · have h := continuumSpherePair_hasDerivAt Y Y Z Z r d hd hY hY hZ hZ hYD hYD
    rw [continuumSpherePair_symm (Z r) (Y r),←two_mul,hYZ] at h
    exact h.congr_deriv (by ring)
  · have h := continuumSpherePair_hasDerivAt W Y Y Z r d hd hW hY hY hZ hWD hYD
    rw [hWZ] at h
    change HasDerivAt w.D (w.B r+(w.P r+w.C r/r^2)) r at h
    exact h.congr_deriv (by ring)
end MolecularGround
