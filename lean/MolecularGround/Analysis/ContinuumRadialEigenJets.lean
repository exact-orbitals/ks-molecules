module

public import MolecularGround.Analysis.ScalarLocalAngular
public import MolecularGround.Analysis.ContinuumPolarDerivative

open Filter Set Metric
open scoped ContDiff Laplacian Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- The reduced physical radial field and its radial derivative. -/
def continuumEigenRadialValue (u : R3 → ℂ) (r : ℝ) (dir : ContinuumSphere) : ℂ :=
  r • u (r • (dir:R3))

def continuumEigenRadialFirst (u : R3 → ℂ) (r : ℝ) (dir : ContinuumSphere) : ℂ :=
  u (r • (dir:R3))+r • deriv (fun s : ℝ=>u (s • (dir:R3))) r

def continuumEigenRadialSecond (u : R3 → ℂ) (V : R3 → ℝ) (r : ℝ) (dir : ContinuumSphere) : ℂ :=
  V (r • (dir:R3)) • continuumEigenRadialValue u r dir - r⁻¹ • angularLaplacian u (r • (dir:R3))

theorem continuumEigenRadial_hasDerivAt (u : R3 → ℂ) (Ω : Set R3) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (r : ℝ) (dir : ContinuumSphere) (hr : r • (dir:R3)∈Ω) :
    HasDerivAt (fun t=>continuumEigenRadialValue u t dir) (continuumEigenRadialFirst u r dir) r := by
  have hline : ContDiffAt ℝ ∞ (fun t : ℝ=>u (t • (dir:R3))) r :=
    (hu.contDiffAt (hΩ.mem_nhds hr)).comp r (contDiff_id.smul contDiff_const).contDiffAt
  unfold continuumEigenRadialValue continuumEigenRadialFirst
  have h := (hasDerivAt_id r).smul (hline.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (fun t : ℝ => t • u (t • (dir:R3))) _ r at h
  simpa only [id_eq,one_smul,add_comm] using h

/-- The second reduced radial derivative is the exact angular/Coulomb
expression from the Cartesian Laplacian in dimension three. -/
theorem continuumEigenRadialFirst_hasDerivAt (u : R3 → ℂ) (V : R3 → ℝ) (Ω : Set R3) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hEq : ∀ x∈Ω,Δ u x=V x • u x)
    (r : ℝ) (hr : 0<r) (dir : ContinuumSphere) (hx : r • (dir:R3)∈Ω) :
    HasDerivAt (fun t=>continuumEigenRadialFirst u t dir) (continuumEigenRadialSecond u V r dir) r := by
  let f : ℝ → ℂ := fun t => u (t • (dir:R3))
  have hline : ContDiffAt ℝ ∞ f r := (hu.contDiffAt (hΩ.mem_nhds hx)).comp r (contDiff_id.smul contDiff_const).contDiffAt
  have hf : HasDerivAt f (deriv f r) r := (hline.differentiableAt (by simp)).hasDerivAt
  have hfD : DifferentiableAt ℝ (fderiv ℝ f) r := ((hline.fderiv_right (m:=1) (by simp)).differentiableAt (by simp))
  have hfD' := hfD.clm_apply (differentiableAt_const (c:=(1:ℝ)))
  have hdf : HasDerivAt (deriv f) (deriv (deriv f) r) r := by
    convert hfD'.hasDerivAt using 1 <;> simp [fderiv_apply_one_eq_deriv]
  have h := continuumReducedRadial_second_hasDerivAt f (deriv f) r (deriv (deriv f) r) hf hdf
  have hdir : ‖(dir:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using dir.property
  have hP := scalar_polar_laplacian_local hΩ hu (dir:R3) hdir hr hx
  rw [hEq _ hx] at hP
  have he : 2 • deriv f r+r • deriv (deriv f) r=continuumEigenRadialSecond u V r dir := by
    unfold continuumEigenRadialSecond continuumEigenRadialValue
    have hP' := congrArg (r • ·) hP
    simp only [smul_add,smul_smul] at hP'
    have he1 : r*(((Fintype.card (Fin 3):ℝ)-1)/r)=2 := by norm_num;field_simp
    have he2 : r*(1/r^2)=r⁻¹ := by field_simp
    rw [he1,he2] at hP'
    change _=_ at hP'
    calc
      _ = r • deriv (deriv f) r+(2:ℝ) • deriv f r := by rw [add_comm];norm_num
      _ = (r*V (r • (dir:R3))) • u (r • (dir:R3))-r⁻¹ • angularLaplacian u (r • (dir:R3)) := by
        rw [hP',add_sub_cancel_right]
      _ = _ := by rw [smul_smul,mul_comm r]
  exact h.congr_deriv he

end MolecularGround
