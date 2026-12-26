module

public import MolecularGround.Analysis.ContinuumPhysicalLocalCoefficient
public import MolecularGround.Analysis.ContinuumRealAnalyticUCP
public import MolecularGround.Analysis.OneElectronLevelsCore

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

@[expose] public noncomputable section
namespace MolecularGround

/-- A true physical Coulomb H² eigenfunction is real analytic away from
all nuclear points. This uses the local weak-input holomorphic theorem,
not an independent unique continuation axiom. -/
theorem continuumPhysicalEigen_analytic (mol : Molecule) (b : ℝ) (u : R3 → ℂ)
    (hu : Continuous u) (g : Fin 3 → R3 → ℂ)
    (hH : HasH2Laplacian u g (fun x => (-2*(mol.potential x+b)) • u x)) :
    AnalyticOnNhd ℝ u (range mol.position)ᶜ := by
  obtain ⟨c,C,hc,hc16,hC,hreg⟩ := exists_quantitative_holomorphic_solution (ι:=Fin 3)
  intro z₀ hz₀
  obtain ⟨s,hs,W,hW,hWnorm,hWeq⟩ := mol.continuumPhysicalLocalCoefficient b z₀ hz₀
  let l : R3 → ℂ := fun x => (-2*(mol.potential x+b)) • u x
  have hlEq : EqOn l (fun x => W (realEmbed x)*u x) (ball z₀ s) := by
    intro x hx
    change (-2*(mol.potential x+b)) • u x=W (continuumRealEmbed x)*u x
    rw [hWeq x hx]
    exact Complex.real_smul
  have hWeak : HasWeakLaplacianIn (ball z₀ s) u l := fun η hη _ => hH.weak η hη
  obtain ⟨F,hF,hFae,_⟩ := hreg z₀ s hs u l W (hH.hasH1Gradient.memLp.restrict _) (hH.memLp_laplacian.restrict _) hW hWnorm hlEq hWeak
  let V := ball z₀ (c*s)
  have hV : IsOpen V := isOpen_ball
  have hFC : ContinuousOn (fun x : R3 => F (realEmbed x)) V := hF.continuousOn.comp realEmbed.continuous.continuousOn
    (fun x hx => realEmbed_ball hx)
  have hEq : EqOn u (fun x => F (realEmbed x)) V := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=V) _ hV hu.continuousOn hFC
    exact (ae_restrict_iff' hV.measurableSet).2 hFae
  have hz : z₀∈V := mem_ball_self (mul_pos hc hs)
  have hFR : AnalyticAt ℝ F (realEmbed z₀) := (hF _ (realEmbed_ball hz)).restrictScalars
  have hA : AnalyticAt ℝ (fun x : R3 => F (realEmbed x)) z₀ :=
    AnalyticAt.compContinuousLinearMap (u:=realEmbed.toContinuousLinearMap) (f:=F) (x:=z₀) hFR
  apply hA.congr
  filter_upwards [hV.mem_nhds hz] with x hx
  exact (hEq hx).symm

/-- Physical exterior zero implies global zero. No negative energy
assumption enters the shifted inverse graph. -/
theorem IsBoundState.not_exterior_zero_of_inverse {mol : Molecule} {b c : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)} (hB : IsShiftedInverse mol c B)
    {u : R3 → ℂ} (hu : IsBoundState mol b u)
    (z : R3) (hz : z∉range mol.position) : ¬ (u=ᶠ[𝓝 z] fun _ => 0) := by
  intro hzero
  obtain ⟨g,hG⟩ := hu.hasH2_of_inverse hB
  exact hu.ne_zero (continuumRealAnalyticUCP mol u hu.continuous (continuumPhysicalEigen_analytic mol b u hu.continuous g hG) z hz hzero)

end MolecularGround
