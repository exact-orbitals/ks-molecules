module
public import MolecularGround.Analysis.ContinuumComplexPDE
public import MolecularGround.Analysis.ContinuumPlateauRayBranch
public import MolecularGround.Analysis.ContinuumPlateauWeakEquation
open Set Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-- Restrict a joint holomorphic plateau solution to a nearby turned real
slice; the differential equation has exactly the new molecular phase. -/
theorem Molecule.continuumPlateau_rotated_pde (mol : Molecule) (F : ContinuumComplexR3→ℂ)
    (y x : R3) (r α δ ε : ℝ) (E : ℂ)
    (hy : 0<‖y‖) (hx : 0<‖x‖) (hε : 0<ε) (hε1 : ε≤1)
    (hN : ∀ a,4*‖mol.position a‖+1≤‖y‖)
    (hGeom : ∀ z∈ball (1:ℂ) ε,‖z • continuumRealEmbed x-continuumRealEmbed y‖≤‖y‖/16)
    (hRad : ∀ z∈ball (1:ℂ) ε,∀ a,4*‖mol.position a‖+1≤‖z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))‖)
    (hF : AnalyticOnNhd ℂ F (ball (realEmbed y) r))
    (hP : EqOn (continuumComplexLaplacian F)
      (fun z=>mol.continuumPlateauCoefficient y α E z*F z) (ball (realEmbed y) r))
    (hδ : Complex.exp ((δ:ℂ)*Complex.I) ∈ ball (1:ℂ) ε)
    (hrot : Complex.exp ((δ:ℂ)*Complex.I) • realEmbed x ∈ ball (realEmbed y) r) :
    Δ (fun w : R3=>F (Complex.exp ((δ:ℂ)*Complex.I) • realEmbed w)) x =
      mol.continuumPlateauRealCoefficient (α+δ) E x*
        F (Complex.exp ((δ:ℂ)*Complex.I) • realEmbed x) := by
  let a := Complex.exp ((δ:ℂ)*Complex.I)
  have h := continuumComplexLaplacian_scaled_real F _ isOpen_ball hF a x hrot
  rw [h,hP hrot]
  have hBranch := mol.continuumCartesianPotential_ray y x α ε hy hx hε hε1 hN hGeom hRad a hδ
  change mol.continuumCartesianPotential y α (a • realEmbed x)=_ at hBranch
  have hq : a*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))=
      (‖x‖:ℂ)*Complex.exp (((α+δ:ℝ):ℂ)*Complex.I) := by
    push_cast
    rw [add_mul,Complex.exp_add]
    unfold a
    ring
  rw [hq] at hBranch
  unfold Molecule.continuumPlateauCoefficient Molecule.continuumPlateauRealCoefficient
  dsimp only
  change a^2*(2*Complex.exp ((2*α:ℂ)*Complex.I)*
    (mol.continuumCartesianPotential y α (a • realEmbed x)-E)*F (a • realEmbed x)) = _
  rw [hBranch]
  unfold continuumDirection
  have ha : a^2*Complex.exp ((2*α:ℂ)*Complex.I)=Complex.exp (((2*(α+δ):ℝ):ℂ)*Complex.I) := by
    unfold a
    push_cast
    rw [pow_two,←Complex.exp_add,←Complex.exp_add]
    congr 1
    ring
  have hA : a^2*Complex.exp ((2*α:ℂ)*Complex.I)=Complex.exp ((2*((α+δ:ℝ):ℂ))*Complex.I) := by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using ha
  rw [←hA]
  ring

end MolecularGround
