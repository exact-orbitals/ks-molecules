module

public import MolecularGround.Analysis.ContinuumBilinearFormSymmetry

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Generic weak graph pairing used for both energies. -/
def ContinuumWeakEquation (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (A : H →L[ℂ] H) (q : R3 → ℂ) (v : H) (s : R3 → ℂ) : Prop :=
  ∀ u : H,inner ℂ u (A v)=∫ x,star (J none u x)*q x*s x

/-- Scalar bilinear integral, written separately to avoid expanding the
physical Sobolev representative in algebraic rewrites. -/
def continuumBilinearIntegral (f q g : R3 → ℂ) : ℂ := ∫ x,f x*q x*g x

theorem continuumBilinearIntegral_conjugate (f fc q g : R3 → ℂ)
    (h : fc=ᵐ[volume] fun x => star (f x)) :
    continuumBilinearIntegral (fun x => star (fc x)) q g=continuumBilinearIntegral f q g := by
  unfold continuumBilinearIntegral
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,star_star]

theorem continuumWeakEquation_pairing (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (A : H →L[ℂ] H) (q : R3 → ℂ) (v u uc : H) (s : R3 → ℂ)
    (hu : J none uc=ᵐ[volume] fun x => star (J none u x))
    (hv : ContinuumWeakEquation J A q v s) :
    inner ℂ uc (A v)=continuumBilinearIntegral (J none u) q s :=
  (hv uc).trans (continuumBilinearIntegral_conjugate (J none u) (J none uc) q s hu)

/-- Bilinear symmetry and exact energy shift give the direct threshold
pairing identity for two solutions. -/
theorem continuumThresholdEnergyAlgebra (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (AE AF : H →L[ℂ] H) (q : R3 → ℂ) (E F : ℂ) (v y vc yc : H) (s g : R3 → ℂ)
    (hvc : J none vc=ᵐ[volume] fun x => star (J none v x))
    (hyc : J none yc=ᵐ[volume] fun x => star (J none y x))
    (hSym : inner ℂ vc (AF y)=inner ℂ yc (AF v))
    (hDiff : inner ℂ yc (AF v)-inner ℂ yc (AE v)=(E-F)*continuumBilinearIntegral (J none v) q (J none y))
    (hv : ContinuumWeakEquation J AE q v s) (hy : ContinuumWeakEquation J AF q y g) :
    continuumBilinearIntegral (J none v) q g=continuumBilinearIntegral (J none y) q s+(E-F)*continuumBilinearIntegral (J none v) q (J none y) := by
  have he := continuumWeakEquation_pairing J AF q y v vc g hvc hy
  have hf := continuumWeakEquation_pairing J AE q v y yc s hyc hv
  calc
    _ = inner ℂ vc (AF y) := he.symm
    _ = inner ℂ yc (AF v) := hSym
    _ = inner ℂ yc (AE v)+(E-F)*continuumBilinearIntegral (J none v) q (J none y) := by
      rw [←hDiff]
      abel
    _ = _ := congrArg (fun x => x+(E-F)*continuumBilinearIntegral (J none v) q (J none y)) hf

/-- The difference of the forms at two energies, as an integral of densities. -/
theorem continuumThresholdEnergyDensity_shift (mol : Molecule) (R : ℝ) (θ τ : ℝ → ℝ)
    (hReal : ∀ r<R,θ r=0 ∧ τ r=0) (E F : ℂ)
    (u v : R3 → ContinuumJetIndex → ℂ)
    (hE : Integrable (fun x => mol.continuumReducedPhysicalDensity R θ τ E x (u x) (v x)))
    (hF : Integrable (fun x => mol.continuumReducedPhysicalDensity R θ τ F x (u x) (v x))) :
    (∫ x,mol.continuumReducedPhysicalDensity R θ τ F x (u x) (v x))-
      (∫ x,mol.continuumReducedPhysicalDensity R θ τ E x (u x) (v x))=
      (E-F)*(∫ x,u x none*continuumContourQP (θ ‖x‖) (τ ‖x‖)*v x none) := by
  rw [←integral_sub hF hE,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mol.continuumReducedPhysicalDensity_energy_diff R θ τ hReal F E x]
  ring

end MolecularGround
