module

public import MolecularGround.Analysis.ContinuumContourScalars

/-! Exact exterior weak-form density before the integrated radial total
derivative cancellation. Both sides use physical Cartesian jet values;
the difference is precisely the real radial cancellation term. -/

@[expose] public noncomputable section
namespace MolecularGround

def continuumRadialJetPair (r : ℝ) (dir : R3) (w v : Option (Fin 3) → ℂ) : ℂ :=
  (w none/(r:ℂ)+∑ i : Fin 3,(dir i:ℂ)*w (some i))*
    (v none/(r:ℂ)+∑ i : Fin 3,(dir i:ℂ)*v (some i))

def continuumPhysicalRadialJetPair (dir : R3) (w v : Option (Fin 3) → ℂ) : ℂ :=
    (∑ i : Fin 3,(dir i:ℂ)*w (some i))*(∑ i : Fin 3,(dir i:ℂ)*v (some i))

def continuumAngularJetPair (dir : R3) (w v : Option (Fin 3) → ℂ) : ℂ :=
  (∑ i : Fin 3,w (some i)*v (some i))-continuumPhysicalRadialJetPair dir w v

def continuumRealDensity (U E : ℂ) (w v : Option (Fin 3) → ℂ) : ℂ :=
  (1/2:ℂ)*(∑ i : Fin 3,w (some i)*v (some i))+(U-E)*w none*v none

def Molecule.continuumContourDensity (mol : Molecule) (r θ τ : ℝ)
    (dir : R3) (E : ℂ) (w v : Option (Fin 3) → ℂ) : ℂ :=
  (1/(2*continuumContourQP θ τ))*continuumRadialJetPair r dir w v+
    (continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2))*continuumAngularJetPair dir w v+
    continuumContourQP θ τ*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)*w none*v none

theorem Molecule.continuumContourDensity_identity (mol : Molecule) (r θ τ : ℝ)
    (dir : R3) (E : ℂ) (w v : Option (Fin 3) → ℂ) (hr : r≠0) :
    continuumRealDensity (mol.continuumRadialPotential dir (r:ℂ)) E w v+
      (∑ i,∑ j,continuumContourDifferenceMatrix
        (continuumContourRadialDifference θ τ) (continuumContourAngularDifference r θ τ)
        (mol.continuumContourPotentialDifference dir r θ τ E) r dir i j*w i*v j) =
        mol.continuumContourDensity r θ τ dir E w v+
          (1/2:ℂ)*(continuumPhysicalRadialJetPair dir w v-continuumRadialJetPair r dir w v) := by
  rw [continuumContourDifferenceMatrix_pair _ _ _ _ _ _ _ hr]
  unfold continuumRealDensity Molecule.continuumContourDensity continuumRadialJetPair
    continuumAngularJetPair continuumPhysicalRadialJetPair continuumContourRadialDifference
    continuumContourAngularDifference Molecule.continuumContourPotentialDifference
  ring

end MolecularGround
