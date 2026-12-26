module

public import MolecularGround.Analysis.ContinuumWeightedPrincipalIdentity

@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumExteriorDensity_coercive (mol : Molecule)
    {δ η θ τ energyArg r Eabs C μp θp ε σ m : ℝ} (dir : R3) (v : Option (Fin 3)→ℂ)
    (hη : 0 < η) (hδ : 12*η < δ) (hδ' : δ < Real.pi/16)
    (hθ : 4*η ≤ θ) (hθ' : θ ≤ Real.pi/2+δ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ η)
    (hr : 0 < r) (hEabs : 0 ≤ Eabs) (hZ : 0 ≤ ∑ j, mol.charge j)
    (hdir : ∑ i : Fin 3,dir i^2=1) (hC : 0 ≤ C)
    (herr : ‖mol.continuumRadialPotential dir (continuumContourQ r θ)+
      ((∑ j, mol.charge j:ℝ):ℂ)*(continuumContourQ r θ)⁻¹‖ ≤ C/r^2)
    (hR : C/r ≤ Real.sin η*(∑ j, mol.charge j)/4)
    (hP : (4*η ≤ 2*θ+energyArg ∧ 2*θ+energyArg ≤ Real.pi-4*η) ∨
       Eabs*r ≤ Real.sin η*(∑ j, mol.charge j)/8)
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hμ : |μp| * Real.sqrt r ≤ ε) (hθp : |θp| * Real.sqrt r ≤ σ)
    (hsmallD : (2*ε+σ)/4+(ε^2+σ*ε)/2 ≤ Real.sin η/8)
    (hsmallV : (2*ε+σ)/4+(ε^2+σ*ε)/2 ≤ Real.sin η*(∑ j, mol.charge j)/4) :
    let E := (Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)
    let Z := ∑ j, mol.charge j
    let V := (m:ℂ)*v none
    let D := continuumWeightedReducedDerivative m r μp dir v
    (Real.sin η/8)*‖D‖^2 + (Real.sin η/2)*(continuumWeightedAngularSq r m dir v/(2*r^2)) +
      (Real.sin η*Z/4)*(‖V‖^2/r)+(Real.sin η/2)*(Eabs*‖V‖^2) ≤
      (mol.continuumContourDensity r θ τ dir E
        (continuumWeightedTestJet m θ (-Real.pi/2+2*η) μp θp 0 dir v) v).re := by
  intro E Z V D
  rw [mol.continuumWeightedContourDensity_exterior_identity m r θ τ η μp θp energyArg Eabs dir v hr.ne' hdir hEabs]
  exact continuumExteriorWeightedForm_coercive _ V D hη hδ hδ' hθ hθ' hτ hτ' hr hEabs hZ
    (continuumWeightedAngularSq_nonneg r m dir v hdir) hC herr hR hP hε hσ hμ hθp hsmallD hsmallV

end MolecularGround
