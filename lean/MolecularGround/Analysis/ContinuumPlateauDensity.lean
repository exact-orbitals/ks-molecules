module

public import MolecularGround.Analysis.ContinuumContourDensity

/-! Constant-angle plateau: both physical kinetic coefficients are
exp(-iα)/2, while the potential coefficient is exp(iα), giving exactly
the rotated Cartesian Laplacian after radial cancellation. -/

@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumContourDensity_plateau (mol : Molecule) (r α : ℝ)
    (dir : R3) (E : ℂ) (w v : Option (Fin 3)→ℂ) (hr : r≠0) :
    mol.continuumContourDensity r α 0 dir E w v =
      (Complex.exp (-(α:ℂ)*Complex.I)/2)*
        (continuumRadialJetPair r dir w v+continuumAngularJetPair dir w v)+
      Complex.exp ((α:ℂ)*Complex.I)*
        (mol.continuumRadialPotential dir ((r:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E)*w none*v none := by
  unfold Molecule.continuumContourDensity continuumContourQP continuumContourQ
  simp only [Complex.ofReal_zero,mul_zero,add_zero,mul_one]
  rw [show -(α:ℂ)*Complex.I=-((α:ℂ)*Complex.I) by ring,Complex.exp_neg]
  have h1 : (r:ℂ)≠0 := by exact_mod_cast hr
  have h2 := Complex.exp_ne_zero ((α:ℂ)*Complex.I)
  field_simp

end MolecularGround
