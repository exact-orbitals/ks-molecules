module
public import MolecularGround.Analysis.ContinuumPlateauDensity
open scoped BigOperators
@[expose] public noncomputable section
namespace MolecularGround

def continuumCutoffJet (a b : ℂ) (dir : R3) (v : Option (Fin 3) → ℂ) :
    Option (Fin 3) → ℂ
  | none => a*v none
  | some i => a*v (some i)+b*(dir i:ℂ)*v none

theorem continuumCutoffJet_radial (a b : ℂ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hd : ∑ i : Fin 3,dir i^2=1) :
    (∑ i : Fin 3,(dir i:ℂ)*continuumCutoffJet a b dir v (some i))=
      a*(∑ i : Fin 3,(dir i:ℂ)*v (some i))+b*v none := by
  have hd' : ∑ i : Fin 3,(dir i:ℂ)^2=1 := by exact_mod_cast hd
  simp only [continuumCutoffJet,mul_add,Finset.sum_add_distrib]
  rw [show (∑ i : Fin 3,(dir i:ℂ)*(a*v (some i))) =
      a*(∑ i : Fin 3,(dir i:ℂ)*v (some i)) by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring]
  rw [show (∑ i : Fin 3,(dir i:ℂ)*(b*(dir i:ℂ)*v none))=
      b*v none*(∑ i : Fin 3,(dir i:ℂ)^2) by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i hi;ring,hd',mul_one]

theorem continuumContourDensity_cutoff_commutator (mol : Molecule) (r θ τ : ℝ)
    (dir : R3) (E a b : ℂ) (w v : Option (Fin 3)→ℂ)
    (hd : ∑ i : Fin 3,dir i^2=1) :
    mol.continuumContourDensity r θ τ dir E w (continuumCutoffJet a b dir v)-
      mol.continuumContourDensity r θ τ dir E (continuumCutoffJet a b dir w) v =
      b/(2*continuumContourQP θ τ)*
        ((∑ i : Fin 3,(dir i:ℂ)*w (some i))*v none-
          w none*(∑ i : Fin 3,(dir i:ℂ)*v (some i))) := by
  have hleft : (∑ i : Fin 3,w (some i)*continuumCutoffJet a b dir v (some i))=
      a*(∑ i : Fin 3,w (some i)*v (some i))+
      b*v none*(∑ i : Fin 3,(dir i:ℂ)*w (some i)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i hi
    simp only [continuumCutoffJet];ring
  have hright : (∑ i : Fin 3,continuumCutoffJet a b dir w (some i)*v (some i))=
      a*(∑ i : Fin 3,w (some i)*v (some i))+
      b*w none*(∑ i : Fin 3,(dir i:ℂ)*v (some i)) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i hi
    simp only [continuumCutoffJet];ring
  unfold Molecule.continuumContourDensity continuumRadialJetPair continuumAngularJetPair continuumPhysicalRadialJetPair
  rw [hleft,hright,continuumCutoffJet_radial a b dir w hd,continuumCutoffJet_radial a b dir v hd]
  simp only [continuumCutoffJet]
  ring

end MolecularGround
