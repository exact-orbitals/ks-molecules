module
public import MolecularGround.Analysis.ContinuumFredholmExterior
open MeasureTheory Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumFredholmPotential_small (mol : Molecule) (R A c ρ : ℝ)
    (hR : 0<R) (hc : 0<c) (hρ : 0<ρ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) :
    ∃ L, R≤L ∧ A+1≤L ∧ 0<L ∧
      ∀ r≥L,∀ θ (dir : R3), ‖dir‖=1 →
        ‖mol.continuumRadialPotential dir (continuumContourQ r θ)‖≤c*ρ/2 := by
  let Z := ∑ a,mol.charge a
  let C := ∑ a,6*mol.charge a*‖mol.position a‖
  let L := max (max R (A+1)) (max 1 (2*(Z+C)/(c*ρ)))
  have hRL : R≤L := (le_max_left _ _).trans (le_max_left _ _)
  have hAL : A+1≤L := (le_max_right _ _).trans (le_max_left _ _)
  have h1 : 1≤L := (le_max_left _ _).trans (le_max_right _ _)
  have hZ : 0≤Z := Finset.sum_nonneg (fun i _ => (mol.charge_pos i).le)
  have hC : 0≤C := Finset.sum_nonneg (fun i _ => by have hh := (mol.charge_pos i).le; positivity)
  refine ⟨L,hRL,hAL,hR.trans_le hRL,?_⟩
  intro r hr θ dir hd
  have hrp : 0<r := hR.trans_le (hRL.trans hr)
  have hq : ‖continuumContourQ r θ‖=r := by
    simp [continuumContourQ,Complex.norm_exp,Complex.mul_re,Complex.norm_real,Real.norm_of_nonneg hrp.le]
  have hU := mol.continuumRadialPotential_norm_bound dir hd (continuumContourQ r θ)
    (by rw [hq];exact hrp) (fun i=>by rw [hq]; exact (hQ i).trans (hRL.trans hr))
  rw [hq] at hU
  have hCr : C/r^2≤C/r := div_le_div_of_nonneg_left hC hrp (by nlinarith [h1.trans hr])
  have hLbound : 2*(Z+C)/(c*ρ)≤r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hbound : (Z+C)/r≤c*ρ/2 := by
    have h := (div_le_iff₀ (mul_pos hc hρ)).mp hLbound
    apply (div_le_iff₀ hrp).2
    nlinarith
  apply hU.trans
  rw [add_div] at hbound
  linarith

end MolecularGround
