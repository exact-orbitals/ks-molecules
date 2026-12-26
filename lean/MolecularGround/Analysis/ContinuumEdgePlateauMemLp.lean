module
public import MolecularGround.Analysis.ContinuumEdgeLensAdmissible
open MeasureTheory Set Filter Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumPlateauCoefficient_memLp_exterior (mol : Molecule)
    (α : ℝ) (E : ℂ) (Ω : Set R3) (R : ℝ) (hR : 0<R)
    (hΩ : ∀ x∈Ω,R≤‖x‖) (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hΩm : MeasurableSet Ω) (u : R3→ℂ) (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (fun x=>mol.continuumPlateauRealCoefficient α E x*u x) 2 (volume.restrict Ω) := by
  let Z := ∑ a,mol.charge a
  have hZ : 0≤Z := Finset.sum_nonneg fun i _=>(mol.charge_pos i).le
  have hM := mol.continuumPlateauRealCoefficient_measurable α E
  apply hu.of_le_mul (c:=2*(3*Z/R+‖E‖)) (hM.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hΩm] with x hx
  have hr := hΩ x hx
  have hr0 := hR.trans_le hr
  have hb := mol.continuumPlateauCoefficient_bound x α E (continuumRealEmbed x)
    (fun a=>(hQ a).trans hr) (by rw [sub_self,norm_zero];positivity)
  rw [mol.continuumPlateauCoefficient_real x x α E hr0 (fun i=>(hQ i).trans hr)] at hb
  change ‖mol.continuumPlateauRealCoefficient α E x‖≤2*(3*Z/‖x‖+‖E‖) at hb
  change ‖mol.continuumPlateauRealCoefficient α E x*u x‖≤_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hb.trans (by gcongr)

end MolecularGround
