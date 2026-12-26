module
public import MolecularGround.Analysis.ContinuumNoNonnegativeEigen
public import MolecularGround.Analysis.ContinuumNegativeMeasure
public import MolecularGround.Proofs.ReducedInverse
public import MolecularGround.Analysis.OneElectronLevels
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Nonnegative distributional L² eigenvectors vanish, by the
continuous representative provided by the shifted inverse. -/
theorem continuumNonnegativeWeakEigen_zero (mol : Molecule) (hn : 0 < mol.numNuclei)
    (b : ℝ) (hb : 0≤b) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    (U : ContinuumL2)
    (hU : ∀ η:R3 → ℝ,IsTest η → ∫ y,(mol.oneElectron η y-b*η y) • U y=0) : U=0 := by
  by_contra hne
  let f : ContinuumL2 := (b+c : ℝ) • U
  have hBU : B f=U := by
    apply (hB.eq_iff _ _).2
    intro η hη
    have h1 := L2Limit.integrable_smul (hη.oneElectron_memLp mol b) (Lp.memLp U)
    have h2 : Integrable (fun y=>((b+c)*η y) • U y) := L2Limit.integrable_smul (hη.memLp.const_smul (b+c)) (Lp.memLp U)
    have he : (fun y => (mol.oneElectron η y+c*η y) • U y)=
        fun y => (mol.oneElectron η y-b*η y) • U y+((b+c)*η y) • U y := by
      funext y
      rw [←add_smul]
      congr 1
      ring
    rw [he,integral_add h1 h2,hU η hη,zero_add]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (b+c : ℝ) U] with y hy
    change ((b+c)*η y) • U y=η y • f y
    unfold f
    rw [hy,mul_smul,smul_comm]
    rfl

  obtain ⟨u,huc,hueq⟩ := continuum_inverse_continuous mol c B hB f
  rw [hBU] at hueq
  have hum : MemLp u 2 volume := (memLp_congr_ae hueq).2 (Lp.memLp U)
  have hun : u≠0 := by
    intro h
    apply hne
    apply Lp.ext
    filter_upwards [hueq,Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy hz
    rw [←hy,hz,h]
  have hEq (η : R3 → ℝ) (hη : IsTest η) : ∫ y,(mol.oneElectron η y-b*η y) • u y=0 := by
    rw [←hU η hη]
    apply integral_congr_ae
    filter_upwards [hueq] with y hy
    rw [hy]
  exact continuumNoNonnegativeEigen mol hn b hb ⟨u,hun,huc,hum,hEq⟩

end MolecularGround
