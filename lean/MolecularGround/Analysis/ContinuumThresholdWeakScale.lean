module
public import MolecularGround.Analysis.ContinuumThresholdBaseScale
public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra
open MeasureTheory Filter
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumWeakEquation_smul (J : ContinuumJetIndex→H→L[ℂ] ContinuumL2)
    (A : H→L[ℂ] H) (q : R3→ℂ) (v : H) (s : R3→ℂ) (c : ℂ)
    (h : ContinuumWeakEquation J A q v s) :
    ContinuumWeakEquation J A q (c • v) (fun x=>c*s x) := by
  intro u
  rw [map_smul,inner_smul_right,h u,←integral_const_mul]
  congr 1
  funext x
  ring

theorem continuumRadiusMass_smul (s : R3→ℂ) (c : ℂ)
    (hS : MemLp (continuumRadiusMass s) 2 volume) :
    ∃ hS' : MemLp (continuumRadiusMass (fun x=>c*s x)) 2 volume,
    ‖hS'.toLp _‖=‖c‖*‖hS.toLp _‖ := by
  have he : continuumRadiusMass (fun x=>c*s x)=‖c‖ • continuumRadiusMass s := by
    funext x
    unfold continuumRadiusMass
    rw [norm_mul,Pi.smul_apply,smul_eq_mul]
    ring
  let hS' : MemLp (continuumRadiusMass (fun x=>c*s x)) 2 volume := he ▸ hS.const_smul ‖c‖
  refine ⟨hS',?_⟩
  have hEq : hS'.toLp _ = ‖c‖ • hS.toLp _ := by
    apply Lp.ext
    filter_upwards [hS'.coeFn_toLp,hS.coeFn_toLp,Lp.coeFn_smul ‖c‖ (hS.toLp _)] with x hx hy hz
    rw [hx,hz,Pi.smul_apply,hy,he]
    rfl
  rw [hEq,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]

end MolecularGround
