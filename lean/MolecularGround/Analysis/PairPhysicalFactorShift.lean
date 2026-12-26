module
public import MolecularGround.Analysis.PairPhysicalIntegratingFactor
public import MolecularGround.Analysis.PairPhaseCarrier
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The integer powers in the physical integrating factor are single
valued and must not be shifted with the logarithmic branch. -/
theorem pairPhysicalFactor_eq_zpow {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) (a : Config m×Config 1) {t : ℝ}
    (ht : t<d/D) :
    pairPhysicalFactor D d j i a t =
      t^i*(1-D*t/d)^(-(i+j:ℕ):ℤ) *
        pairPhaseRegularUnit D d a t *
        Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) := by
  have hu : 0<1-D*t/d := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    have h := (lt_div_iff₀ hD).1 ht
    linarith
  have h : Real.exp (-((i+j:ℕ):ℝ)*Real.log (1-D*t/d)) =
      (1-D*t/d)^(-(i+j:ℕ):ℤ) := by
    rw [neg_mul,Real.exp_neg,←Real.log_pow,Real.exp_log (pow_pos hu _),zpow_neg,zpow_natCast]
  unfold pairPhysicalFactor pairPhysicalPhase
  rw [h]
  ring

end MolecularGround
