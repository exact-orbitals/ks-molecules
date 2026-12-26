module
public import MolecularGround.Analysis.PairPhysicalIntegratingFactor
public import MolecularGround.Analysis.PairNonparallelTube
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- The leading integrating factor is normalized to one at the
initial ratio. The logarithm is harmless at this endpoint. -/
theorem pairPhysicalFactor_zero_continuous {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (j : ℕ) {a : Config m×Config 1} (ha : a∈pairNonparallel m) :
    ContinuousAt (pairPhysicalFactor D d j 0 a) 0 ∧ pairPhysicalFactor D d j 0 a 0=1 := by
  obtain ⟨δ,hδ,hTube⟩ := pairNonparallel_tube ha
  let l := (-1:ℝ)
  let r := d/D+1
  have h0 : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  have h := pairPhaseRegularUnit_joint_analyticAt hD hδ h0 hT a
    (fun b hb s _=>hTube b hb s) 0 h0
  have hc : ContinuousAt (pairPhaseRegularUnit D d a) 0 :=
    h.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hlog : ContinuousAt (fun t : ℝ=>Real.log (1-D*t/d)) 0 := by
    have hx : ContinuousAt (fun t : ℝ=>1-D*t/d) 0 :=
      continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const d)
    exact (Real.continuousAt_log (by simp [hd.ne'])).comp hx
  refine ⟨?_,?_⟩
  · unfold pairPhysicalFactor pairPhysicalPhase
    simp only [pow_zero,zero_add,one_mul]
    exact ((continuousAt_const.mul hlog).rexp).mul
      (hc.mul ((continuousAt_const.mul hlog).rexp))
  · simp [pairPhysicalFactor,pairPhysicalPhase,pairPhaseRegularUnit]

end MolecularGround
