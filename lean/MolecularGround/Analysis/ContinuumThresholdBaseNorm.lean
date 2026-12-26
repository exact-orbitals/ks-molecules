module
public import MolecularGround.Analysis.ContinuumPhysicalH1
public import MolecularGround.Analysis.ContinuumBasicEstimateUnbounded
public import MolecularGround.Analysis.ContinuumThresholdMass
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- In the unweighted space the threshold norm has exactly the usual
gradient, inverse-radius mass and energy mass components. -/
theorem continuumThresholdBaseNorm_components
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i=>J (some i) u))
    (e : ℝ) (he : 0≤e) (v : H)
    (hMI : Integrable (continuumWeightedMassDensity J (fun _=>0) e v)) :
    let X := continuumWeightedXNorm J (fun _=>0) e v
    Integrable (fun x=>‖J none v x‖^2/‖x‖) ∧
    X^2=(∑ i : Fin 3,‖J (some i) v‖^2)+(∫ x,‖J none v x‖^2/‖x‖)+e*‖J none v‖^2 := by
  intro X
  have hK := continuumWeightedKineticDensity_integral J hG (fun _=>0) v v
    (by filter_upwards [] with x; simp)
    (by intro i;filter_upwards [] with x; simp)
  have hMass : continuumWeightedMassDensity J (fun _=>0) e v =
      fun x=>‖J none v x‖^2/‖x‖+e*‖J none v x‖^2 := by
    funext x
    unfold continuumWeightedMassDensity
    simp
  have hL2 : Integrable (fun x=>e*‖J none v x‖^2) := ((Lp.memLp (J none v)).integrable_norm_pow two_ne_zero).const_mul _
  have hI : Integrable (fun x=>‖J none v x‖^2/‖x‖) := by
    rw [hMass] at hMI
    apply (hMI.sub hL2).congr
    filter_upwards [] with x
    exact add_sub_cancel_right _ _
  refine ⟨hI,?_⟩
  unfold X continuumWeightedXNorm
  rw [Real.sq_sqrt, hK.2,hMass,integral_add hI hL2,integral_const_mul,←toReal_eLpNorm_sq (Lp.memLp (J none v))]
  · simp only [Lp.norm_def]
    ring
  · rw [hK.2]
    exact add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (integral_nonneg fun x=>continuumWeightedMassDensity_nonneg J (fun _=>0) e he v x)

end MolecularGround
