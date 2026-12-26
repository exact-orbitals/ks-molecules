module
public import MolecularGround.Analysis.PairJetTaylor
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The full two-direction cross interaction, with the radius ratio
as an independent final coordinate. -/
def pairCrossJoint {m : ℕ} (a : (Config m×Config 1)×ℝ) : ℝ :=
  pairCrossCoulomb a.1.1 a.1.2 a.2

def pairCrossNoncollision (m : ℕ) : Set ((Config m×Config 1)×ℝ) :=
  {a | ∀ ν, pos a.1.1 ν-a.2•pos a.1.2 0≠0}

lemma pairCrossNoncollision_open (m : ℕ) : IsOpen (pairCrossNoncollision m) := by
  unfold pairCrossNoncollision
  rw [show {a : (Config m×Config 1)×ℝ | ∀ ν, pos a.1.1 ν-a.2•pos a.1.2 0≠0} =
    ⋂ ν : Fin m, (fun a : (Config m×Config 1)×ℝ=>pos a.1.1 ν-a.2•pos a.1.2 0) ⁻¹' ({0}ᶜ:Set R3) by
      ext a; simp]
  apply isOpen_iInter_of_finite
  intro ν
  have hA : Continuous (fun a : (Config m×Config 1)×ℝ=>pos a.1.1 ν) :=
    (posL ν).continuous.comp (continuous_fst.comp continuous_fst)
  have hB : Continuous (fun a : (Config m×Config 1)×ℝ=>pos a.1.2 0) :=
    (posL (0:Fin 1)).continuous.comp (continuous_snd.comp continuous_fst)
  exact isClosed_singleton.isOpen_compl.preimage (hA.sub (continuous_snd.smul hB))

lemma pairCrossJoint_analyticAt {m : ℕ} {a : (Config m×Config 1)×ℝ}
    (ha : a∈pairCrossNoncollision m) : AnalyticAt ℝ pairCrossJoint a := by
  unfold pairCrossJoint pairCrossCoulomb
  have haν (ν : Fin m) : AnalyticAt ℝ (fun b : (Config m×Config 1)×ℝ=>1/‖pos b.1.1 ν-b.2•pos b.1.2 0‖) a := by
    let L₁ := (posL ν).comp ((ContinuousLinearMap.fst ℝ (Config m) (Config 1)).comp
      (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ))
    let L₂ := (posL (0:Fin 1)).comp ((ContinuousLinearMap.snd ℝ (Config m) (Config 1)).comp
      (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ))
    let L : ((Config m×Config 1)×ℝ)→L[ℝ]((R3×R3)×ℝ) :=
      (L₁.prod L₂).prod (ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ)
    have h := analyticAt_invNorm_joint (pos a.1.1 ν) (pos a.1.2 0) a.2 (ha ν)
    exact AnalyticAt.comp (f:=L) (g:=fun b : (R3×R3)×ℝ=>1/‖b.1.1-b.2•b.1.2‖) h (L.analyticAt _)
  convert (Finset.analyticAt_sum Finset.univ fun ν _=>haν ν) using 1
  funext b
  simp

end MolecularGround
