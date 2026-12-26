module
public import MolecularGround.Analysis.PairPhaseJointRegular
public import MolecularGround.Analysis.PairNormalizedCrossJet
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Joint regular factor of the characteristic phase, including the
normalized tag geometry. -/
def pairCrossDivDiff {m : ℕ} (T : ℝ) (a : (Config m×Config 1)×ℝ) : ℝ :=
  ∑ ν : Fin m,invNormDivDiff T ((pos a.1.1 ν,pos a.1.2 0),a.2)

lemma pairCrossDivDiff_eq {m : ℕ} {T : ℝ} {a : (Config m×Config 1)×ℝ}
    (ht : a.2≠T) (h1 : a∈pairCrossNoncollision m)
    (h2 : (a.1,T)∈pairCrossNoncollision m) :
    pairCrossDivDiff T a=(pairCrossJoint a-pairCrossJoint (a.1,T))/(a.2-T) := by
  unfold pairCrossDivDiff pairCrossJoint pairCrossCoulomb
  rw [←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ν hν
  exact invNormDivDiff_eq ht (h1 ν) (h2 ν)

lemma pairCrossDivDiff_analyticAt {m : ℕ} {T : ℝ} {a : (Config m×Config 1)×ℝ}
    (h1 : a∈pairCrossNoncollision m) (h2 : (a.1,T)∈pairCrossNoncollision m) :
    AnalyticAt ℝ (pairCrossDivDiff T) a := by
  unfold pairCrossDivDiff
  have h (ν : Fin m) : AnalyticAt ℝ (fun b : (Config m×Config 1)×ℝ=>
      invNormDivDiff T ((pos b.1.1 ν,pos b.1.2 0),b.2)) a := by
    let L₁ := (posL ν).comp ((ContinuousLinearMap.fst ℝ (Config m) (Config 1)).comp
      (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ))
    let L₂ := (posL (0:Fin 1)).comp ((ContinuousLinearMap.snd ℝ (Config m) (Config 1)).comp
      (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ))
    let L : ((Config m×Config 1)×ℝ)→L[ℝ]((R3×R3)×ℝ) :=
      (L₁.prod L₂).prod (ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ)
    exact AnalyticAt.comp (f:=L) (g:=invNormDivDiff T)
      (invNormDivDiff_analyticAt T _ (h1 ν) (h2 ν)) (L.analyticAt _)
  convert (Finset.analyticAt_sum Finset.univ fun ν _=>h ν) using 1
  funext b
  simp

def pairPhaseNormalizedRegular {m : ℕ} (D d : ℝ) (a : (Config m×Config 1)×ℝ) : ℝ :=
  -pairCrossDivDiff (d/D) ((pairUnit a.1.1,pairUnit a.1.2),a.2)/D

/-- The phase's joint regular part is analytic through t=d/D on the
nonparallel angular domain. -/
theorem pairPhaseNormalizedRegular_analyticAt {m : ℕ} {D d : ℝ}
    (hD : D≠0) {a : (Config m×Config 1)×ℝ}
    (h1 : a∈pairCrossNormalizedDomain m)
    (h2 : (a.1,d/D)∈pairCrossNormalizedDomain m) :
    AnalyticAt ℝ (pairPhaseNormalizedRegular D d) a := by
  have h := AnalyticAt.comp
    (f:=fun b : (Config m×Config 1)×ℝ=>((pairUnit b.1.1,pairUnit b.1.2),b.2))
    (g:=pairCrossDivDiff (d/D))
    (pairCrossDivDiff_analyticAt h1.2.2 h2.2.2)
    (pairCrossNormalizedMap_analyticAt a h1.1 h1.2.1)
  exact h.neg.div analyticAt_const hD

/-- Exact pole-subtracted identity in the physical normalized geometry.
The joint analytic extension agrees away from the characteristic point. -/
theorem pairPhaseNormalizedRegular_eq {m : ℕ} {D d : ℝ} {a : (Config m×Config 1)×ℝ}
    (ht : a.2≠d/D) (h1 : a∈pairCrossNormalizedDomain m)
    (h2 : (a.1,d/D)∈pairCrossNormalizedDomain m) :
    pairPhaseNormalizedRegular D d a=
      pairPhaseRegular (pairUnit a.1.1) (pairUnit a.1.2) D d a.2 := by
  unfold pairPhaseNormalizedRegular pairPhaseRegular
  rw [pairCrossDivDiff_eq (a:=((pairUnit a.1.1,pairUnit a.1.2),a.2)) ht h1.2.2 h2.2.2,dslope_of_ne _ ht,slope_def_field]
  rfl

end MolecularGround
