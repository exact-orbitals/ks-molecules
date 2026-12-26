module
public import MolecularGround.Analysis.PairAdmissibleAlgebra
public import MolecularGround.Analysis.PairTransportSum
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The scalar zeroth-order coefficient in the exact physical
same-index transport equation. -/
def pairTransportZero {m : ℕ} (D d : ℝ) (j i : ℕ) (p : (Config m×Config 1)×ℝ) : ℝ :=
  p.2*(pairCrossNormalizedJoint p-pairCrossNormalizedJoint (p.1,0))-D*p.2*j-d*i

/-- Same-index transport after factoring the common fractional phase. -/
def pairReducedTransport {m : ℕ} (D d : ℝ) (j i : ℕ)
    (f : (Config m×Config 1)×ℝ→ℝ→ℂ) (p : (Config m×Config 1)×ℝ) (τ : ℝ) : ℂ :=
  (d-D*p.2) • pairReducedRatio D d f p τ + pairTransportZero D d j i p • f p τ

lemma pairTransportZero_admissible {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) {V : Set (Config m×Config 1)}
    (hnp : V⊆pairNonparallel m) :
    IsPairAdmissibleRatio V (d/D) (pairTransportZero D d j i) 0 := by
  apply IsPairAdmissibleRatio.of_analyticAt (div_pos hd hD)
  intro a ha t _
  have h0 : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>pairCrossNormalizedJoint (p.1,0)) (a,t) := by
    have hp : AnalyticAt ℝ (fun p : (Config m×Config 1)×ℝ=>(p.1,(0:ℝ))) (a,t) :=
      analyticAt_fst.prod analyticAt_const
    exact AnalyticAt.comp (f:=fun p : (Config m×Config 1)×ℝ=>(p.1,(0:ℝ)))
      (pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain (hnp ha) 0)) hp
  unfold pairTransportZero
  exact ((analyticAt_snd.mul ((pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain (hnp ha) t)).sub h0)).sub
    ((analyticAt_const.mul analyticAt_snd).mul analyticAt_const)).sub analyticAt_const

theorem IsPairAdmissiblePolynomial.reducedTransport {m : ℕ} {D d : ℝ}
    (hD : 0<D) (hd : 0<d) (j i : ℕ) {V : Set (Config m×Config 1)} (hV : IsOpen V)
    (hnp : V⊆pairNonparallel m) {f : (Config m×Config 1)×ℝ→ℝ→ℂ} {q : ℤ}
    (hf : IsPairAdmissiblePolynomial V (d/D) f q) :
    IsPairAdmissiblePolynomial V (d/D) (pairReducedTransport D d j i f) q := by
  have h : IsPairAdmissibleRatio V (d/D) (fun p : (Config m×Config 1)×ℝ=>d-D*p.2) 0 :=
    .of_analyticAt (div_pos hd hD) fun _ _ _ _=>analyticAt_const.sub (analyticAt_const.mul analyticAt_snd)
  have h1 := (IsPairAdmissiblePolynomial.of_ratio h).smul (hf.reducedRatio hV hnp hD hd)
  have h2 := (IsPairAdmissiblePolynomial.of_ratio (pairTransportZero_admissible hD hd j i hnp)).smul hf
  unfold pairReducedTransport
  simpa only [zero_add] using h1.add h2

end MolecularGround
