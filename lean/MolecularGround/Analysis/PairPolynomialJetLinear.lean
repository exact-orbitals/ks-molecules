module
public import MolecularGround.Analysis.PairPolynomialJetRules
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {p q : E→PairLogPolynomial} {x : E}

lemma pairLogDirectional_sub (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) (hq : PairLogSmooth U q)
    (hpK : ∀ y∈U,(p y).totalDegree≤K) (hqK : ∀ y∈U,(q y).totalDegree≤K)
    (hx : x∈U) :
    pairLogDirectional K v (fun y=>p y-q y) x =
      pairLogDirectional K v p x-pairLogDirectional K v q x := by
  ext m
  rw [pairLogDirectional_coeff hU K v _ (fun y hy=>(totalDegree_sub _ _).trans
      (max_le (hpK y hy) (hqK y hy))) hx,
    MvPolynomial.coeff_sub,pairLogDirectional_coeff hU K v p hpK hx,
    pairLogDirectional_coeff hU K v q hqK hx]
  unfold pairLogDirectionalCoeff
  simp_rw [MvPolynomial.coeff_sub]
  rw [fderiv_fun_sub (((hp m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (((hq m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rfl

lemma pairLogDirectional_const_smul (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) (a : ℂ)
    (hpK : ∀ y∈U,(p y).totalDegree≤K) (hx : x∈U) :
    pairLogDirectional K v (fun y=>a • p y) x=a • pairLogDirectional K v p x := by
  rw [pairLogDirectional_smul hU K v hp (ha:=contDiffOn_const) hpK hx]
  simp

lemma pairLogDirectional_sum (hU : IsOpen U) (K : ℕ) (v : E)
    {ι : Type*} (s : Finset ι) (p : ι→E→PairLogPolynomial)
    (hp : ∀ j∈s,PairLogSmooth U (p j)) (hpK : ∀ j∈s,∀ y∈U,(p j y).totalDegree≤K)
    (hx : x∈U) :
    pairLogDirectional K v (fun y=>∑ j∈s,p j y) x =
      ∑ j∈s,pairLogDirectional K v (p j) x := by
  ext m
  rw [pairLogDirectional_coeff hU K v _ (fun y hy=>totalDegree_finsetSum_le (fun j hj=>hpK j hj y hy)) hx,
    MvPolynomial.coeff_sum]
  have he : ∀ j∈s,(pairLogDirectional K v (p j) x).coeff m=pairLogDirectionalCoeff v (p j) m x :=
    fun j hj=>pairLogDirectional_coeff hU K v (p j) (hpK j hj) hx m
  rw [Finset.sum_congr rfl he]
  unfold pairLogDirectionalCoeff
  simp_rw [MvPolynomial.coeff_sum]
  rw [fderiv_fun_sum (fun j hj=>((hp j hj m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp

lemma pairLogDirectional_smooth (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) (hpK : ∀ y∈U,(p y).totalDegree≤K) :
    PairLogSmooth U (pairLogDirectional K v p) := by
  intro m
  have h : Set.EqOn (fun x=>(pairLogDirectional K v p x).coeff m)
      (pairLogDirectionalCoeff v p m) U := fun x hx=>pairLogDirectional_coeff hU K v p hpK hx m
  have hs : ContDiffOn ℝ ∞ (pairLogDirectionalCoeff v p m) U := by
    unfold pairLogDirectionalCoeff
    exact ((hp m).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  exact hs.congr (fun x hx=>(h hx))

end MolecularGround
