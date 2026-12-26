module
public import MolecularGround.Analysis.PairPolynomialJets
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {p q : E→PairLogPolynomial} {x : E}

lemma PairLogSmooth.add (hp : PairLogSmooth U p) (hq : PairLogSmooth U q) :
    PairLogSmooth U (fun y=>p y+q y) := by
  intro m
  simp_rw [MvPolynomial.coeff_add]
  exact (hp m).add (hq m)

lemma PairLogSmooth.sub (hp : PairLogSmooth U p) (hq : PairLogSmooth U q) :
    PairLogSmooth U (fun y=>p y-q y) := by
  intro m
  simp_rw [MvPolynomial.coeff_sub]
  exact (hp m).sub (hq m)

lemma PairLogSmooth.smul (hp : PairLogSmooth U p) {a : E→ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    PairLogSmooth U (fun y=>a y • p y) := by
  intro m
  simp_rw [coeff_smul,smul_eq_mul]
  exact ha.mul (hp m)

lemma PairLogSmooth.pderiv (hp : PairLogSmooth U p) (k : Fin 2) :
    PairLogSmooth U (fun y=>pderiv k (p y)) := by
  intro m
  simp_rw [coeff_pderiv]
  exact (hp _).mul contDiffOn_const

lemma PairLogSmooth.sum {ι : Type*} (s : Finset ι) (p : ι→E→PairLogPolynomial)
    (hp : ∀ j∈s, PairLogSmooth U (p j)) :
    PairLogSmooth U (fun y=>∑ j∈s,p j y) := by
  intro m
  simp_rw [MvPolynomial.coeff_sum]
  exact ContDiffOn.sum fun j hj=>hp j hj m

lemma PairLogSmooth.const (p : PairLogPolynomial) : PairLogSmooth U (fun _=>p) :=
  fun _=>contDiffOn_const

lemma PairLogSmooth.monomial (m : Fin 2→₀ℕ) {a : E→ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    PairLogSmooth U (fun y=>monomial m (a y)) := by
  intro n
  classical
  by_cases h : m=n
  · simpa [coeff_monomial,h] using ha
  · simp only [coeff_monomial,if_neg h]
    exact contDiffOn_const

lemma PairLogSmooth.mul (hp : PairLogSmooth U p) (hq : PairLogSmooth U q) :
    PairLogSmooth U (fun y=>p y*q y) := by
  intro m
  simp_rw [MvPolynomial.coeff_mul]
  exact ContDiffOn.sum fun ab _=>(hp ab.1).mul (hq ab.2)

lemma pairLogDirectional_congr {U : Set E} (hU : IsOpen U) (K : ℕ)
    (v : E) (he : Set.EqOn p q U) (hx : x∈U) :
    pairLogDirectional K v p x=pairLogDirectional K v q x := by
  unfold pairLogDirectional
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  unfold pairLogDirectionalCoeff
  have hh : (fun y=>(p y).coeff (pairLogMonomial a b))=ᶠ[𝓝 x] fun y=>(q y).coeff (pairLogMonomial a b) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [he hy]
  rw [hh.fderiv_eq]

lemma pairLogDirectional_add (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) (hq : PairLogSmooth U q)
    (hpK : ∀ y∈U,(p y).totalDegree≤K) (hqK : ∀ y∈U,(q y).totalDegree≤K)
    (hx : x∈U) :
    pairLogDirectional K v (fun y=>p y+q y) x =
      pairLogDirectional K v p x+pairLogDirectional K v q x := by
  ext m
  rw [pairLogDirectional_coeff hU K v _ (fun y hy=>(totalDegree_add _ _).trans
      (max_le (hpK y hy) (hqK y hy))) hx,
    MvPolynomial.coeff_add,pairLogDirectional_coeff hU K v p hpK hx,
    pairLogDirectional_coeff hU K v q hqK hx]
  unfold pairLogDirectionalCoeff
  simp_rw [MvPolynomial.coeff_add]
  rw [fderiv_fun_add (((hp m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (((hq m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  rfl

lemma pairLogDirectional_smul (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) {a : E→ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (hpK : ∀ y∈U,(p y).totalDegree≤K) (hx : x∈U) :
    pairLogDirectional K v (fun y=>a y • p y) x =
      a x • pairLogDirectional K v p x+(fderiv ℝ a x v) • p x := by
  ext m
  rw [pairLogDirectional_coeff hU K v _ (fun y hy=>(totalDegree_smul_le _ _).trans (hpK y hy)) hx,
    MvPolynomial.coeff_add,coeff_smul,coeff_smul,pairLogDirectional_coeff hU K v p hpK hx]
  unfold pairLogDirectionalCoeff
  simp_rw [coeff_smul,smul_eq_mul]
  change fderiv ℝ (a * (fun y=>(p y).coeff m)) x v=_
  rw [fderiv_mul ((ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (((hp m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp [smul_eq_mul,mul_comm,add_comm]

lemma pairLogDirectional_pderiv (hU : IsOpen U) (K : ℕ) (v : E)
    (hp : PairLogSmooth U p) (hpK : ∀ y∈U,(p y).totalDegree≤K)
    (k : Fin 2) (hx : x∈U) :
    pairLogDirectional K v (fun y=>pderiv k (p y)) x =
      pderiv k (pairLogDirectional K v p x) := by
  ext m
  rw [pairLogDirectional_coeff hU K v _ (fun y hy=>(pairPDeriv_degree_le _ _).trans (hpK y hy)) hx,
    coeff_pderiv,pairLogDirectional_coeff hU K v p hpK hx]
  unfold pairLogDirectionalCoeff
  simp_rw [coeff_pderiv]
  rw [fderiv_mul_const (((hp _).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  simp [smul_eq_mul,mul_comm]

end MolecularGround
