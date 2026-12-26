module
public import MolecularGround.Analysis.PairUnitRecurrence
public import MolecularGround.Analysis.PairLogGrid
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficientwise smoothness of logarithmic polynomials on an open
angular set. No topology or norm on the entire infinite polynomial ring
is required. -/
def PairLogSmooth (U : Set E) (p : E→PairLogPolynomial) : Prop :=
  ∀ m,ContDiffOn ℝ ∞ (fun x=>(p x).coeff m) U

def pairLogDirectionalCoeff (v : E) (p : E→PairLogPolynomial) (m : Fin 2→₀ℕ) (x : E) : ℂ :=
  fderiv ℝ (fun y=>(p y).coeff m) x v

/-- A polynomial jet reconstructed from its derivative coefficients in
one fixed finite rectangular log grid. -/
def pairLogDirectional (K : ℕ) (v : E) (p : E→PairLogPolynomial) (x : E) : PairLogPolynomial :=
  ∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
    monomial (pairLogMonomial a b) (pairLogDirectionalCoeff v p (pairLogMonomial a b) x)

lemma pairLogDirectional_coeff_grid (K : ℕ) (v : E) (p : E→PairLogPolynomial)
    (x : E) (m : Fin 2→₀ℕ) (ha : m 0≤K) (hb : m 1≤K) :
    (pairLogDirectional K v p x).coeff m=pairLogDirectionalCoeff v p m x := by
  classical
  unfold pairLogDirectional
  simp only [MvPolynomial.coeff_sum,coeff_monomial]
  have hka : m 0∈Finset.range (K+1) := Finset.mem_range.2 (by omega)
  have hkb : m 1∈Finset.range (K+1) := Finset.mem_range.2 (by omega)
  rw [Finset.sum_eq_single (m 0)]
  · rw [Finset.sum_eq_single (m 1)]
    · simp [pairLogMonomial_eta]
    · intro b hbm hbn
      have hh : pairLogMonomial (m 0) b≠m := by
        intro h
        apply hbn
        simpa only [pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 1) h
      simp [hh]
    · exact fun h=>False.elim (h hkb)
  · intro a ham han
    apply Finset.sum_eq_zero
    intro b hbm
    have hh : pairLogMonomial a b≠m := by
      intro h; apply han
      simpa only [pairLogMonomial_apply_zero] using congrArg (fun q : Fin 2→₀ℕ=>q 0) h
    simp [hh]
  · exact fun h=>False.elim (h hka)

lemma pairLogDirectional_coeff_outside (K : ℕ) (v : E) (p : E→PairLogPolynomial)
    (x : E) (m : Fin 2→₀ℕ) (h : K < m 0 ∨ K < m 1) :
    (pairLogDirectional K v p x).coeff m=0 := by
  classical
  unfold pairLogDirectional
  simp only [MvPolynomial.coeff_sum,coeff_monomial]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hh : pairLogMonomial a b≠m := by
    intro he
    have h₁ : a=m 0 := by simpa only [pairLogMonomial_apply_zero] using congrArg (fun q : Fin 2→₀ℕ=>q 0) he
    have h₂ : b=m 1 := by simpa only [pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 1) he
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    omega
  simp [hh]

/-- The reconstructed jet is the derivative of every coefficient,
including those outside the fixed grid, because they vanish on an open
neighborhood. -/
lemma pairLogDirectional_coeff {U : Set E} (hU : IsOpen U) (K : ℕ)
    (v : E) (p : E→PairLogPolynomial) (hp : ∀ x∈U,(p x).totalDegree≤K)
    {x : E} (hx : x∈U) (m : Fin 2→₀ℕ) :
    (pairLogDirectional K v p x).coeff m=pairLogDirectionalCoeff v p m x := by
  by_cases h : K < m 0 ∨ K < m 1
  · rw [pairLogDirectional_coeff_outside K v p x m h]
    unfold pairLogDirectionalCoeff
    have hz : (fun y=>(p y).coeff m) =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [←pairLogMonomial_eta m]
      exact pairLogMonomial_coeff_zero _ (hp y hy) h
    rw [hz.fderiv_eq]
    simp
  · exact pairLogDirectional_coeff_grid K v p x m (by omega) (by omega)

lemma pairLogDirectional_degree {U : Set E} (hU : IsOpen U) (K : ℕ)
    (v : E) (p : E→PairLogPolynomial) (hp : ∀ x∈U,(p x).totalDegree≤K)
    {x : E} (hx : x∈U) :
    (pairLogDirectional K v p x).totalDegree≤K := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  by_contra! hd
  have hne := mem_support_iff.1 hm
  rw [pairLogDirectional_coeff hU K v p hp hx] at hne
  unfold pairLogDirectionalCoeff at hne
  have hz : (fun y=>(p y).coeff m) =ᶠ[𝓝 x] fun _=>0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact coeff_eq_zero_of_totalDegree_lt ((hp y hy).trans_lt hd)
  rw [hz.fderiv_eq] at hne
  simp at hne

end MolecularGround
