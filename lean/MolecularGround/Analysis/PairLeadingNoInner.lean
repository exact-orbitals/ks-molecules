module
public import MolecularGround.Analysis.PairLogGrid
public import MolecularGround.Analysis.LaurentLogEvaluation
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- Nonresonant logarithmic transport is injective on polynomials,
including at degree zero. -/
lemma pairLogTransport_injective_zero (p : PairLogPolynomial) (k : Fin 2)
    (a b : ℂ) (ha : a≠0) (h : a • p+b • pderiv k p=0) : p=0 := by
  have hd := pairLogDegree_le_of_transport p k a b ha
  rw [h,totalDegree_zero] at hd
  have hz : pderiv k p=0 := by
    ext m
    rw [coeff_pderiv]
    have hzm : p.coeff (m+Finsupp.single k 1)=0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change p.totalDegree < (m+Finsupp.single k 1).sum (fun _ e=>e)
      rw [pairMonomialDegree_add_one]
      omega
    simp [hzm]
  rw [hz,smul_zero,add_zero] at h
  exact (smul_eq_zero.1 h).resolve_left ha

/-- A homogeneous transport recurrence cannot regenerate the eliminated
logarithmic variable. The induction differentiates the exact recurrence,
uses the previous coefficients' derivative zeros, then injectivity. -/
theorem pairLogRecurrence_innerIndependence (c : ℕ→PairLogPolynomial)
    (d D : ℂ) (hd : d≠0) (r : ℕ) (u : ℕ→ℂ)
    (h0 : pderiv 0 (c 0)=0)
    (hrec : ∀ n : ℕ,0<n →
      (d*(n:ℂ)) • c n+d • pderiv 0 (c n) =
      D • (((r+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) -
        ∑ j∈Finset.range (n-1),u (n-j-1) • c j) :
    ∀ n,pderiv 0 (c n)=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · simpa [hn] using h0
    have h := congrArg (pderiv 0) (hrec n (Nat.pos_of_ne_zero hn))
    have hprev := ih (n-1) (by omega)
    have hcomm : pderiv 0 (pderiv 1 (c (n-1)))=0 := by
      rw [pderiv_comm,hprev,map_zero]
    simp only [MvPolynomial.smul_eq_C_mul,map_add,map_sub,map_sum,pderiv_C_mul,hprev,hcomm,mul_zero,sub_zero] at h
    simp only [←MvPolynomial.smul_eq_C_mul] at h
    have hsum : (∑ j∈Finset.range (n-1),u (n-j-1) • pderiv 0 (c j))=0 :=
      Finset.sum_eq_zero fun j hj=>by rw [ih j (by have := Finset.mem_range.1 hj; omega),smul_zero]
    rw [hsum,sub_zero] at h
    exact pairLogTransport_injective_zero _ 0 _ _ (mul_ne_zero hd (by exact_mod_cast hn)) h

namespace PairConeInitial
open MeasureTheory
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The entire leading series is independent of the inner log,
not just the n=0 resonance. -/
theorem SecondExpansion.leadingLogPoly_all_innerDeriv_zero (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1)))
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) :
    ∀ n,pderiv 0 (E.shiftedLogPoly φ 0 n X U)=0 := by
  let c := fun n=>E.shiftedLogPoly φ 0 n X U
  let d : ℂ := slow.rate
  let r := slow.index
  let k := fun n=>(pairCrossCoeff X U n:ℂ)
  have hd : d≠0 := by dsimp [d]; exact_mod_cast slow.rate_pos.ne'
  refine pairLogRecurrence_innerIndependence c d (D:ℂ) hd r k
    (E.leadingLogPoly_innerDeriv_zero hD hC hm levels inverse hX hU hX' hU' hφ) ?_
  intro n hn
  have he := E.leadingTransportPoly_zero hD hC hm levels inverse n hX hU hX' hU' hφ
  change d • (((n:ℂ)-(0:ℕ)) • c n+pderiv 0 (c n))+
    (if 0<n then (D:ℂ) • (-((r+n-1:ℕ):ℂ) • c (n-1)+pderiv 1 (c (n-1))) else 0)+
    ∑ j∈Finset.range (n-1),k (n-j-1) • c j=0 at he
  simp only [if_pos hn,Nat.cast_zero,sub_zero,smul_add,smul_neg,smul_smul,neg_smul,smul_sub,zero_add] at he ⊢
  apply sub_eq_zero.mp
  convert he using 1 <;> abel

end PairConeInitial
end MolecularGround
