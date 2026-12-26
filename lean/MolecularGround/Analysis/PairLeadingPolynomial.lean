module
public import MolecularGround.Analysis.PairLeadingAdmissible
public import MolecularGround.Analysis.PairLeadingConst
open MvPolynomial MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

lemma pairLogEval_zero_inner_grid (p : PairLogPolynomial) {K : ℕ}
    (hK : p.totalDegree≤K) (τ : ℝ) :
    pairLogEval 0 τ p=∑ j : Fin (K+1),p.coeff (pairLogMonomial 0 j.val)*(τ:ℂ)^j.val := by
  rw [pairLogEval_grid p hK]
  rw [Finset.sum_eq_single 0]
  · simp
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>p.coeff (pairLogMonomial 0 j)*(τ:ℂ)^j)]
  · intro a ha hn
    apply Finset.sum_eq_zero
    intro b hb
    simp [zero_pow hn]
  · simp

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The zeroth order, after removal of the common fractional
phase, satisfies the full admissible polynomial class. -/
theorem SecondExpansion.leading_isAdmissiblePolynomial (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C)
    {φ : R3→ℂ} :
    let V := (C ×ˢ ({0}ᶜ:Set (Config 1)))∩pairNonparallel m
    IsPairAdmissiblePolynomial V (slow.rate/D)
      (fun p τ=> (pairLeadingReducedFactor D slow.rate slow.index p:ℂ)*
        pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 p.1.1 p.1.2)) 0 := by
  let V := (C ×ˢ ({0}ᶜ:Set (Config 1)))∩pairNonparallel m
  let K := E.projectedLogDegreeBound slow.index slow.index
  let c := fun (j : ℕ) (a : Config m×Config 1)=>
    (E.shiftedLogPoly φ 0 0 a.1 a.2).coeff (pairLogMonomial 0 j)
  have hV : IsOpen V := (hC.isOpen.prod isClosed_singleton.isOpen_compl).inter (pairNonparallel_open m)
  have hnp : V⊆pairNonparallel m := Set.inter_subset_right
  have hc (j : ℕ) : ContDiffOn ℝ ∞ (c j) V :=
    ((E.projectedLogPoly_smooth φ slow.index slow.index) (pairLogMonomial 0 j)).mono Set.inter_subset_left
  refine ⟨K,fun j p=>(pairLeadingReducedFactor D slow.rate slow.index p:ℂ)*c j.val p.1,
    fun j=>pairLeadingReduced_admissible hD slow.rate_pos slow.index hV hnp (c j.val) (hc j.val),?_⟩
  intro a ha t ht τ
  have hK : (E.shiftedLogPoly φ 0 0 a.1 a.2).totalDegree≤K := by
    simpa only [K,shiftedLogPoly,Nat.add_zero] using E.projectedLogPoly_degree φ slow.index slow.index a.1 a.2
  change (pairLeadingReducedFactor D slow.rate slow.index (a,t):ℂ)*pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 a.1 a.2)=∑ j : Fin (K+1),τ^j.val • ((pairLeadingReducedFactor D slow.rate slow.index (a,t):ℂ)*c j.val a)
  rw [pairLogEval_zero_inner_grid _ hK,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.real_smul,Complex.ofReal_pow,c]
  ring
end PairConeInitial
end MolecularGround
