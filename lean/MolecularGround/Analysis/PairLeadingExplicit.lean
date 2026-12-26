module
public import MolecularGround.Analysis.PairNextProjectionContinuation
public import MolecularGround.Analysis.PairLeadingPolynomial
public import MolecularGround.Analysis.PairLeadingCoordinates
public import MolecularGround.Analysis.PairLeadingConst
open Filter Topology MeasureTheory MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The case of the order zero: the leading coefficients lie in the finite-dimensional level. -/
theorem SecondExpansion.leading_explicit_continuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    ∀ x∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate x*Real.log (1-D*t/slow.rate)) •
        ((pairLeadingReducedFactor D slow.rate slow.index (x,t):ℂ) *
          pairLogEval 0 τ (E.shiftedLogPoly φ 0 0 x.1 x.2)) =
        pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ 0 n x.1 x.2) t := by
  let S := C ×ˢ ({0}ᶜ : Set (Config 1))
  let V := S ∩ pairNonparallel m
  obtain ⟨N,a,ha,hcoords⟩ := E.exists_leadingLevelCoordinates hC hm levels inverse
  let c := fun j n (x : Config m×Config 1)=>E.shiftedLogPoly (a j) 0 n x.1 x.2
  let z := fun j=>∫ y,inner ℂ (φ y) (a j y)
  let F (j : Fin N) (p : (Config m×Config 1)×ℝ) (τ : ℝ) :=
    (pairLeadingReducedFactor D slow.rate slow.index p:ℂ)*
      pairLogEval 0 τ (E.shiftedLogPoly (a j) 0 0 p.1.1 p.1.2)
  have hF (j : Fin N) : IsPairAdmissiblePolynomial V (slow.rate/D) (F j) 0 :=
    E.leading_isAdmissiblePolynomial hD hC
  have hFe (j : Fin N) (x : Config m×Config 1) (hx : x∈V) :
      ∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate x*Real.log (1-D*t/slow.rate)) • F j (x,t) τ =
        pairCharacteristicSum D slow.rate τ (fun n=>c j n x) t := by
    obtain ⟨R,hR,he⟩ := E.exists_leadingCharacteristic_continuation hD hC hm levels inverse (ha j) hx.1.1 hx.2
    refine ⟨min R (slow.rate/D),lt_min hR (div_pos slow.rate_pos hD),fun t ht ht' τ=>?_⟩
    have htR := ht'.trans_le (min_le_left _ _)
    have htD := ht'.trans_le (min_le_right _ _)
    rw [he τ t ht htR,pairPhysicalFactor_eq_zpow hD slow.rate_pos slow.index 0 x htD]
    simp only [F,pairLeadingReducedFactor,Complex.real_smul,Complex.ofReal_mul,pow_zero,one_mul,
      Nat.zero_add,Complex.ofReal_zpow]
    ring
  have hc (j : Fin N) (x : Config m×Config 1) (hx : x∈V) :
      ∃ K : ℕ,(∀ n,(c j n x).totalDegree≤K) ∧ PairGeometric (fun n=>c j n x) := by
    obtain ⟨K,_,hK,hG⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse 0 (a j) (ha j).memLp
    exact ⟨K,fun n=>hK n x hx.1,hG x hx.1 []⟩
  obtain ⟨hZ,hZe⟩ := admissibleFiniteCombination D slow.rate c z F hF hc hFe
  intro x hx
  have hPoly (n : ℕ) : (∑ j,MvPolynomial.C (z j)*c j n x) =
      E.shiftedLogPoly φ 0 n x.1 x.2 := by
    apply pairLogEval_injective
    intro l₀ l
    rw [shiftedLogPoly,E.projectedLogPoly_eval _ hφ]
    have hEq := hcoords n l₀ l x.1 x.2 hx.1.1 hx.1.2
    have heq : (∫ y,inner ℂ (φ y) (E.doubleCoeff 0 n l₀ l x.1 x.2 (oneConfig y))) =
        ∫ y,inner ℂ (φ y) (∑ j,pairLogEval l₀ l (c j n x) • a j y) :=
      integral_congr_ae (hEq.mono (fun y hy=>congrArg (inner ℂ (φ y)) hy))
    -- The projected polynomial and the leading reconstruction are
    -- related by the same coefficient evaluation already used for every order.
    symm
    change (∫ y,inner ℂ (φ y) (E.doubleCoeff 0 n l₀ l x.1 x.2 (oneConfig y)))=_
    rw [heq]
    simp only [smul_eq_mul]
    rw [integral_complex_inner_sum Finset.univ φ hφ a (fun j _=>(ha j).memLp)]
    simp only [pairLogEval,map_sum,map_mul,MvPolynomial.eval_C,z,c]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨R,hR,he⟩ := hZe x hx
  refine ⟨R,hR,fun t ht htR τ=>?_⟩
  have he' := he t ht htR τ
  simp_rw [hPoly] at he'
  rw [←he']
  congr 1
  rw [←hPoly 0]
  simp only [pairLogEval,map_sum,map_mul,MvPolynomial.eval_C,F,c]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem SecondExpansion.leadingProjectedContinuation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    E.HasProjectedContinuation φ 0 :=
  ⟨_,E.leading_isAdmissiblePolynomial hD hC,
    E.leading_explicit_continuation hD hC hm levels inverse φ hφ⟩

end PairConeInitial
end MolecularGround
