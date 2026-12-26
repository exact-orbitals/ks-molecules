module
public import MolecularGround.Analysis.PairAdmissiblePrimitiveMatch
open Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The projection onto the level at the order `i`, if the source of lower order has an admissible
continuation. The primitive has the given coefficients. -/
theorem SecondExpansion.exists_levelContinuation_of_source (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ)
    (G : (Config m×Config 1)×ℝ→ℝ→ℂ)
    (hG : IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) G 0)
    (g : ℕ → Config m×Config 1→PairLogPolynomial)
    (hge : ∀ n l₀ l,∀ a∈C ×ˢ ({0}ᶜ:Set (Config 1)),pairLogEval l₀ l (g n a)=
      -(∫ y,inner ℂ (φ y)
        (E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y))))
    (hGsum : ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • G (a,t) τ=
        pairCharacteristicSum D slow.rate τ (fun n=>g n a) t) :
    ∃ F : (Config m×Config 1)×ℝ→ℝ→ℂ,
      IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate/D) F 0 ∧
      ∀ a∈((C ×ˢ {0}ᶜ) ∩ pairNonparallel m),∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F (a,t) τ =
          pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) t := by
  let S := C ×ˢ ({0}ᶜ : Set (Config 1))
  let V := S ∩ pairNonparallel m
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  have hV : IsOpen V := hS.inter (pairNonparallel_open m)
  have hnp : V⊆pairNonparallel m := Set.inter_subset_right
  let c := fun n (a : Config m×Config 1)=>E.shiftedLogPoly φ i n a.1 a.2
  obtain ⟨K,hcS,hcK,hcG⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse i φ hφ.memLp
  refine exists_pairAdmissiblePrimitiveMatch hD slow.rate_pos slow.index i hV hnp c K
    (fun n p=> (hcS n p).mono Set.inter_subset_left)
    (fun n a ha=>hcK n a ha.1) (fun a ha=>hcG a ha.1 []) G hG ?_
  intro a ha τ
  obtain ⟨gg,hgg,R,hR,hode⟩ := E.exists_primitiveEquation hD hC hm levels inverse hφ i ha.1.1 ha.2
  have he (n : ℕ) : gg n=g n a := by
    apply pairLogEval_injective
    intro l₀ l
    exact (hgg n l₀ l).trans (hge n l₀ l a ha.1).symm
  obtain ⟨S,hS,hgs⟩ := hGsum a ha
  refine ⟨min R (min S (slow.rate/D)),lt_min hR (lt_min hS (div_pos slow.rate_pos hD)),fun t ht ht' =>?_⟩
  have htR := ht'.trans_le (min_le_left _ _)
  have htS := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htD := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh := hode τ t ht htR
  dsimp only at hh
  rw [show gg=fun n=>g n a from funext he,←hgs t ht htS τ] at hh
  rw [pairReducedPrimitiveWeight_eq hD slow.rate_pos slow.index i a ht htD,Complex.real_smul]
  convert hh using 1
  simp only [Complex.real_smul,Complex.ofReal_div,Prod.eta]
  ring
end PairConeInitial
end MolecularGround
