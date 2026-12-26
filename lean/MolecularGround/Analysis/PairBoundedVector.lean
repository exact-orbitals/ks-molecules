module
public import MolecularGround.Analysis.PairRegularVectorContinuation
public import MolecularGround.Analysis.PairProjectedSource
public import MolecularGround.Analysis.PairContinuationHomogeneity
public import MolecularGround.Analysis.PairBoundedContinuation
public import MolecularGround.Analysis.PairCompactDirectionCone
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- All finite vector continuations on a single fixed angular
cone, now with uniform finite right-log degree at each order.
The original vector coordinates and all A.E. equalities are retained. -/
theorem SecondExpansion.exists_boundedVector (E : SecondExpansion B W slow)
    (hD : 0 < D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {K V' : Set (Config m×Config 1)} (hK : IsCompact K)
    (hKV : K⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (hVV : V'⊆((C ×ˢ {0}ᶜ) ∩ pairNonparallel m))
    (hu : Set.MapsTo (fun a : Config m×Config 1=>(pairUnit a.1,pairUnit a.2)) V' K) :
    ∃ s>0,∀ i : ℕ,∃ N : ℕ,∃ w : Fin N→R3→ℂ,
      (∀ j,Continuous (w j) ∧ IsWeightedH2 s (w j) ∧ w j 0=0) ∧
      ∃ F : Fin N→(Config m×Config 1)×ℝ→ℝ→ℂ,
      (∀ j,IsPairBoundedAdmissiblePolynomial V' (slow.rate/D) (F j) 0) ∧
      (∀ j,∀ s t : ℝ,0<s → 0<t → ∀ a r τ,F j ((s•a.1,t•a.2),r) τ=F j (a,r) τ) ∧
      (∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
        (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
          fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) i n X U) • w j y) ∧
      (∀ j,∀ a∈V',∃ R : ℝ,0<R ∧ ∀ (t : ℝ),0<t → t<R → ∀ τ : ℝ,
        Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F j (a,t) τ =
          pairCharacteristicSum D slow.rate τ (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) t) ∧
      ∀ a∈V',∃ R : ℝ,0<R ∧ ∀ (t : ℝ),0<t → t<R → ∀ τ : ℝ,
        ∀ᵐ y : R3,HasSum (fun n=>(t:ℂ)^n *
            E.doubleCoeff i n (pairCharacteristicInnerLog D slow.rate τ t)
              (pairCharacteristicOuterLog D slow.rate τ t) a.1 a.2 (oneConfig y))
            (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) •
              (∑ j,F j (a,t) τ • w j y)) := by
  obtain ⟨s,hs,h⟩ := E.exists_regularVectorContinuation hD hC hm levels inverse
  refine ⟨s,hs,fun i=>?_⟩
  obtain ⟨N,w,hw,F,hF,hco,hFe,hSum⟩ := h i
  let G : Fin N→(Config m×Config 1)×ℝ→ℝ→ℂ :=
    fun j p τ=>F j ((pairUnit p.1.1,pairUnit p.1.2),p.2) τ
  have hLp (j : Fin N) : MemLp (w j) 2 volume :=
    ((show HasWeight s (w j) from (hw j).2.1.1)).memLp hs.le
  have hEq (j : Fin N) (a : Config m×Config 1) (ha : a∈V') (t : ℝ)
      (ht : t∈Set.Ioo 0 (slow.rate/D)) (τ : ℝ) : G j (a,t) τ=F j (a,t) τ :=
    E.continuation_unit hD hC i (w j) (hLp j) (F j) (hF j) (hFe j) (hVV ha) ht τ
  refine ⟨N,w,hw,G,fun j=>(hF j).bounded_comp_unit hK hKV
    (hVV.trans Set.inter_subset_right) hu,?_,hco,?_,?_⟩
  · intro j s t hs ht a r τ
    simp only [G,pairUnit_smul hs,pairUnit_smul ht]
  · intro j a ha
    obtain ⟨R,hR,he⟩ := hFe j a (hVV ha)
    refine ⟨min R (slow.rate/D),lt_min hR (div_pos slow.rate_pos hD),fun t ht ht' τ=>?_⟩
    rw [hEq j a ha t ⟨ht,ht'.trans_le (min_le_right _ _)⟩ τ]
    exact he t ht (ht'.trans_le (min_le_left _ _)) τ
  · intro a ha
    obtain ⟨R,hR,he⟩ := hSum a (hVV ha)
    refine ⟨min R (slow.rate/D),lt_min hR (div_pos slow.rate_pos hD),fun t ht ht' τ=>?_⟩
    simp_rw [hEq _ a ha t ⟨ht,ht'.trans_le (min_le_right _ _)⟩ τ]
    exact he t ht (ht'.trans_le (min_le_left _ _)) τ

end PairConeInitial
end MolecularGround
