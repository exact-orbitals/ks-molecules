module
public import MolecularGround.Analysis.PairPhysicalPrimitiveEquation
public import MolecularGround.Analysis.PairNonparallelTube
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- At every second index the projected generating series divided by the integrating factor is a
primitive of the source. This holds at each pair of directions that are not parallel. -/
theorem SecondExpansion.exists_primitiveEquation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (ha : (X,U)∈pairNonparallel m) :
    ∃ g : ℕ→PairLogPolynomial,
      (∀ n l₀ l,pairLogEval l₀ l (g n)=
        -(∫ y,inner ℂ (φ y) (E.shiftedLower i n l₀ l (pairUnit X) (pairUnit U) (oneConfig y)))) ∧
      ∃ R>0, ∀ τ t,0<t → t<R →
        let c := fun n=>E.shiftedLogPoly φ i n X U
        let d := slow.rate
        let F := pairPhysicalFactor D d slow.index i (X,U)
        HasDerivAt (fun s=>pairCharacteristicSum D d τ c s/(F s:ℂ))
          (pairCharacteristicSum D d τ g t/(((d-D*t)*t*F t:ℝ):ℂ)) t := by
  have hU : U∈({0}ᶜ:Set (Config 1)) := ha.2.1
  obtain ⟨g,hg,R,hR,hode⟩ := E.exists_physicalCharacteristicODE hD hC hm levels inverse hφ i hX hU
  obtain ⟨K,hcSmooth,hK,hcG⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse i φ hφ.memLp
  have hXU : (X,U)∈C ×ˢ ({0}ᶜ:Set (Config 1)) := ⟨hX,hU⟩
  let c := fun n=>E.shiftedLogPoly φ i n X U
  obtain ⟨A₀,hA₀,M,hM,hc⟩ := hcG (X,U) hXU []
  let d := slow.rate
  let S := min R (min (d/(2*D)) (1/(2*M)))
  have hd : 0<d := slow.rate_pos
  refine ⟨g,hg,S,lt_min hR (lt_min (by positivity) (by positivity)),fun τ t ht htS=>?_⟩
  have htD : t<d/(2*D) := htS.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htD' : t<d/D := htD.trans (by apply (div_lt_div_iff₀ (by positivity : 0<2*D) hD).2; nlinarith)
  have hMt : 2*M*t<1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0<2*M)).1
      (htS.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hder := pairCharacteristicSum_hasDerivAt D d τ hD hd c
    (fun n=>hK n (X,U) hXU) hA₀.le hM ht htD hMt hc
  let l := (-1:ℝ)
  let r := d/D+1
  have h0 : (0:ℝ)∈Set.Ioo l r := ⟨by norm_num [l],by dsimp [r]; positivity⟩
  have hT : d/D∈Set.Ioo l r := ⟨lt_trans (by norm_num [l] : l<0) (div_pos hd hD),by dsimp [r]; linarith⟩
  have hTube : ∀ s∈Set.Ioo l r,((X,U),s)∈pairCrossNormalizedDomain m :=
    fun s _=>pairNonparallel_domain ha s
  have hode' := hode τ t ht (htS.trans_le (min_le_left _ _))
  dsimp only at hode' ⊢
  have hh := pairPhysicalPrimitive_hasDerivAt hD hd h0 hT (X,U) hTube slow.index i ht htD'
    hder (G:=pairCharacteristicSum D d τ g t) (by rw [←hder.deriv]; exact hode')
  exact hh

end PairConeInitial
end MolecularGround
