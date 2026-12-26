module
public import MolecularGround.Analysis.PairCrossGenerating
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Sum the same-index transport on an arbitrary L² projection,
not just the eigenstate projections for which the lower equation holds. -/
theorem SecondExpansion.exists_transportSum (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : MemLp φ 2 volume) (i : ℕ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∃ R>0,∀ τ t,0<t → t<R →
        let c := fun n=>E.shiftedLogPoly φ i n X U
        let g := fun n=>E.shiftedTransportPoly φ i n (pairUnit X) (pairUnit U)
        let d := slow.rate
        let Q := pairCrossCoulomb (pairUnit X) (pairUnit U)
        ((d-D*t)*t) • deriv (pairCharacteristicSum D d τ c) t+
          (t*(Q t-Q 0)-D*t*(slow.index:ℕ)-d*(i:ℕ)) •
            pairCharacteristicSum D d τ c t=pairCharacteristicSum D d τ g t := by
  let c := fun n=>E.shiftedLogPoly φ i n X U
  let g := fun n=>E.shiftedTransportPoly φ i n (pairUnit X) (pairUnit U)
  have hXU : (X,U)∈C ×ˢ ({0}ᶜ:Set (Config 1)) := ⟨hX,hU⟩
  have hc := E.allOrderGrowth hD.ne' hC hm levels inverse i φ hφ
  have hg := E.shiftedTransportPoly_unit_growth hC hm φ hφ i hc
  obtain ⟨K,hcSmooth,hK,hcG⟩ := hc
  obtain ⟨J,hgSmooth,hJ,hgG⟩ := hg
  have hc' : PairGeometric c := hcG (X,U) hXU []
  have hg' : PairGeometric g := hgG (X,U) hXU []
  have hX0 := (hC.isOpenCone hm).ne_zero X hX
  have hXu : pairUnit X∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ hX
  have hpos : ∀ ν,pos (pairUnit X) ν≠0 := (hC.separated _ hXu).1
  obtain ⟨U₀,hU₀,F,hF,hcross⟩ := pairCrossCoeff_geometric (pairUnit X) (pairUnit U) hpos
  let u := fun n=>(normalizedCrossCoeff X U (n+1):ℂ)
  have hu : ScalarGeometric u := by
    refine ⟨U₀*F,by positivity,F,hF,fun n=>?_⟩
    have h := hcross (n+1)
    rw [pow_succ] at h
    simpa only [u,normalizedCrossCoeff,Complex.norm_real,mul_comm F (F^n),mul_assoc] using h
  have hrec (n : ℕ) :
      (slow.rate:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n)) =
        g n+(if 0<n then (D:ℂ) • (((slow.index+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2) • c k := by
    have hcross' : (∑ k∈Finset.range (n-1),u (n-k-2) • c k) =
        ∑ k∈Finset.range (n-1),(pairCrossCoeff (pairUnit X) (pairUnit U) (n-k-1):ℂ) • c k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.1 hk
      unfold u normalizedCrossCoeff
      rw [show n-k-2+1=n-k-1 by omega]
    rw [hcross']
    unfold g SecondExpansion.shiftedTransportPoly
    simp only [E.shiftedLogPoly_unit φ hφ _ _ hC hm hX hU]
    change _ = _ 
    by_cases hn : 0<n
    · simp only [if_pos hn, smul_add,smul_sub,smul_smul,neg_smul,smul_neg]
      unfold c
      abel
    · simp only [if_neg hn]
      unfold c
      abel
  obtain ⟨R,hR,hode⟩ := pairGeneratingODE_of_geometric D slow.rate hD slow.rate_pos c g u i slow.index
    (K:=max K J) (fun n=>(hK n (X,U) hXU).trans (le_max_left _ _))
    (fun n=>(hJ n (X,U) hXU).trans (le_max_right _ _)) hc' hg' hu hrec
  obtain ⟨S,hS,hcross⟩ := exists_pairCrossGenerating_eq X U hpos
  refine ⟨min R S,lt_min hR hS,fun τ t ht htRS=>?_⟩
  have hh := hode τ t ht (htRS.trans_le (min_le_left _ _))
  dsimp only at hh ⊢
  have hx := hcross t ht (htRS.trans_le (min_le_right _ _))
  rw [pow_two,mul_assoc,hx] at hh
  simpa only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast] using hh

end PairConeInitial
end MolecularGround
