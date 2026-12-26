module
public import MolecularGround.Analysis.PairGeneratingODEGeometric
public import MolecularGround.Analysis.PairCharacteristicSource
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The true scalar projection of every second-order double
expansion satisfies the characteristic generating ODE on an open
ratio interval, with one radius independent of τ. The forcing is the
strictly lower-order source. -/
theorem SecondExpansion.exists_characteristicODE (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∃ g : ℕ→PairLogPolynomial,
      (∀ n l₀ l,pairLogEval l₀ l (g n)=
        -(∫ y,inner ℂ (φ y) (E.shiftedLower i n l₀ l (pairUnit X) (pairUnit U) (oneConfig y)))) ∧
      ∃ R>0, ∀ τ t,0<t → t<R →
        let c := fun n=>E.shiftedLogPoly φ i n X U
        let d := slow.rate
        let u := fun n=>(normalizedCrossCoeff X U (n+1):ℂ)
        ((d-D*t)*t) • deriv (pairCharacteristicSum D d τ c) t+
          ((t:ℂ)^2*pairPowerSum u t-(D*t*(slow.index:ℕ):ℝ)-(d*(i:ℕ):ℝ))*
            pairCharacteristicSum D d τ c t=pairCharacteristicSum D d τ g t := by
  obtain ⟨g,hg,hgEval,hgRec⟩ := E.exists_characteristicSource hD.ne' hC hm levels inverse hφ i
  let c := fun n=>E.shiftedLogPoly φ i n X U
  let gg := fun n=>g n (X,U)
  have hXU : (X,U)∈C ×ˢ ({0}ᶜ:Set (Config 1)) := ⟨hX,hU⟩
  obtain ⟨K,hcSmooth,hK,hcG⟩ := E.allOrderGrowth hD.ne' hC hm levels inverse i φ hφ.memLp
  obtain ⟨J,hgSmooth,hJ,hgG⟩ := hg
  have hc' : PairGeometric c := hcG (X,U) hXU []
  have hg' : PairGeometric gg := hgG (X,U) hXU []
  have hX0 := (hC.isOpenCone hm).ne_zero X hX
  have hU0 : U≠0 := hU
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
        gg n+(if 0<n then (D:ℂ) • (((slow.index+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2) • c k := by
    have h := hgRec n (X,U) hXU
    change (slow.rate:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n)) =
        gg n+(if 0<n then (D:ℂ) • (((slow.index+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0)-
        ∑ k∈Finset.range (n-1),(normalizedCrossCoeff X U (n-k-1):ℂ) • c k at h
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    unfold u
    rw [show n-k-2+1=n-k-1 by omega]
  refine ⟨gg,fun n l₀ l=>hgEval n l₀ l (X,U) hXU,?_⟩
  exact pairGeneratingODE_of_geometric D slow.rate hD slow.rate_pos c gg u i slow.index
    (K:=max K J) (fun n=>(hK n (X,U) hXU).trans (le_max_left _ _))
    (fun n=>(hJ n (X,U) hXU).trans (le_max_right _ _)) hc' hg' hu hrec
end PairConeInitial
end MolecularGround
