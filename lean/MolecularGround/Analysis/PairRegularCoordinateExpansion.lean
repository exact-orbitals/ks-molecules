module
public import MolecularGround.Analysis.PairRegularCoordinates
public import MolecularGround.Analysis.PairCoordinateLogExpansion
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Each entire second-order family has continuous weighted H²
spectator coordinates, with one positive weight for all orders.
The orthonormal basis is selected in the regular subspace. -/
theorem SecondExpansion.exists_regularCoordinateLogExpansion (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ t>0,∀ i : ℕ,∃ K : ℕ,∃ w : Fin K→R3→ℂ,
      (∀ a,Continuous (w a) ∧ IsWeightedH2 t (w a) ∧ w a 0=0) ∧
      ∀ n l₀ l X U,U∈({0}ᶜ:Set (Config 1)) →
        (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
          fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U) • w a y := by
  obtain ⟨t,ht,h⟩ := E.exists_commonWeightedH2Span hC hm levels inverse
  refine ⟨t,ht,fun i=>?_⟩
  obtain ⟨N,v,hv,hspan,hrep,_⟩ := h (slow.index+i)
  let s : Set (R3→ℂ) := {u | Continuous u ∧ IsWeightedH2 t u ∧ u 0=0 ∧
      u∈aeSpan (Submodule.span ℂ (Set.range v))}
  obtain ⟨K,w,hw,hcoord⟩ := exists_regularWeightedCoordinates v ht.le hv s (fun _ h=>h)
  refine ⟨K,w,hw,fun n l₀ l X U hU=>?_⟩
  let u := E.doubleCoeff i n l₀ l X U ∘ oneConfig
  let c := fun a : Fin (A.F (slow.index+n)).size=>(A.F (slow.index+n)).factor l X a
  have he : u=∑ a : Fin (A.F (slow.index+n)).size,
      c a • ((E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U ∘ oneConfig) := by
    funext y
    simp [u,c,doubleCoeff,rawCoeff]
  have hu : u∈aeSpan (Submodule.span ℂ (Set.range v)) := by
    rw [he]
    exact (aeSpan _).sum_mem fun a _=>(aeSpan _).smul_mem _ (hspan _ l₀ U hU)
  choose r hrc hrH hre using fun a : Fin (A.F (slow.index+n)).size=>hrep ⟨slow.index+n,a⟩ l₀ U hU
  let z : R3→ℂ := fun y=>∑ a,c a • r a y
  have hze : u=ᵐ[volume] z := by
    filter_upwards [ae_all_iff.2 hre] with y hy
    rw [he]
    simp only [Finset.sum_apply,Pi.smul_apply,z]
    exact Finset.sum_congr rfl fun a _=>congrArg (fun q=>c a • q) (hy a)
  have hzC : Continuous z := continuous_finsetSum _ fun a _=>(hrc a).const_smul (c a)
  have hzH : IsWeightedH2 t z := weightedH2_sum_cartesian Finset.univ
      (fun a _=>weightedH2_const_mul_cartesian (hrH a) (c a))
  have hzS : z∈s := by
    have hz0 := (E.doubleCoeff_vanishes i n l₀ l X U).oneConfig_zero hzC hze.symm
      ((show HasWeight t z from hzH.1).memLp ht.le)
    refine ⟨hzC,hzH,hz0,?_⟩
    obtain ⟨g,hg,hge⟩ := hu
    exact ⟨g,hg,hze.symm.trans hge⟩
  refine hze.trans (ae_of_all _ fun y=>?_ )
  rw [hcoord z hzS]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have hwLp : MemLp (w a) 2 volume := ((show HasWeight t (w a) from (hw a).2.1.1)).memLp ht.le
  rw [shiftedLogPoly,E.projectedLogPoly_eval (w a) hwLp]
  change (∫ q,inner ℂ (w a q) (z q))=∫ q,inner ℂ (w a q) (u q)
  apply integral_congr_ae
  filter_upwards [hze] with q hq
  rw [hq]

end PairConeInitial
end MolecularGround
