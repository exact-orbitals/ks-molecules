module
public import MolecularGround.Analysis.PairCoordinateLogExpansion
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Finite rank permits one common null set for arbitrarily many
parameter values. This step is necessary before taking angular
derivatives, and does not differentiate an a.e. equality pointwise. -/
lemma ae_forall_finite_coordinates {ι α : Type*} [Fintype ι]
    (S : Set α) (c : α→ι→ℂ) (v : ι→R3→ℂ)
    (h : ∀ x∈S,∀ᵐ y : R3, (∑ a,c x a*v a y)=0) :
    ∀ᵐ y : R3, ∀ x∈S,(∑ a,c x a*v a y)=0 := by
  classical
  obtain ⟨T,hT,hspan⟩ := exists_finset_span_subset (c '' S)
  have hTzero (a : T) : ∀ᵐ y : R3, (∑ i,a.val i*v i y)=0 := by
    obtain ⟨x,hx,he⟩ := hT a.property
    rw [←he]
    exact h x hx
  filter_upwards [ae_all_iff.2 hTzero] with y hy x hx
  let L : (ι→ℂ)→ₗ[ℂ] ℂ := ∑ a,(v a y) • LinearMap.proj a
  have hL (z : ι→ℂ) : L z=∑ a,z a*v a y := by
    simp [L, mul_comm]
  have hker : Submodule.span ℂ (T:Set (ι→ℂ))≤LinearMap.ker L := by
    apply Submodule.span_le.2
    intro a ha
    change a∈LinearMap.ker L
    rw [LinearMap.mem_ker,hL]
    exact hy ⟨a,ha⟩
  have hxspan : c x∈Submodule.span ℂ (T:Set (ι→ℂ)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨x,hx,rfl⟩
  have := hker hxspan
  rwa [LinearMap.mem_ker,hL] at this

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Coordinate reconstruction with a single null set independent
of both angular variables and both logarithms. -/
theorem SecondExpansion.coordinateLogExpansion_commonAE (E : SecondExpansion B W slow)
    (i n : ℕ) {K : ℕ} (w : Fin K→R3→ℂ)
    (h : ∀ l₀ l X U, U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
         fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U) • w a y) :
    ∀ᵐ y : R3, ∀ l₀ l X U, U∈({0}ᶜ:Set (Config 1)) →
      E.doubleCoeff i n l₀ l X U (oneConfig y)=
        ∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U) • w a y := by
  classical
  let j := slow.index+n
  let J := slow.index+i
  let ι := (Σ a : Fin (A.F j).size, Fin (E.F ⟨j,a⟩ J).size) ⊕ Fin K
  let α := ℝ×ℝ×Config m×Config 1
  let S : Set α := {x | x.2.2.2∈({0}ᶜ:Set (Config 1))}
  let c (x : α) : ι→ℂ := Sum.elim
    (fun a=>(A.F j).factor x.2.1 x.2.2.1 a.1 *
      (E.F ⟨j,a.1⟩ J).factor x.1 x.2.2.2 a.2)
    (fun a=> -(pairLogEval x.1 x.2.1
      (E.shiftedLogPoly (w a) i n x.2.2.1 x.2.2.2)))
  let v : ι→R3→ℂ := Sum.elim
    (fun a y=>(E.F ⟨j,a.1⟩ J).space a.2 (oneConfig y)) w
  have he (x : α) (y : R3) : (∑ a,c x a*v a y)=
      E.doubleCoeff i n x.1 x.2.1 x.2.2.1 x.2.2.2 (oneConfig y) -
        ∑ a,pairLogEval x.1 x.2.1
          (E.shiftedLogPoly (w a) i n x.2.2.1 x.2.2.2) • w a y := by
    simp only [ι,Fintype.sum_sum_type,c,v,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma,
      neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
    congr 1
    simp only [doubleCoeff,rawCoeff,LogCoefficient.value_eq,Finset.mul_sum,j,J,mul_assoc]
  have hz (x : α) (hx : x∈S) : ∀ᵐ y : R3,(∑ a,c x a*v a y)=0 := by
    filter_upwards [h x.1 x.2.1 x.2.2.1 x.2.2.2 hx] with y hy
    rw [he]
    exact sub_eq_zero.2 hy
  filter_upwards [ae_forall_finite_coordinates S c v hz] with y hy l₀ l X U hU
  have hz := hy (l₀,l,X,U) hU
  rw [he] at hz
  exact sub_eq_zero.1 hz

end PairConeInitial
end MolecularGround
