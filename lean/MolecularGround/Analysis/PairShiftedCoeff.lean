module
public import MolecularGround.Analysis.PairNormalizedTransport
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.rawCoeff_ae_zero (E : SecondExpansion B W slow)
    (j J : ℕ) (h : j<slow.index ∨ J<slow.index) :
    ∀ᵐ y : Config 1,∀ l l₀ X U,U∈({0}ᶜ:Set (Config 1)) →
      E.rawCoeff j J l l₀ X U y=0 := by
  have hz (a : Fin (A.F j).size) : (E.F ⟨j,a⟩ J).IsZeroOn ({0}ᶜ:Set (Config 1)) :=
    h.elim (fun hj=>E.grade_zero ⟨j,a⟩ hj J) (fun hJ=>E.order_zero J hJ ⟨j,a⟩)
  filter_upwards [ae_all_iff.2 (fun a=> (hz a).ae_forall)] with y hy l l₀ X U hU
  simp [rawCoeff,fun a=>hy a l₀ U hU]

lemma SecondExpansion.outerLogDeriv_ae_zero (E : SecondExpansion B W slow)
    (j J : ℕ) (h : j<slow.index ∨ J<slow.index) :
    ∀ᵐ y : Config 1,∀ l l₀ X U,U∈({0}ᶜ:Set (Config 1)) →
      E.outerLogDeriv j J l l₀ X U y=0 := by
  filter_upwards [E.rawCoeff_ae_zero j J h] with y hy l l₀ X U hU
  have he : (fun z=>E.rawCoeff j J z l₀ X U y) = fun _=>0 := funext fun z=>hy z l₀ X U hU
  have hd := E.rawCoeff_hasDerivAt_outer j J l l₀ X U y
  rw [he] at hd
  exact hd.unique (hasDerivAt_const l (0:ℂ))

def SecondExpansion.shiftedInnerDeriv (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
    E.innerLogDeriv (slow.index+n) (slow.index+i) l l₀ X U y

def SecondExpansion.shiftedOuterDeriv (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
    E.outerLogDeriv (slow.index+n) (slow.index+i) l l₀ X U y

end PairConeInitial
end MolecularGround
