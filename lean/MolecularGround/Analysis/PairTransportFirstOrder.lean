module
public import MolecularGround.Analysis.PairPhysicalAmplitude
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

namespace LogCoefficient
variable {m q : ℕ} {F : LogCoefficient m q} {C : Set (Config m)}

/-- Scalar coordinate derivative. -/
def derivFactor (F : LogCoefficient m q) (l : ℝ) (X : Config m) (a : Fin F.size) : ℂ :=
  ∑ p : Fin (F.logDegree+1), ((p:ℝ)*l^((p:ℕ)-1)) • F.coeff a p X

lemma hasDerivAt_factor (F : LogCoefficient m q) (l : ℝ) (X : Config m) (a : Fin F.size) :
    HasDerivAt (fun l=>F.factor l X a) (F.derivFactor l X a) l := by
  unfold factor derivFactor
  exact HasDerivAt.fun_sum fun p _=>(hasDerivAt_pow (p:ℕ) l).smul_const (F.coeff a p X)

lemma IsRegular.factor_homogeneous (hF : F.IsRegular C) (l : ℝ) {X : Config m}
    (hX : X∈C) {t : ℝ} (ht : 0<t) (a : Fin F.size) :
    F.factor l (t • X) a = F.factor l X a := by
  simp only [factor,hF.homogeneous a _ t ht X hX]
end LogCoefficient

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The first-order inner operator cancels its own Coulomb exponent. -/
lemma SecondExpansion.innerTerm_firstOrder (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    mol.tagOperator slow.rate 1 (pos y) (E.innerTerm i s l₀ y) U =
      (slow.rate/‖U‖*E.innerAmplitude i.1 s l₀ U) •
        (((((i.1:ℤ)-(s:ℤ)):ℤ):ℝ) • (E.F i s).value (l₀+Real.log ‖U‖) U y +
          (E.F i s).derivValue (l₀+Real.log ‖U‖) U y) := by
  have hγ := isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)
  have hs := (E.regular i s).contDiffOn_seriesTerm hγ ((i.1:ℤ)-(s:ℤ)) l₀ y
  exact tagOperator_one_seriesTerm (mol:=mol) (q:=1) slow.rate_pos.ne' isDirectionCone_single
    (by decide) hU ((hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hU)).differentiableAt (by simp))
    (fun t ht => (E.regular i s).value_smul ht _ hU y)
    ((E.F i s).hasDerivAt_value _ U y) (pos y)

/-- The outer first-order term with both inner electrons counted. -/
lemma firstOrder_termCoordinate (A : PairConeInitial mol D L C)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) (a : Fin (A.F j).size)
    (y : Fin 2 → R3) :
    mol.tagOperator D 1 y (A.termCoordinate j l X a) X =
      (D/‖X‖*A.amplitude j l X) •
        ((-(j:ℝ)) • (A.F j).factor l X a + (A.F j).derivFactor l X a) := by
  have h := tagOperator_one_seriesTerm (mol:=mol) (q:=2) (D:=D)
    (p:=-(j:ℤ)) (l:=l-Real.log ‖X‖) (b:=fun l X=>(A.F j).factor l X a)
    (b':=(A.F j).derivFactor l X a) hD hC hm hX
    ((A.termCoordinate_smooth hC hm j l X a).contDiffAt (hC.isOpen.mem_nhds hX) |>.differentiableAt (by simp))
    (fun t ht => (A.regular j).factor_homogeneous _ hX ht a)
    (by rw [sub_add_cancel]; exact (A.F j).hasDerivAt_factor l X a) y
  simpa [termCoordinate,amplitude] using h

/-- The cross monopole combines with the single-electron outer operator to
make the correct two-staying-electron first-order operator. -/
lemma tagOperator_one_plus_cross (mol : Molecule) {m : ℕ} (D : ℝ)
    (X : Config m) (U y : Config 1) (f : Config m → ℂ) :
    mol.tagOperator D 1 (pos y) f X +
      (∑ ν : Fin m,multipole 0 (pos X ν) (pos U 0)) • f X =
    mol.tagOperator D 1 (pos (pairDivision.join U y)) f X := by
  rw [tagOperator_eq_differential,tagOperator_eq_differential]
  have h := mol.sum_pairMultipoleDegree 0 X (pairDivision.join U y)
  simp only [Finset.range_one,Finset.sum_singleton,pairDivision.leaving_join,pairDivision.staying_join,
    Molecule_pairMultipoleDegree_split,ite_true] at h
  simp at h
  rw [show (1:ℕ)-1=0 from rfl,←h]
  module

end PairConeInitial
end MolecularGround
