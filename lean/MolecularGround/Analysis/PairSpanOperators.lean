module
public import MolecularGround.Analysis.PairInnerAESpan
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.InInnerSpan.mono {E : SecondExpansion B W slow}
    {J : ℕ} {V V' : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V) (hVV' : V≤V') :
    E.InInnerSpan J V' := fun i l U hU=>aeSpan_mono hVV' (h i l U hU)

lemma SecondExpansion.doubleTerm_mem_aeSpan (E : SecondExpansion B W slow)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (j : ℕ) (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (E.doubleTerm j J l l₀ X U ∘ oneConfig)∈aeSpan V := by
  have he : E.doubleTerm j J l l₀ X U ∘ oneConfig =
      ∑ a : Fin (A.F j).size, A.termCoordinate j l X a X •
        (fun y=>E.innerTerm ⟨j,a⟩ J l₀ (oneConfig y) U) := by
    funext y
    simp [doubleTerm]
  rw [he]
  exact (aeSpan V).sum_mem fun a _=>(aeSpan V).smul_mem _ (E.innerTerm_mem_aeSpan h ⟨j,a⟩ l₀ hU)

lemma SecondExpansion.reconstructedTerm_mem_aeSpan (E : SecondExpansion B W slow)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (j : ℕ) (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (fun y=>E.reconstructedTerm j J l l₀ X (oneConfig y) U)∈aeSpan V := by
  have he : (fun y=>E.reconstructedTerm j J l l₀ X (oneConfig y) U) =
      ∑ a : Fin (A.F j).size, (A.F j).factor l X a •
        (fun y=>E.innerTerm ⟨j,a⟩ J l₀ (oneConfig y) U) := by
    funext y
    simp [reconstructedTerm,mul_comm]
  rw [he]
  exact (aeSpan V).sum_mem fun a _=>(aeSpan V).smul_mem _ (E.innerTerm_mem_aeSpan h ⟨j,a⟩ l₀ hU)

lemma SecondExpansion.reconstructedDifferential_mem_aeSpan (E : SecondExpansion B W slow)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (j p : ℕ) (l l₀ : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (fun y=>tagDifferential slow.rate p (E.reconstructedTerm j J l l₀ X (oneConfig y)) U)∈aeSpan V := by
  have he : (fun y=>tagDifferential slow.rate p (E.reconstructedTerm j J l l₀ X (oneConfig y)) U) =
      ∑ a : Fin (A.F j).size, (A.F j).factor l X a •
        (fun y=>tagDifferential slow.rate p (E.innerTerm ⟨j,a⟩ J l₀ (oneConfig y)) U) := by
    funext y
    unfold reconstructedTerm
    rw [tagDifferential_sum_mul slow.rate p (f:=fun a : Fin (A.F j).size => E.innerTerm ⟨j,a⟩ J l₀ (oneConfig y))
      (fun a=>(A.F j).factor l X a) isClosed_singleton.isOpen_compl hU
      (fun a _=>(E.regular ⟨j,a⟩ J).contDiffOn_seriesTerm
        (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide))
        ((j:ℤ)-(J:ℤ)) l₀ (oneConfig y))]
    simp [mul_comm]
  rw [he]
  exact (aeSpan V).sum_mem fun a _=>(aeSpan V).smul_mem _ (E.innerDifferential_mem_aeSpan h ⟨j,a⟩ l₀ p hU)

lemma SecondExpansion.outerDifferential_mem_aeSpan (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (j p : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (fun y=>tagDifferential D p (E.doubleOuterFunction j J l l₀ X U (oneConfig y)) X)∈aeSpan V := by
  have he : (fun y=>tagDifferential D p (E.doubleOuterFunction j J l l₀ X U (oneConfig y)) X) =
      ∑ a : Fin (A.F j).size, tagDifferential D p (A.termCoordinate j l X a) X •
        (fun y=>E.innerTerm ⟨j,a⟩ J l₀ (oneConfig y) U) := by
    funext y
    unfold doubleOuterFunction
    rw [tagDifferential_sum_mul D p _ hC.isOpen hX (fun a _=>A.termCoordinate_smooth hC hm j l X a)]
    simp
  rw [he]
  exact (aeSpan V).sum_mem fun a _=>(aeSpan V).smul_mem _ (E.innerTerm_mem_aeSpan h ⟨j,a⟩ l₀ hU)

end PairConeInitial
end MolecularGround
