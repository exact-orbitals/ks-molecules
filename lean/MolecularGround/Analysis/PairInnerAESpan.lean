module
public import MolecularGround.Analysis.PairAESpan
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- All evaluations at a fixed second order belong to the same
saturated finite span. The first index is unrestricted. -/
def SecondExpansion.InInnerSpan (E : SecondExpansion B W slow)
    (J : ℕ) (V : Submodule ℂ (R3→ℂ)) : Prop :=
  ∀ i : A.FullIndex,∀ l U, U∈({0}ᶜ:Set (Config 1)) →
    ((E.F i J).value l U ∘ oneConfig)∈aeSpan V

lemma SecondExpansion.doubleTerm_selected (E : SecondExpansion B W slow)
    (j J : ℕ) (a : Fin (A.F j).size) (l₀ : ℝ) (U y : Config 1) :
    E.doubleTerm j J (B.logarithm j a) l₀ (B.direction j a) U y =
      A.amplitude j (B.logarithm j a) (B.direction j a) • E.innerTerm ⟨j,a⟩ J l₀ y U := by
  rw [E.doubleTerm_eq]
  simp [reconstructedTerm,B.delta,Pi.single_apply,mul_ite]

lemma SecondExpansion.inInnerSpan_of_doubleTerm (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (J : ℕ) (V : Submodule ℂ (R3→ℂ))
    (h : ∀ j l l₀ X U, X∈C → U∈({0}ᶜ:Set (Config 1)) →
      (E.doubleTerm j J l l₀ X U ∘ oneConfig)∈aeSpan V) :
    E.InInnerSpan J V := by
  intro i l U hU
  let X := B.direction i.1 i.2
  let v := B.logarithm i.1 i.2
  let l₀ := l-Real.log ‖U‖
  have hn : X≠0 := fun hz => (hC.separated X (B.mem _ _)).1 ⟨0,hm⟩ (by rw [hz,pos_zero])
  have ha := A.amplitude_pos i.1 v hn
  have hU0 : U≠0 := by simpa using hU
  have hb : 0<E.innerAmplitude i.1 J l₀ U := by
    unfold innerAmplitude
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (norm_pos_iff.2 hU0) _)
  have h1 := h i.1 v l₀ X U (B.mem _ _) hU
  let a := A.amplitude i.1 v X * E.innerAmplitude i.1 J l₀ U
  have he : E.doubleTerm i.1 J v l₀ X U ∘ oneConfig =
      (a:ℂ) • ((E.F i J).value l U ∘ oneConfig) := by
    funext y
    simp only [Function.comp_apply,Pi.smul_apply]
    rw [E.doubleTerm_selected,E.innerTerm_at,sub_add_cancel,smul_smul]
    rfl
  rw [he] at h1
  have hne : (a:ℂ)≠0 := Complex.ofReal_ne_zero.2 (mul_pos ha hb).ne'
  have h2 := (aeSpan V).smul_mem (a:ℂ)⁻¹ h1
  rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at h2

lemma SecondExpansion.innerTerm_mem_aeSpan (E : SecondExpansion B W slow)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (i : A.FullIndex) (l₀ : ℝ) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (fun y=>E.innerTerm i J l₀ (oneConfig y) U)∈aeSpan V := by
  have he : (fun y=>E.innerTerm i J l₀ (oneConfig y) U)=
      (E.innerAmplitude i.1 J l₀ U:ℂ) • ((E.F i J).value (l₀+Real.log ‖U‖) U ∘ oneConfig) := by
    funext y
    rw [E.innerTerm_at]
    simp [Complex.real_smul]
  rw [he]
  exact (aeSpan V).smul_mem _ (h i _ U hU)

lemma SecondExpansion.innerDifferential_mem_aeSpan (E : SecondExpansion B W slow)
    {J : ℕ} {V : Submodule ℂ (R3→ℂ)} (h : E.InInnerSpan J V)
    (i : A.FullIndex) (l₀ : ℝ) (p : ℕ) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    (fun y=>tagDifferential slow.rate p (E.innerTerm i J l₀ (oneConfig y)) U)∈aeSpan V := by
  obtain ⟨N,w,c,hw,hc,he⟩ := E.exists_innerValueSpan i J l₀
  have heq : (fun y=>tagDifferential slow.rate p (E.innerTerm i J l₀ (oneConfig y)) U)=
      ∑ a : Fin N,(tagDifferential slow.rate p (c a) U) • (w a ∘ oneConfig) := by
    funext y
    rw [E.innerValueSpan_differential i J l₀ hc he p hU]
    simp
  rw [heq]
  refine (aeSpan V).sum_mem fun a _=>(aeSpan V).smul_mem _ ?_
  obtain ⟨l,Y,hY,hwEq⟩ := hw a
  rw [hwEq]
  exact h i l Y hY

end PairConeInitial
end MolecularGround
