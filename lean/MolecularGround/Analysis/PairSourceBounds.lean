module
public import MolecularGround.Analysis.PairSourceMultipliers
public import MolecularGround.Analysis.PairPolynomialSource
public import MolecularGround.Analysis.SplitSourceFactors
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- A configuration norm is at most the sum of the two electron lengths. -/
lemma norm_config_pair_le (y : Config 2) : ‖y‖≤‖pos y 0‖+‖pos y 1‖ := by
  have h := sum_norm_pos_sq y
  rw [Fin.sum_univ_two] at h
  apply (sq_le_sq₀ (norm_nonneg y) (by positivity)).1
  rw [← h]
  nlinarith [mul_nonneg (norm_nonneg (pos y 0)) (norm_nonneg (pos y 1))]

/-- At a fixed regular outer position, the full pair multipole is continuous
and polynomially bounded in the pair. -/
lemma Molecule.fixed_tagMultipole_pair_bound (mol : Molecule) {m : ℕ} {C : Set (Config m)}
    (hC : IsDirectionCone C) {X : Config m} (hX : X∈C) (h : ℕ) :
    Continuous (fun y : Config 2 => (mol.tagMultipole h X (pos y):ℂ)) ∧
      ∃ K≥0, ∃ p : ℕ, ∀ y : Config 2,
        ‖(mol.tagMultipole h X (pos y):ℂ)‖ ≤ K*(1+‖pos y 0‖+‖pos y 1‖)^p := by
  by_cases hz : h=0
  · subst h
    have he : (fun y : Config 2 => (mol.tagMultipole 0 X (pos y):ℂ)) =
        (fun _ => (mol.tagMultipole 0 X (fun _ : Fin 2 => (0:R3)):ℂ)) := by
      funext y
      simp [Molecule.tagMultipole,multipole_zero]
    rw [he]
    let K := ‖(mol.tagMultipole 0 X (fun _ : Fin 2 => (0:R3)):ℂ)‖
    refine ⟨continuous_const,K,norm_nonneg _,0,fun y=>?_⟩
    change ‖(mol.tagMultipole 0 X (pos y):ℂ)‖ ≤ K*_
    have hh := congrFun he y
    rw [hh]
    simp [K]
  · obtain ⟨hc,K,hK,p,hP⟩ := (IsSplit.tagMultipole (q:=2) mol hC hz).fixed_polynomial_bound hX
    refine ⟨hc,K,hK,p,fun y => (hP y).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [norm_config_pair_le y]) p) hK

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

lemma sourceMultiplier_bound (A : PairConeInitial mol D L C) (hC : IsDirectionCone C)
    (j i : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) (a : Fin (A.F i).size) :
    Continuous (A.sourceMultiplier j i l X a) ∧ ∃ K≥0, ∃ p : ℕ, ∀ y : Config 2,
      ‖A.sourceMultiplier j i l X a y‖≤K*(1+‖pos y 0‖+‖pos y 1‖)^p := by
  obtain ⟨hc,K,hK,p,hP⟩ := mol.fixed_tagMultipole_pair_bound hC hX (j-i-1)
  let c : ℂ := (-(A.amplitude j l X)⁻¹ : ℝ)
  let b := A.termCoordinate i l X a X
  let g := tagDifferential D (j-i) (A.termCoordinate i l X a) X
  have he : A.sourceMultiplier j i l X a = fun y =>
      c*((mol.tagMultipole (j-i-1) X (pos y):ℂ)*b+g) := by
    funext y
    simp [sourceMultiplier,c,b,g,Complex.real_smul]
    ring
  rw [he]
  refine ⟨((hc.mul_const b).add continuous_const).const_mul c,
    ‖c‖*(K*‖b‖+‖g‖),by positivity,p,fun y => ?_⟩
  let P := (1+‖pos y 0‖+‖pos y 1‖)^p
  have hP' : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ (by linarith [norm_nonneg (pos y 0),norm_nonneg (pos y 1)])
  rw [norm_mul,mul_assoc ‖c‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
  calc
    _ ≤ ‖(mol.tagMultipole (j-i-1) X (pos y):ℂ) * b‖+‖g‖ := norm_add_le _ _
    _ ≤ K*P*‖b‖+‖g‖*P := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hP y) (norm_nonneg _)) (le_mul_of_one_le_right (norm_nonneg _) hP')
    _ = (K*‖b‖+‖g‖)*P := by ring

/-- Every exact evaluated first-expansion source is a finite polynomial
combination of lower basis functions. -/
def sourceAt_isPolynomial (A : PairConeInitial mol D L C) (hC : IsDirectionCone C)
    (hm : 1 ≤ m) (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) :
    ExteriorWeight.IsPolynomialPairSource
      (Finset.univ : Finset (Σ i : Fin j, Fin (A.F i).size))
      (fun a => (A.F a.1).space a.2) (A.sourceAt j l X) := by
  refine ⟨fun a => A.sourceMultiplier j a.1 l X a.2,
    fun a _ => (A.sourceMultiplier_bound hC j a.1 l hX a.2).1.aestronglyMeasurable,
    fun a _ => (A.sourceMultiplier_bound hC j a.1 l hX a.2).2,ae_of_all _ fun y => ?_⟩
  rw [A.sourceAt_eq_sum_multipliers hC hm j l hX]
  change _ = ∑ a : (Σ i : Fin j, Fin (A.F i).size), A.sourceMultiplier j a.1 l X a.2 y * (A.F a.1).space a.2 y
  rw [Fintype.sum_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ a : Fin (A.F i).size,
    A.sourceMultiplier j i l X a y * (A.F i).space a y)]

end PairConeInitial
end MolecularGround
