module
public import MolecularGround.Analysis.LocalTagLinearity
public import MolecularGround.Analysis.PairFormalSource
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- A scalar coordinate of an outer tag term in the selected pair space. -/
def termCoordinate (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ)
    (X : Config m) (k : Fin (A.F j).size) : Config m → ℂ :=
  seriesTerm (tagExponent mol 2 D) (-(j:ℤ)) (fun l Y => (A.F j).factor l Y k)
    (l-Real.log ‖X‖)

lemma termAt_eq_sum_coordinates (A : PairConeInitial mol D L C) (j : ℕ)
    (l : ℝ) (X : Config m) (y : Config 2) :
    A.termAt j l X y = fun Y => ∑ k, A.termCoordinate j l X k Y * (A.F j).space k y := by
  funext Y
  simp only [termAt,termCoordinate,seriesTerm,LogCoefficient.value_eq,
    Finset.smul_sum,smul_mul_assoc]

lemma termCoordinate_smooth (A : PairConeInitial mol D L C)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j : ℕ) (l : ℝ) (X : Config m)
    (k : Fin (A.F j).size) : ContDiffOn ℝ ∞ (A.termCoordinate j l X k) C := by
  have hγ := isConeExponent_tagExponent mol 2 D hC hm
  let c := l-Real.log ‖X‖
  have h1 : ∀ Y∈C, ‖Y‖≠0 := fun Y hY => norm_ne_zero_iff.2 (hγ.cone.ne_zero Y hY)
  have h2 : ContDiffOn ℝ ∞ (fun Y : Config m => c+Real.log ‖Y‖) C :=
    contDiffOn_const.add hγ.cone.contDiffOn_log_norm
  have h3 : ContDiffOn ℝ ∞ (fun Y : Config m =>
      Real.exp (-(c*tagExponent mol 2 D Y))*‖Y‖^((-(j:ℤ):ℝ)-tagExponent mol 2 D Y)) C :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hγ.smooth).neg).mul
      (hγ.cone.contDiffOn_norm.rpow (contDiffOn_const.sub hγ.smooth) h1)
  have h4 : ContDiffOn ℝ ∞ (fun Y : Config m => ∑ p : Fin ((A.F j).logDegree+1),
      ((c+Real.log ‖Y‖)^(p:ℕ):ℝ) • (A.F j).coeff k p Y) C :=
    ContDiffOn.sum fun p _ => (h2.pow (p:ℕ)).smul ((A.regular j).smooth k p)
  have he : A.termCoordinate j l X k = (fun Y : Config m =>
    (Real.exp (-(c*tagExponent mol 2 D Y))*‖Y‖^(((-(j:ℤ)):ℝ)-tagExponent mol 2 D Y)) •
      ∑ p : Fin ((A.F j).logDegree+1), ((c+Real.log ‖Y‖)^(p:ℕ):ℝ) • (A.F j).coeff k p Y) := by
    funext Y
    simp only [termCoordinate,seriesTerm,LogCoefficient.factor,c,Int.cast_neg]
  rw [he]
  exact h3.smul h4

/-- Scalar multiplier of a basis function of a lower grade in the exact
evaluated first-expansion source. -/
def sourceMultiplier (A : PairConeInitial mol D L C) (j i : ℕ) (l : ℝ)
    (X : Config m) (k : Fin (A.F i).size) (y : Config 2) : ℂ :=
  (-(A.amplitude j l X)⁻¹) •
    (mol.tagMultipole (j-i-1) X (pos y) • A.termCoordinate i l X k X +
      tagDifferential D (j-i) (A.termCoordinate i l X k) X)

lemma sourceAt_eq_sum_multipliers (A : PairConeInitial mol D L C)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j : ℕ) (l : ℝ)
    {X : Config m} (hX : X∈C) (y : Config 2) :
    A.sourceAt j l X y = ∑ i∈Finset.range j, ∑ k,
      A.sourceMultiplier j i l X k y * (A.F i).space k y := by
  unfold sourceAt sourceMultiplier
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [A.termAt_eq_sum_coordinates,tagOperator_eq_differential,
    tagDifferential_sum_mul D _ _ hC.isOpen hX
      (fun k _ => A.termCoordinate_smooth hC hm i l X k)]
  simp only [Finset.smul_sum,smul_mul_assoc, ← Finset.sum_add_distrib,add_mul]

end PairConeInitial
end MolecularGround
