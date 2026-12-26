module
public import MolecularGround.Analysis.PairNormalizedAngular
open Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {m q : ℕ} {C : Set (Config m)}

/-- Conjugating a higher tag operator by its exact logarithmic amplitude
separates the fixed multipole from a second-order angular derivative.
Only the p=2 term involves derivatives; the log amplitude derivatives
are affine in the Laurent index and the independent logarithm. -/
theorem tagOperator_geTwo_exp_conjugation (mol : Molecule) (D : ℝ) (p : ℕ)
    (hp : 2≤p) (y : Fin q → R3) (g : Config m → ℝ) (f : Config m → ℂ)
    (hC : IsOpen C) {X : Config m} (hX : X∈C)
    (hg : ContDiffOn ℝ ∞ g C) (hf : ContDiffOn ℝ ∞ f C) :
    (Real.exp (g X))⁻¹ • mol.tagOperator D p y (fun Y=>Real.exp (g Y) • f Y) X =
      mol.tagMultipole (p-1) X y • f X -
       if p=2 then (1/2:ℝ) • (Δ f X + ∑ a : Fin m×Fin 3,
          ((2*partialDeriv a g X) • partialDeriv a f X+
          (partialDeriv a (partialDeriv a g) X+(partialDeriv a g X)^2) • f X)) else 0 := by
  unfold Molecule.tagOperator
  simp only [if_neg (by omega : p≠1),add_zero]
  by_cases h : p=2
  · simp only [if_pos h,laplacian_exp_smul_normalized g f hC hX hg hf,smul_sub,smul_smul]
    rw [show (Real.exp (g X))⁻¹*(mol.tagMultipole (p-1) X y*Real.exp (g X))=mol.tagMultipole (p-1) X y by field_simp,
      show (Real.exp (g X))⁻¹*((1/2:ℝ)*Real.exp (g X))=1/2 by field_simp]
  · simp only [if_neg h,sub_zero,smul_smul]
    rw [show (Real.exp (g X))⁻¹*(mol.tagMultipole (p-1) X y*Real.exp (g X))=mol.tagMultipole (p-1) X y by field_simp]

/-- At a unit direction the exact seriesTerm higher tag operator is
conjugated by exp(-lγ), with no loss dependent on its Laurent index. -/
theorem tagOperator_geTwo_seriesTerm_unit (mol : Molecule) (D : ℝ) (p : ℕ)
    (hp : 2≤p) (y : Fin q → R3) {γ : Config m → ℝ} (hγ : IsConeExponent C γ)
    (j : ℤ) (l : ℝ) (b : ℝ → Config m → ℂ) {X : Config m}
    (hX : X∈C) (hXn : ‖X‖=1)
    (hb : ContDiffOn ℝ ∞ (fun Y=>b (l+Real.log ‖Y‖) Y) C) :
    let g := seriesLogAmplitude γ (j:ℝ) l
    let f := fun Y=>b (l+Real.log ‖Y‖) Y
    (Real.exp (-(l*γ X)))⁻¹ • mol.tagOperator D p y (seriesTerm γ j b l) X =
      mol.tagMultipole (p-1) X y • b l X -
       if p=2 then (1/2:ℝ) • (Δ f X + ∑ a : Fin m×Fin 3,
          ((2*partialDeriv a g X) • partialDeriv a f X+
          (partialDeriv a (partialDeriv a g) X+(partialDeriv a g X)^2) • b l X)) else 0 := by
  let g := seriesLogAmplitude γ (j:ℝ) l
  let f := fun Y=>b (l+Real.log ‖Y‖) Y
  have he : seriesTerm γ j b l =ᶠ[𝓝 X] fun Y=>Real.exp (g Y) • f Y := by
    filter_upwards [hγ.cone.isOpen.mem_nhds hX] with Y hY
    rw [show Real.exp (g Y)=Real.exp (-(l*γ Y))*‖Y‖^((j:ℝ)-γ Y) from
      seriesLogAmplitude_exp _ _ (hγ.cone.ne_zero Y hY)]
    rfl
  have h := tagOperator_geTwo_exp_conjugation mol D p hp y g f hγ.cone.isOpen hX
    (seriesLogAmplitude_smooth hγ _ _) hb
  rw [←tagOperator_congr he,show Real.exp (g X)=Real.exp (-(l*γ X)) by
    simp [g,seriesLogAmplitude,hXn],show f X=b l X by simp [f,hXn]] at h
  exact h

end MolecularGround

namespace MolecularGround
open scoped ContDiff Laplacian
variable {m q : ℕ} {C : Set (Config m)}
lemma tagOperator_geTwo_const_smul (mol : Molecule) (D : ℝ) (p : ℕ)
    (hp : 2≤p) (y : Fin q → R3) (c : ℝ) (f : Config m → ℂ)
    (hC : IsOpen C) {X : Config m} (hX : X∈C) (hf : ContDiffOn ℝ ∞ f C) :
    mol.tagOperator D p y (fun Y=>c • f Y) X = c • mol.tagOperator D p y f X := by
  have he : (fun Y=>c • f Y) = fun Y=>f Y*(c:ℂ) := by funext Y; simp [Complex.real_smul,mul_comm]
  unfold Molecule.tagOperator
  rw [he]
  simp only [if_neg (by omega : p≠1),add_zero]
  by_cases h : p=2
  · simp only [if_pos h,laplacian_mul_complex_const_on hC hX hf,Complex.real_smul]
    ring
  · simp only [if_neg h,sub_zero,Complex.real_smul]
    ring
end MolecularGround
