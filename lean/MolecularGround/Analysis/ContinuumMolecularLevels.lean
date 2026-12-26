module

public import MolecularGround.Analysis.ContinuumMolecularResolvent
public import MolecularGround.Statements.OneElectron

/-! # Levels and eigenspaces of the bounded inverse

A number below zero is a level of one electron if and only if the shifted inverse has the
corresponding eigenvalue. The two eigenspaces have the same elements, as continuous functions and
as elements of `L²`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section LevelGraph

variable (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
variable (hgraph : ∀ f u : ContinuumL2, B f = u ↔ ∀ η : R3 → ℝ,
  IsTest η → (∫ y, (mol.oneElectron η y + c * η y) • u y) = ∫ y, η y • f y)
variable (hTestL2 : ∀ η : R3 → ℝ, IsTest η → MemLp (mol.oneElectron η) 2 volume)

private theorem continuum_level_test_pair_smul (η : R3 → ℝ) (v : ContinuumL2) (w : ℂ) :
    (∫ y, η y • (w • v : ContinuumL2) y) = w • (∫ y, η y • v y) := by
  calc
    _ = ∫ y, η y • (w • v y) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul w v] with y hy
      exact congrArg (η y • ·) hy
    _ = ∫ y, w • (η y • v y) := by simp_rw [smul_comm (η _) w]
    _ = _ := integral_smul _ _

include hgraph hTestL2

/-- A continuous level vector obeys the exact shifted-inverse eigenvector relation,
before any division by the energy. -/
theorem continuumBoundState_shifted_inverse (b : ℝ) {u : R3 → ℂ}
    (hu : IsBoundState mol b u) :
    B (((b+c : ℝ) : ℂ) • hu.memLp.toLp u) = hu.memLp.toLp u := by
  let U := hu.memLp.toLp u
  change B (((b+c : ℝ) : ℂ) • U) = U
  apply (hgraph _ _).2
  intro η hη
  have hweak : ∫ y, (mol.oneElectron η y - b * η y) • U y = 0 := by
    calc
      _ = ∫ y, (mol.oneElectron η y - b * η y) • u y := by
        apply integral_congr_ae
        filter_upwards [hu.memLp.coeFn_toLp] with y hy
        exact congrArg ((mol.oneElectron η y-b*η y) • ·) hy
      _ = _ := hu.equation η hη
  have hneg := continuumMolecular_shifted_test_split mol (-b) U η hη (hTestL2 η hη)
  simp only [neg_mul, ← sub_eq_add_neg] at hneg
  rw [hweak] at hneg
  have hsplit := continuumMolecular_shifted_test_split mol c U η hη (hTestL2 η hη)
  rw [continuum_level_test_pair_smul η U ((b+c : ℝ) : ℂ), hsplit]
  push_cast at *
  simp only [smul_eq_mul] at *
  linear_combination -hneg

/-- A nonzero physical level cannot have zero shifted eigenvalue. -/
theorem continuumBoundState_shift_nonzero (b : ℝ) {u : R3 → ℂ} (hu : IsBoundState mol b u) :
    b+c ≠ 0 := by
  intro h
  have hB := continuumBoundState_shifted_inverse mol c B hgraph hTestL2 b hu
  rw [h, Complex.ofReal_zero, zero_smul, map_zero] at hB
  have hzero : u = 0 := by
    have ha : u =ᵐ[volume] (0 : R3 → ℂ) := by
      filter_upwards [hu.memLp.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy hy'
      rw [← hB] at hy
      exact hy.symm.trans hy'
    exact (hu.continuous.ae_eq_iff_eq volume continuous_const).mp ha
  exact hu.ne_zero hzero

/-- A bound state is an eigenvector of the bounded inverse. -/
theorem continuumBoundState_inverse_eigenvector (b : ℝ) {u : R3 → ℂ}
    (hu : IsBoundState mol b u) :
    B (hu.memLp.toLp u) = ((b+c : ℝ) : ℂ)⁻¹ • hu.memLp.toLp u := by
  let U := hu.memLp.toLp u
  change B U = ((b+c : ℝ) : ℂ)⁻¹ • U
  have hbc := continuumBoundState_shift_nonzero mol c B hgraph hTestL2 b hu
  have hbc' : ((b+c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbc
  have hB := continuumBoundState_shifted_inverse mol c B hgraph hTestL2 b hu
  calc
    _ = B (((b+c : ℝ) : ℂ)⁻¹ • (((b+c : ℝ) : ℂ) • U)) := by
      rw [smul_smul, inv_mul_cancel₀ hbc', one_smul]
    _ = _ := by rw [map_smul, hB]

/-- An eigenvector of the bounded inverse with a nonzero shifted energy has a continuous
representative that is a bound state. -/
theorem continuumBoundedInverse_level_iff (b : ℝ) (hbc : b+c ≠ 0)
    (hCont : ∀ f : ContinuumL2, ∃ u : R3 → ℂ, Continuous u ∧
      u =ᵐ[volume] (B f : R3 → ℂ))
    (U : ContinuumL2) :
    B U = ((b+c : ℝ) : ℂ)⁻¹ • U ↔
      ∃ u : R3 → ℂ, IsInLevel mol b u ∧ (U : R3 → ℂ) =ᵐ[volume] u := by
  constructor
  · intro hB
    have hbc' : ((b+c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbc
    have hweighted : B (((b+c : ℝ) : ℂ) • U) = U := by
      rw [map_smul, hB, smul_smul, mul_inv_cancel₀ hbc', one_smul]
    obtain ⟨u,hcont,hae⟩ := hCont (((b+c : ℝ) : ℂ) • U)
    rw [hweighted] at hae
    have hmem : MemLp u 2 volume := (Lp.memLp U).ae_eq hae.symm
    refine ⟨u, ?_, hae.symm⟩
    by_cases hzero : u = 0
    · exact Or.inl hzero
    refine Or.inr ⟨hzero,hcont,hmem,?_⟩
    intro η hη
    have hshift := (hgraph _ _).1 hweighted η hη
    rw [continuumMolecular_shifted_test_split mol c U η hη (hTestL2 η hη),
      continuum_level_test_pair_smul] at hshift
    have hneg := continuumMolecular_shifted_test_split mol (-b) U η hη (hTestL2 η hη)
    simp only [neg_mul, ← sub_eq_add_neg] at hneg
    have hzero' : ∫ y, (mol.oneElectron η y - b*η y) • U y = 0 := by
      push_cast at *
      simp only [smul_eq_mul] at *
      linear_combination hneg + hshift
    calc
      _ = ∫ y, (mol.oneElectron η y - b*η y) • U y := by
        apply integral_congr_ae
        exact hae.mono fun y hy => congrArg ((mol.oneElectron η y-b*η y) • ·) hy
      _ = _ := hzero'
  · rintro ⟨u,hu,hae⟩
    rcases hu with hzero | hBound
    · rw [hzero] at hae
      have hU : U = 0 := by
        apply Lp.ext
        filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy hy'
        exact hy.trans hy'.symm
      simp [hU]
    have hU : U = hBound.memLp.toLp u := by
      apply Lp.ext
      exact hae.trans hBound.memLp.coeFn_toLp.symm
    rw [hU]
    exact continuumBoundState_inverse_eigenvector mol c B hgraph hTestL2 b hBound

end LevelGraph

end MolecularGround
