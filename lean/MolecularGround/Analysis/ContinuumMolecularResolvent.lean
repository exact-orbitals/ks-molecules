module

public import MolecularGround.FormalSolutions
public import MolecularGround.Analysis.ContinuumBoundedResolvent

/-! # The resolvent of one electron at nonreal energies

The shifted inverse `B` of `h + c` is given by a weak equation. The lemmas here use this equation:
`B` is injective, the nonreal resolvent solves the shifted weak equation and maps into `H²`, and
it satisfies the threshold estimate if zero has no eigenvector.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

abbrev ContinuumL2 := Lp ℂ 2 (volume : Measure R3)

private theorem continuum_test_pair_integrable (η : R3 → ℝ) (hη : IsTest η) (f : ContinuumL2) :
    Integrable (fun y => η y • f y) :=
  ((Lp.memLp f).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    hη.smooth.continuous hη.compact

theorem continuum_test_pair_smul (η : R3 → ℝ) (hη : IsTest η)
    (v : ContinuumL2) (w : ℂ) :
    (∫ y, η y • (w • v : ContinuumL2) y) = w • (∫ y, η y • v y) := by
  calc
    _ = ∫ y, η y • (w • v y) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul w v] with y hy
      exact congrArg (η y • ·) hy
    _ = ∫ y, w • (η y • v y) := by simp_rw [smul_comm (η _) w]
    _ = _ := integral_smul _ _

theorem continuum_test_pair_add (η : R3 → ℝ) (hη : IsTest η)
    (f v : ContinuumL2) (w : ℂ) :
    (∫ y, η y • (f + w • v : ContinuumL2) y) =
      (∫ y, η y • f y) + w • (∫ y, η y • v y) := by
  calc
    _ = ∫ y, η y • (f y + (w • v : ContinuumL2) y) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f (w • v)] with y hy
      exact congrArg (η y • ·) hy
    _ = _ := by
      simp_rw [smul_add]
      rw [integral_add (continuum_test_pair_integrable η hη f)
        (continuum_test_pair_integrable η hη (w • v)), continuum_test_pair_smul η hη]

section ShiftedGraph

variable (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
variable (hgraph : ∀ f u : ContinuumL2, B f = u ↔ ∀ η : R3 → ℝ,
  IsTest η → (∫ y, (mol.oneElectron η y + c * η y) • u y) = ∫ y, η y • f y)

include hgraph

/-- The bounded physical inverse is injective, directly from its test equation. -/
theorem continuumShiftedInverse_injective : Function.Injective B := by
  intro f g hfg
  let x := f - g
  have hx : B x = 0 := by dsimp [x]; rw [map_sub, hfg, sub_self]
  have hsep : ∀ η : R3 → ℝ, IsTest η → (∫ y, η y • x y) = 0 := by
    intro η hη
    have h := (hgraph x 0).1 hx η hη
    have hzero : (∫ y, (mol.oneElectron η y + c * η y) • (0 : ContinuumL2) y) = 0 := by
      rw [← integral_zero R3 ℂ]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy
      simp [hy]
    exact h.symm.trans hzero
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp x).locallyIntegrable (by norm_num))
    (fun η hs hc => hsep η ⟨hs, hc⟩)
  have h0 : x = 0 := by
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hy hy'
    exact hy.trans hy'.symm
  exact sub_eq_zero.mp h0

omit hgraph in
theorem continuum_shifted_nonreal (z : ℂ) (hz : z.im ≠ 0) :
    ((c : ℂ) + z).im ≠ 0 := by simpa using hz

omit hgraph in
/-- The shifted expression for a test function is the sum of its two parts. That `h η` is in `L²` is
`IsTest.oneElectron_memLp mol 0`. -/
theorem continuumMolecular_shifted_test_split (u : ContinuumL2)
    (η : R3 → ℝ) (hη : IsTest η) (hTestL2 : MemLp (mol.oneElectron η) 2 volume) :
    (∫ y, (mol.oneElectron η y + c * η y) • u y) =
      (∫ y, mol.oneElectron η y • u y) + (c : ℂ) • (∫ y, η y • u y) := by
  have hi : Integrable (fun y => mol.oneElectron η y • u y) :=
    memLp_one_iff_integrable.mp (hTestL2.smul (Lp.memLp u))
  have hηi := continuum_test_pair_integrable η hη u
  simp_rw [add_smul, mul_smul]
  have hci : Integrable (fun y => c • η y • u y) := by
    simpa only [Complex.real_smul] using hηi.const_mul (c : ℂ)
  rw [integral_add hi hci, integral_smul]
  rfl

omit hgraph in
/-- The shifted no-zero formulation used to prove the physical threshold estimate is
a consequence of the unshifted weak zero-eigenvector exclusion. -/
theorem continuumMolecular_shifted_noZero
    (hNoZero : ∀ u : ContinuumL2, (∀ η : R3 → ℝ, IsTest η →
      ∫ y, mol.oneElectron η y • u y = 0) → u = 0)
    (hTestL2 : ∀ η : R3 → ℝ, IsTest η → MemLp (mol.oneElectron η) 2 volume) :
    ∀ u : ContinuumL2, (∀ η : R3 → ℝ, IsTest η →
      (∫ y, (mol.oneElectron η y+c*η y) • u y) =
        (c:ℂ) • (∫ y, η y • u y)) → u = 0 := by
  intro u hu
  apply hNoZero u
  intro η hη
  have h := hu η hη
  rw [continuumMolecular_shifted_test_split mol c u η hη (hTestL2 η hη)] at h
  simpa only [add_eq_right] using h

end ShiftedGraph

end MolecularGround
