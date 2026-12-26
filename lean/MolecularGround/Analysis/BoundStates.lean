module

public import MolecularGround.Analysis.H2Continuity
public import MolecularGround.Analysis.ReducedOperator

/-!
# Eigenfunctions of one electron as vectors in `L²`

Let `B = (h + c)⁻¹` and `κ = c + L`. The eigenfunctions of `h` at the level `L` are the nonzero
vectors `v` of `L²` with `v = κ B v`, each in its continuous representative.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {c L : ℝ}
  {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}

/-- `B v` solves `(h - L) u = v - κ B v` in the weak sense. -/
lemma IsShiftedInverse.weak_equation (hB : IsShiftedInverse mol c B) (L : ℝ)
    (v : Lp ℂ 2 (volume : Measure R3)) {η : R3 → ℝ} (hη : IsTest η) :
    ∫ y, (mol.oneElectron η y - L * η y) • B v y = ∫ y, η y • (v y - (c + L) • B v y) := by
  have h1 := (hB.eq_iff v (B v)).1 rfl η hη
  have i1 := L2Limit.integrable_smul (hη.memLp_oneElectron mol c) (Lp.memLp (B v))
  have i2 := L2Limit.integrable_smul hη.memLp ((Lp.memLp (B v)).const_smul (c + L))
  have i3 := L2Limit.integrable_smul hη.memLp (Lp.memLp v)
  simp only [Pi.smul_apply] at i2
  simp only [smul_sub]
  rw [integral_sub i3 i2, ← h1, ← integral_sub i1 i2]
  exact integral_congr_ae (ae_of_all _ fun y => by module)

/-- An eigenfunction is a fixed vector of `κ B`. -/
lemma IsBoundState.eq_smul {u : R3 → ℂ} (hu : IsBoundState mol L u)
    (hB : IsShiftedInverse mol c B) :
    hu.memLp.toLp = ((c + L : ℝ) : ℂ) • B hu.memLp.toLp := by
  rw [← map_smul]
  refine ((hB.eq_iff _ _).2 fun η hη => ?_).symm
  have h1 := hu.memLp.coeFn_toLp
  have h2 := Lp.coeFn_smul ((c + L : ℝ) : ℂ) hu.memLp.toLp
  have i1 := L2Limit.integrable_smul (hη.memLp_oneElectron mol c) hu.memLp
  have i2 := L2Limit.integrable_smul hη.memLp (hu.memLp.const_smul (c + L))
  simp only [Pi.smul_apply] at i2
  have h3 : ∫ y, (mol.oneElectron η y + c * η y) • u y = ∫ y, η y • (c + L) • u y := by
    rw [← sub_eq_zero, ← integral_sub i1 i2, ← hu.equation η hη]
    exact integral_congr_ae (ae_of_all _ fun y => by module)
  refine (integral_congr_ae (h1.mono fun y hy => ?_)).trans (h3.trans (integral_congr_ae ?_))
  · simp only [hy]
  · filter_upwards [h1, h2] with y h4 h5
    rw [h5, Pi.smul_apply, h4, Complex.coe_smul]

/-- A nonzero fixed vector of `κ B` is an eigenfunction. -/
lemma IsShiftedInverse.exists_isBoundState (hB : IsShiftedInverse mol c B)
    {v : Lp ℂ 2 (volume : Measure R3)} (h0 : v ≠ 0) (hv : v = ((c + L : ℝ) : ℂ) • B v) :
    ∃ u, IsBoundState mol L u ∧ u =ᵐ[volume] v := by
  obtain ⟨g, l, hg, -⟩ := hB.exists_hasH2Laplacian v
  obtain ⟨w, hwc, hw⟩ := hg.exists_continuous_representative
  have h1 : (fun y => (c + L) • w y) =ᵐ[volume] v := by
    have h2 := Lp.coeFn_smul ((c + L : ℝ) : ℂ) (B v)
    rw [← hv] at h2
    filter_upwards [h2, hw] with y h3 h4
    rw [h3, Pi.smul_apply, h4, Complex.coe_smul]
  refine ⟨fun y => (c + L) • w y, ⟨fun h => h0 (Lp.ext ?_), by fun_prop,
    (memLp_congr_ae h1).2 (Lp.memLp v), fun η hη => ?_⟩, h1⟩
  · filter_upwards [h1, Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y h2 h3
    rw [← h2, h3, congrFun h y]
  · have h2 := hB.weak_equation L v hη
    have h3 : ∫ y, η y • (v y - (c + L) • B v y) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1, hw] with y h4 h5
      rw [← h4, h5, sub_self, smul_zero, Pi.zero_apply]
    rw [← smul_zero (c + L), ← h2.trans h3, ← integral_smul]
    refine integral_congr_ae (hw.mono fun y hy => ?_)
    simp only [hy]
    rw [smul_comm]

end MolecularGround
