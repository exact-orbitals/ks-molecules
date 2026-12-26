module

public import MolecularGround.Analysis.ShiftedInverse
public import MolecularGround.Analysis.H2Continuity
public import MolecularGround.Analysis.ContinuumLevelProjection
public import MolecularGround.Analysis.ContinuumNegativeSpectrum
public import MolecularGround.Analysis.ContinuumAggregateMeasure
public import MolecularGround.Analysis.ContinuumTransformAnalytic

/-! The shifted inverse, the reduced inverse and the levels of one electron as statements about
the spectral measure at negative energies. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

theorem continuum_oneElectron_test_memLp (mol : Molecule) (η : R3 → ℝ) (hη : IsTest η) :
    MemLp (mol.oneElectron η) 2 volume := by
  simpa using hη.memLp_oneElectron mol 0

theorem continuum_inverse_continuous (mol : Molecule) (c : ℝ)
    (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B) (f : ContinuumL2) :
    ∃ u : R3 → ℂ, Continuous u ∧ u =ᵐ[volume] (B f : R3 → ℂ) := by
  obtain ⟨g,hg⟩ := hB.exists_isFormSolution f
  have h := hg.hasH2Laplacian (Lp.memLp f)
  obtain ⟨u,hu,hueq⟩ := h.exists_continuous_representative
  exact ⟨u,hu,hueq⟩

theorem continuum_reduced_surjective (hReduced : ReducedInverse) (mol : Molecule)
    (b : ℝ) (hb : b < 0) (hn : ¬ ∃ u, IsBoundState mol b u) (f : ContinuumL2) :
    ∃ v : ContinuumL2, ∀ η : R3 → ℝ, IsTest η →
      (∫ y, (mol.oneElectron η y-b*η y) • v y) = ∫ y, η y • f y := by
  have ht : (0:ℝ) < Real.sqrt (-2 * b) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨C,hC⟩ := hReduced mol b 0 hb le_rfl ht
  have hf : MemLp (fun y : R3 => Real.exp (0 * ‖y‖) • f y) 2 volume := by
    simpa using Lp.memLp f
  obtain ⟨v,hvc,hv,heq,_,_,_⟩ := hC f hf (fun u hu => False.elim (hn ⟨u,hu⟩))
  have hvL : MemLp v 2 volume := by simpa using hv.1
  refine ⟨hvL.toLp v, fun η hη => ?_⟩
  rw [← heq η hη]
  apply integral_congr_ae
  filter_upwards [hvL.coeFn_toLp] with y hy
  rw [hy]

theorem continuum_atom_cancellation (mol : Molecule) (c : ℝ)
    (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsShiftedInverse mol c B)
    {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ,
      (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0) :
    ∀ b < 0, continuumPairing (fun i => (hg i).toLp (g i))
      (fun i => (hf i).toLp (f i)) (continuumAtomProjection B (b+c)⁻¹) = 0 :=
  continuumMolecularAtomProjection_aggregate_zero mol c B hB.eq_iff
    (continuum_oneElectron_test_memLp mol) (continuum_inverse_continuous mol c B hB)
    g f hg hf hzero

theorem continuum_negative_supported (hReduced : ReducedInverse) (hLev : OneElectronLevels)
    (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
    (hB : IsShiftedInverse mol c B) (u : ContinuumL2) :
    continuumEnergyMeasure B hB.isPositive.isSelfAdjoint c u
      (Iio 0 \ continuumNegativeLevels mol) = 0 :=
  continuumEnergyMeasure_negative_supported mol c B hB.isPositive.isSelfAdjoint hB.eq_iff
    (continuum_oneElectron_test_memLp mol) hLev (continuum_reduced_surjective hReduced mol) u

/-- If the finite sums over the levels vanish, the sum of the spectral measures has no mass at
negative energies. -/
theorem continuum_negative_sum_eq_zero (hReduced : ReducedInverse) (hLev : OneElectronLevels)
    (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
    (hB : IsShiftedInverse mol c B)
    {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ,
      (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0) :
    let G := fun i => (hg i).toLp (g i)
    let F := fun i => (hf i).toLp (f i)
    let hS := hB.isPositive.isSelfAdjoint
    (∑ i, continuumEnergyMeasure B hS c (G i + F i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hS c (G i - F i)).restrict (Iio 0) ∧
    (∑ i, continuumEnergyMeasure B hS c (G i + Complex.I • F i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hS c (G i - Complex.I • F i)).restrict (Iio 0) := by
  apply continuum_energy_measure_aggregate_cancel _ _ _ _ _ (continuumNegativeLevels mol)
    (continuumNegativeLevels_countable hLev mol)
  · exact fun _ h => h.1
  · exact continuum_negative_supported hReduced hLev mol c B hB
  · exact continuum_atom_cancellation mol c B hB g f hg hf hzero

end MolecularGround
