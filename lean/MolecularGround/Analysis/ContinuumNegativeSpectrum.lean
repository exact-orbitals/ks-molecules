module

public import MolecularGround.Analysis.ContinuumMolecularResolvent
public import MolecularGround.Analysis.ContinuumEnergyMeasure
public import MolecularGround.Statements.Shared

/-! # The spectral measure has no mass at negative energies off the levels

At a negative energy `b` that is not a level the reduced inverse gives a weak solution for every
source in `L²`. So `I - (b + c) B` is surjective, and by symmetry it is invertible. Hence the
spectral measure has no mass at negative energies except at the levels, which are countably many.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff InnerProductSpace CStarAlgebra

@[expose] public noncomputable section

namespace MolecularGround

section NegativeSpectrum

variable (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
variable (hgraph : ∀ f u : ContinuumL2, B f = u ↔ ∀ η : R3 → ℝ, IsTest η →
  (∫ y, (mol.oneElectron η y+c*η y) • u y) = ∫ y, η y • f y)
variable (hTestL2 : ∀ η : R3 → ℝ, IsTest η → MemLp (mol.oneElectron η) 2 volume)

include hgraph hTestL2

/-- Weak surjectivity of h−b implies surjectivity of the bounded denominator.
The reduced inverse gives this weak surjectivity at a non-level b<0. -/
theorem continuumRealDenominator_surjective_of_weak (b : ℝ)
    (hsol : ∀ f : ContinuumL2, ∃ v : ContinuumL2, ∀ η : R3 → ℝ, IsTest η →
      (∫ y, (mol.oneElectron η y-b*η y) • v y) = ∫ y, η y • f y) :
    Function.Surjective (continuumDenominator B ((b+c : ℝ) : ℂ)) := by
  intro f
  obtain ⟨v,hv⟩ := hsol f
  let u := f + ((b+c : ℝ) : ℂ) • v
  have hBv : B u = v := by
    apply (hgraph u v).2
    intro η hη
    have hneg := continuumMolecular_shifted_test_split mol (-b) v η hη (hTestL2 η hη)
    simp only [neg_mul, ← sub_eq_add_neg] at hneg
    rw [hv η hη] at hneg
    rw [continuumMolecular_shifted_test_split mol c v η hη (hTestL2 η hη)]
    change _ = ∫ y, η y • (f + ((b+c : ℝ) : ℂ) • v : ContinuumL2) y
    rw [continuum_test_pair_add η hη f v ((b+c : ℝ) : ℂ)]
    push_cast at *
    simp only [smul_eq_mul] at *
    linear_combination -hneg
  refine ⟨u, ?_⟩
  rw [continuumDenominator_apply, hBv]
  dsimp [u]
  abel

/-- The bounded spectral point corresponding to a weakly surjective energy is absent. -/
theorem continuumBoundedSpectrum_notMem_of_weak (hB : IsSelfAdjoint B) (b : ℝ) (hbc : b+c ≠ 0)
    (hsol : ∀ f : ContinuumL2, ∃ v : ContinuumL2, ∀ η : R3 → ℝ, IsTest η →
      (∫ y, (mol.oneElectron η y-b*η y) • v y) = ∫ y, η y • f y) :
    (b+c)⁻¹ ∉ spectrum ℝ B := by
  let w : ℝ := b+c
  let S := continuumDenominator B (w : ℂ)
  have hsurj : Function.Surjective S :=
    continuumRealDenominator_surjective_of_weak mol c B hgraph hTestL2 b hsol
  have hId : IsSelfAdjoint (ContinuousLinearMap.id ℂ ContinuumL2) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_id]
  have hwself : IsSelfAdjoint (w : ℂ) := by simp [IsSelfAdjoint, Complex.star_def]
  have hself : IsSelfAdjoint S := hId.sub (hwself.smul hB)
  have hinj : Function.Injective S := by
    intro x y hxy
    have hv : S (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    obtain ⟨u,hu⟩ := hsurj (x-y)
    have hi := S.adjoint_inner_right u (x-y)
    rw [hself.adjoint_eq, hv, inner_zero_right, hu] at hi
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm)
  have hbij : Function.Bijective S := ⟨hinj,hsurj⟩
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  let r := w⁻¹
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hbc
  have he : r • (1 : ContinuumL2 →L[ℂ] ContinuumL2) - B = (r : ℂ) • S := by
    apply ContinuousLinearMap.ext
    intro x
    change r • x - B x = (r : ℂ) • continuumDenominator B (w : ℂ) x
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), continuumDenominator_apply, smul_sub, smul_smul]
    have hrc : (r : ℂ) * (w : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hbc
    rw [hrc,one_smul]
    rfl
  change IsUnit (r • (1 : ContinuumL2 →L[ℂ] ContinuumL2) - B)
  rw [he, ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro x y h
    apply hinj
    have hh := congrArg (fun z : ContinuumL2 => (r : ℂ)⁻¹ • z) h
    simpa only [smul_apply, smul_smul, inv_mul_cancel₀ hr, one_smul] using hh
  · intro y
    obtain ⟨x,hx⟩ := hsurj ((r : ℂ)⁻¹ • y)
    refine ⟨x, ?_⟩
    rw [smul_apply, hx, smul_smul, mul_inv_cancel₀ hr, one_smul]

end NegativeSpectrum

/-- The physical negative levels, represented by the original one-electron
continuous eigenvectors. -/
def continuumNegativeLevels (mol : Molecule) : Set ℝ :=
  {b | b < 0 ∧ ∃ u, IsBoundState mol b u}

/-- There are finitely many levels below every negative number, so there are countably many. -/
theorem continuumNegativeLevels_countable (hLev : OneElectronLevels) (mol : Molecule) :
    (continuumNegativeLevels mol).Countable := by
  let A : ℕ → Set ℝ := fun n => {b | b ≤ -1/((n+1 : ℕ) : ℝ) ∧ ∃ u, IsBoundState mol b u}
  have hfin : ∀ n, (A n).Finite := by
    intro n
    have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    exact (hLev mol).1 (-1/((n+1 : ℕ) : ℝ)) (div_neg_of_neg_of_pos (by norm_num) hN)
  apply (Set.countable_iUnion fun n => (hfin n).countable).mono
  intro b hb
  have hb' : b < 0 ∧ ∃ u, IsBoundState mol b u := hb
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (-b))
  have hn' : 1/(-b) ≤ ((n+1 : ℕ) : ℝ) := by exact hn.le.trans (by push_cast; linarith)
  have hm := (div_le_iff₀ (neg_pos.mpr hb'.1)).1 hn'
  have hh : 1 / ((n+1 : ℕ) : ℝ) ≤ -b := (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hm)
  apply Set.mem_iUnion.2
  refine ⟨n, ?_⟩
  change b ≤ -1/((n+1 : ℕ) : ℝ) ∧ ∃ u, IsBoundState mol b u
  exact ⟨by simpa only [neg_neg, ← neg_div] using neg_le_neg hh, hb'.2⟩

/-- The spectral measure has no mass at negative energies off the levels, since the weak equation is
solvable at every negative energy that is not a level. -/
theorem continuumEnergyMeasure_negative_supported (mol : Molecule) (c : ℝ)
    (B : ContinuumL2 →L[ℂ] ContinuumL2) (hB : IsSelfAdjoint B)
    (hgraph : ∀ f u : ContinuumL2, B f = u ↔ ∀ η : R3 → ℝ, IsTest η →
      (∫ y, (mol.oneElectron η y+c*η y) • u y) = ∫ y, η y • f y)
    (hTestL2 : ∀ η : R3 → ℝ, IsTest η → MemLp (mol.oneElectron η) 2 volume)
    (hLev : OneElectronLevels)
    (hsol : ∀ b < 0, (¬ ∃ u, IsBoundState mol b u) →
      ∀ f : ContinuumL2, ∃ v : ContinuumL2, ∀ η : R3 → ℝ, IsTest η →
        (∫ y, (mol.oneElectron η y-b*η y) • v y) = ∫ y, η y • f y)
    (u : ContinuumL2) :
    continuumEnergyMeasure B hB c u (Iio 0 \ continuumNegativeLevels mol) = 0 := by
  have hcount := continuumNegativeLevels_countable hLev mol
  have hmeas : MeasurableSet (Iio 0 \ continuumNegativeLevels mol) :=
    measurableSet_Iio.diff hcount.measurableSet
  have hm : Measurable (fun x : ↑(spectrum ℝ B) => continuumEnergyMap c (x : ℝ)) :=
    (continuumEnergyMap_measurable c).comp continuous_subtype_val.measurable
  unfold continuumEnergyMeasure
  have hmap := Measure.map_apply (μ := continuumSpectralMeasure B hB u) hm hmeas
  refine hmap.trans ?_
  have hBInj := continuumShiftedInverse_injective mol c B hgraph
  have h0 : (continuumSpectralMeasure B hB u) {x : ↑(spectrum ℝ B) | (x : ℝ) = 0} = 0 := by
    apply continuumSpectralMeasure_no_atom B hB
    have hI : Function.Injective (B - (0 : ℝ) • ContinuousLinearMap.id ℂ ContinuumL2) := by
      simpa using hBInj
    exact hI
  apply measure_mono_null _ h0
  intro x hx
  change (x : ℝ) = 0
  by_contra! hne
  let b := continuumEnergyMap c (x : ℝ)
  have hb : b < 0 := hx.1
  have hnot : ¬ ∃ v, IsBoundState mol b v := fun h => hx.2 ⟨hb,h⟩
  have hbc : b+c = (x : ℝ)⁻¹ := by simp [b, continuumEnergyMap]
  have hbc' : b+c ≠ 0 := by rw [hbc]; exact inv_ne_zero hne
  have hs := continuumBoundedSpectrum_notMem_of_weak mol c B hgraph hTestL2 hB b hbc' (hsol b hb hnot)
  rw [hbc, inv_inv] at hs
  exact hs x.property

end MolecularGround
