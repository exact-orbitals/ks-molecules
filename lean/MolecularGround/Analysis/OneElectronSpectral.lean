module

public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.ShiftedInverse
public import MolecularGround.Statements.OneElectron
public import MolecularGround.Statements.Shared

/-!
# The space of a level and its projection

The continuous eigenfunctions of one energy form a space of finite dimension. The projection of a
function in `L²` to this space has one continuous representative.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- For a test function `η` the function `(h - b) η` is in `L²`. -/
lemma IsTest.oneElectron_memLp {η : R3 → ℝ} (hη : IsTest η) (mol : Molecule) (b : ℝ) :
    MemLp (fun y => mol.oneElectron η y - b * η y) 2 volume := by
  simpa only [neg_mul,sub_eq_add_neg] using hη.memLp_oneElectron mol (-b)

namespace IsInLevel

variable {mol : Molecule} {b : ℝ} {u v : R3 → ℂ}

lemma continuous (h : IsInLevel mol b u) : Continuous u := by
  rcases h with rfl | h
  · exact continuous_const
  · exact h.continuous

lemma memLp (h : IsInLevel mol b u) : MemLp u 2 volume := by
  rcases h with rfl | h
  · exact MemLp.zero
  · exact h.memLp

lemma equation (h : IsInLevel mol b u) (η : R3 → ℝ) (hη : IsTest η) :
    ∫ y, (mol.oneElectron η y - b * η y) • u y = 0 := by
  rcases h with rfl | h
  · simp
  · exact h.equation η hη

lemma add (hu : IsInLevel mol b u) (hv : IsInLevel mol b v) : IsInLevel mol b (u + v) := by
  by_cases hz : u + v = 0
  · exact Or.inl hz
  · refine Or.inr ⟨hz, hu.continuous.add hv.continuous, hu.memLp.add hv.memLp, ?_⟩
    intro η hη
    simp only [Pi.add_apply, smul_add]
    have i1 : Integrable (fun y => (mol.oneElectron η y - b * η y) • u y) :=
      memLp_one_iff_integrable.mp ((hη.oneElectron_memLp mol b).smul hu.memLp)
    have i2 : Integrable (fun y => (mol.oneElectron η y - b * η y) • v y) :=
      memLp_one_iff_integrable.mp ((hη.oneElectron_memLp mol b).smul hv.memLp)
    rw [integral_add i1 i2,
      hu.equation η hη, hv.equation η hη, add_zero]

lemma smul (hu : IsInLevel mol b u) (c : ℂ) : IsInLevel mol b (c • u) := by
  by_cases hz : c • u = 0
  · exact Or.inl hz
  · refine Or.inr ⟨hz, continuous_const.smul hu.continuous, hu.memLp.const_smul c, ?_⟩
    intro η hη
    simp only [Pi.smul_apply, smul_comm _ c, integral_smul, hu.equation η hη, smul_zero]

end IsInLevel

/-- The space of the continuous eigenfunctions with the energy `b`. -/
def levelFunctions (mol : Molecule) (b : ℝ) : Submodule ℂ (R3 → ℂ) where
  carrier := {u | IsInLevel mol b u}
  zero_mem' := Or.inl rfl
  add_mem' := IsInLevel.add
  smul_mem' c _ h := h.smul c

lemma mem_levelFunctions {mol : Molecule} {b : ℝ} {u : R3 → ℂ} :
    u ∈ levelFunctions mol b ↔ IsInLevel mol b u := Iff.rfl

/-- The map of this space into `L²`. -/
def levelToLp (mol : Molecule) (b : ℝ) :
    levelFunctions mol b →ₗ[ℂ] Lp ℂ 2 (volume : Measure R3) where
  toFun u := u.property.memLp.toLp u.val
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

/-- The image of this space in `L²`. -/
def levelSubspace (mol : Molecule) (b : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure R3)) :=
  LinearMap.range (levelToLp mol b)

lemma levelFunctions_finiteDimensional (hLevels : OneElectronLevels) (mol : Molecule)
    {b : ℝ} (hb : b < 0) : FiniteDimensional ℂ (levelFunctions mol b) := by
  obtain ⟨N, e, he⟩ := (hLevels mol).2.1 b hb
  let K : Submodule ℂ (R3 → ℂ) := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  apply Submodule.finiteDimensional_of_le (S₂ := K)
  intro u hu
  change IsInLevel mol b u at hu
  rcases hu with rfl | hu
  · exact K.zero_mem
  · obtain ⟨c, hc⟩ := he u hu
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).2
    refine ⟨c, ?_⟩
    ext y
    simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma levelSubspace_finiteDimensional (hLevels : OneElectronLevels) (mol : Molecule)
    {b : ℝ} (hb : b < 0) : FiniteDimensional ℂ (levelSubspace mol b) := by
  have := levelFunctions_finiteDimensional hLevels mol hb
  exact LinearMap.finiteDimensional_range (levelToLp mol b)

lemma levelToLp_injective (mol : Molecule) (b : ℝ) :
    Function.Injective (levelToLp mol b) := by
  intro u v h
  apply Subtype.ext
  exact (u.property.continuous.ae_eq_iff_eq volume v.property.continuous).mp
    ((MemLp.toLp_eq_toLp_iff u.property.memLp v.property.memLp).mp h)

/-- The projection of a function in `L²` to a level has exactly one continuous representative. -/
theorem exists_unique_levelPart_of_levels (hLevels : OneElectronLevels)
    (mol : Molecule) {b : ℝ} (hb : b < 0) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ∃! v, IsLevelPart mol b f v := by
  let K := levelSubspace mol b
  have : FiniteDimensional ℂ K := levelSubspace_finiteDimensional hLevels mol hb
  have hpart : ∀ v : levelFunctions mol b,
      IsLevelPart mol b f v ↔ hf.toLp f - levelToLp mol b v ∈ Kᗮ := fun v => by
    have hin : ∀ u : levelFunctions mol b, ⟪levelToLp mol b u, hf.toLp f - levelToLp mol b v⟫_ℂ =
        ∫ y, ⟪u.1 y, f y - v.1 y⟫_ℂ := fun u =>
      (congrArg _ (MemLp.toLp_sub hf v.2.memLp).symm).trans
        (inner_eq_integral_of_ae u.2.memLp.coeFn_toLp (hf.sub v.2.memLp).coeFn_toLp)
    rw [Submodule.mem_orthogonal]
    refine ⟨?_, fun h => ⟨v.2, fun u hu => (hin ⟨u, .inr hu⟩).symm.trans (h _ ⟨_, rfl⟩)⟩⟩
    rintro h _ ⟨u, rfl⟩
    rw [hin]
    rcases u.2 with h0 | hu
    · simp [h0]
    · exact h.2 _ hu
  obtain ⟨v, hv⟩ := K.starProjection_apply_mem (hf.toLp f)
  refine ⟨v, (hpart v).2 (hv ▸ Submodule.sub_starProjection_mem_orthogonal _), fun w hw => ?_⟩
  have h1 := Submodule.eq_starProjection_of_mem_orthogonal (K := K) ⟨⟨w, hw.1⟩, rfl⟩
    ((hpart ⟨w, hw.1⟩).1 hw)
  exact congrArg Subtype.val (levelToLp_injective mol b (hv.trans h1)).symm

end MolecularGround
