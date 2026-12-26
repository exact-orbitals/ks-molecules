module

public import MolecularGround.Analysis.ContinuumMolecularLevels
public import MolecularGround.Analysis.ContinuumAtomProjection
public import MolecularGround.Analysis.ContinuumFiniteSums

/-! # The projection onto an eigenspace of the bounded inverse is the level part

The projection onto a level in the sense of `IsLevelPart` is the projection onto the eigenspace
of the shifted inverse, by the continuous representatives of its range.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section LevelProjection

variable (mol : Molecule) (c : ℝ) (B : ContinuumL2 →L[ℂ] ContinuumL2)
variable (hgraph : ∀ f u : ContinuumL2, B f = u ↔ ∀ η : R3 → ℝ, IsTest η →
  (∫ y, (mol.oneElectron η y+c*η y) • u y) = ∫ y, η y • f y)
variable (hTestL2 : ∀ η : R3 → ℝ, IsTest η → MemLp (mol.oneElectron η) 2 volume)
variable (hCont : ∀ f : ContinuumL2, ∃ u : R3 → ℂ, Continuous u ∧
  u =ᵐ[volume] (B f : R3 → ℂ))

include hgraph hTestL2 hCont

/-- The exact bounded-inverse atom projection has its continuous representative satisfying
the original IsLevelPart predicate. -/
theorem continuumMolecularAtomProjection_levelPart (b : ℝ)
    {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ∃ v : R3 → ℂ, IsLevelPart mol b f v ∧
      (continuumAtomProjection B (b+c)⁻¹ (hf.toLp f) : R3 → ℂ) =ᵐ[volume] v := by
  by_cases hbc : b+c = 0
  · have hInj : Function.Injective (B - (0 : ℝ) • ContinuousLinearMap.id ℂ ContinuumL2) := by
      simpa using continuumShiftedInverse_injective mol c B hgraph
    have hP := continuumAtomProjection_zero_of_injective B 0 hInj (hf.toLp f)
    refine ⟨0, ⟨Or.inl rfl, ?_⟩, ?_⟩
    · intro u hu
      exact False.elim (continuumBoundState_shift_nonzero mol c B hgraph hTestL2 b hu hbc)
    · rw [hbc, inv_zero, hP]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure R3)
  · let r := (b+c)⁻¹
    let F := hf.toLp f
    let V := continuumAtomProjection B r F
    have hVm : (B - r • ContinuousLinearMap.id ℂ ContinuumL2) V = 0 :=
      continuumAtomProjection_mem B r F
    have hVe : B V = ((b+c : ℝ) : ℂ)⁻¹ • V := by
      change B V - r • V = 0 at hVm
      have h := sub_eq_zero.mp hVm
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      simpa [r] using h
    obtain ⟨v,hv,hvRep⟩ := (continuumBoundedInverse_level_iff mol c B hgraph hTestL2 b hbc hCont V).1 hVe
    refine ⟨v, ⟨hv, ?_⟩, hvRep⟩
    intro u hu
    have hUe := continuumBoundState_inverse_eigenvector mol c B hgraph hTestL2 b hu
    let U := hu.memLp.toLp u
    let K := (B-r • ContinuousLinearMap.id ℂ ContinuumL2).toLinearMap.ker
    have hUK : U ∈ K := by
      change B U - r • U = 0
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      change B U - (r:ℂ) • U = 0
      simpa [U,r] using sub_eq_zero.2 hUe
    have horth : F - V ∈ Kᗮ := continuumAtomProjection_sub_mem_orthogonal B r F
    have h := Submodule.inner_right_of_mem_orthogonal hUK horth
    rw [L2.inner_def] at h
    calc
      _ = ∫ y, inner ℂ (U y) ((F-V : ContinuumL2) y) := by
        apply integral_congr_ae
        filter_upwards [hu.memLp.coeFn_toLp,hf.coeFn_toLp,hvRep,Lp.coeFn_sub F V]
          with y hyu hyf hyv hyd
        change inner ℂ (u y) (f y - v y) = inner ℂ (U y) ((F-V : ContinuumL2) y)
        change U y = u y at hyu
        change F y = f y at hyf
        change V y = v y at hyv
        change (F-V : ContinuumL2) y = F y - V y at hyd
        rw [hyu,hyd,hyf,hyv]
      _ = 0 := h

/-- If the finite sums over the levels vanish, so do the finite sums of the pairings with the
spectral projections of the bounded inverse. -/
theorem continuumMolecularAtomProjection_aggregate_zero {M : ℕ} (g f : Fin M → R3 → ℂ)
    (hg : ∀ i, MemLp (g i) 2 volume) (hf : ∀ i, MemLp (f i) 2 volume)
    (hzero : ∀ b < 0, ∀ v : Fin M → R3 → ℂ,
      (∀ i, IsLevelPart mol b (f i) (v i)) →
      ∑ i, ∫ y, inner ℂ (g i y) (v i y) = 0) :
    ∀ b < 0, continuumPairing (fun i => (hg i).toLp (g i))
      (fun i => (hf i).toLp (f i)) (continuumAtomProjection B (b+c)⁻¹) = 0 := by
  apply continuum_level_cancellation_toLp mol g f hg hf hzero
  intro b hb i
  exact continuumMolecularAtomProjection_levelPart mol c B hgraph hTestL2 hCont b (hf i)

end LevelProjection

end MolecularGround
