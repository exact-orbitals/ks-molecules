module

public import MolecularGround.Fractional.Fock

/-!
# The noninteracting sector form

The smooth antisymmetric spin core carries the sum of the coordinate
kinetic and shifted one-body forms. Sector values use closure in the
spin-summed (L²) space. Semiboundedness and uniqueness of this closure
are obligations for the extension from the one-body closable class.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

@[simp] theorem noninteractingSectorCore_vacuum (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins 0 → Config 0 → ℂ) : noninteractingSectorCore v shift ψ = 0 := by
  simp [noninteractingSectorCore]

theorem hasClosedNoninteractingSectorValue_vacuum {v : R3 → ℝ} {shift E : ℝ}
    {ψ : Spins 0 → Config 0 → ℂ} (h : HasClosedNoninteractingSectorValue v shift ψ E) :
    E = 0 := by
  obtain ⟨u, -, -, -, hE⟩ := h
  exact tendsto_nhds_unique (by simpa using hE : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 E))
    tendsto_const_nhds

theorem vacuum_hasClosedNoninteractingSectorValue (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins 0 → Config 0 → ℂ) :
    HasClosedNoninteractingSectorValue v shift ψ 0 := by
  have hs : Subsingleton (Config 0) := by
    constructor
    intro x y
    exact PiLp.ext fun ⟨j, _⟩ => Fin.elim0 j
  refine ⟨fun _ => ψ, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro σ
    change IsTest (ψ σ)
    have hψ : ψ σ = fun _ => ψ σ 0 := funext fun x => congrArg (ψ σ) (hs.elim x 0)
    rw [hψ]
    refine ⟨contDiff_const, .intro (isCompact_singleton (x := (0 : Config 0))) ?_⟩
    intro x hx
    exact (hx (Set.mem_singleton_iff.mpr (hs.elim x 0))).elim
  · intro π σ
    have hπ : π = 1 := Subsingleton.elim _ _
    subst π
    filter_upwards [] with x
    have hp : permute 1 x = x := hs.elim _ _
    simp [hp]
  · simp
  · intro σ
    simp
  · simp

@[simp] theorem noninteractingSectorShiftedEnergy_vacuum (v : R3 → ℝ) (shift : ℝ)
    (ψ : Spins 0 → Config 0 → ℂ) : noninteractingSectorShiftedEnergy v shift ψ = 0 := by
  refine le_antisymm ?_ bot_le
  unfold noninteractingSectorShiftedEnergy
  exact (iInf_le _ ⟨0, vacuum_hasClosedNoninteractingSectorValue v shift ψ⟩).trans_eq
    ENNReal.ofReal_zero

end MolecularGround.Fractional
