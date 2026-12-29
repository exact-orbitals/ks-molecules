module

public import MolecularGround.Fractional.ClosedOrbitalSolutions
public import MolecularGround.Fractional.LocalPotentialEquations
public import MolecularGround.Fractional.RealFormRealification
public import MolecularGround.Fractional.RealGroundFilling

/-!
# Ground matrices from local equations and a closable form
-/

open MeasureTheory

public section

namespace MolecularGround.Fractional

/-- A probability law on finite spin-orbital sets with the required
two adjacent counts and prescribed orbital marginals. -/
@[expose] def HasDeterminantMarginals {N : ℝ} (Y : DensityMatrix ℂ N) : Prop :=
  ∃ (S : ℕ → Finset (ℕ × Fin 2)) (p : ℕ → ℝ),
    (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
    (∀ k, p k ≠ 0 → (S k).card = ⌊N⌋₊ ∨ (S k).card = ⌈N⌉₊) ∧
    ∀ i s, HasSum (fun k => if (i, s) ∈ S k then p k else 0) (Y.occupation i / 2)

namespace SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N}
    {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ} {ε : ℕ → ℝ}

private theorem orbitalSolution (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) {i : ℕ} (hi : X.occupation i ≠ 0) :
    IsOrbitalSolution v (X.orbital i) (g i) (ε i) :=
  ⟨h.gradient i hi, h.least.1.locallyMemLp_orbital hc hi, fun a da ha hca =>
    h.equation i hi a da (ha.memLp_top hca) hca (ha.hasH1Gradient hca)⟩

theorem closedEigenvector (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) (hw : InClosableClass ℝ v) {i : ℕ} (hi : X.occupation i ≠ 0) :
    IsFormEigenvector v (X.toComplex.orbital i) (ε i) := by
  have hn := X.integral_norm_sq_orbital hi
  simp only [Real.norm_eq_abs, sq_abs] at hn
  exact isFormEigenvector_of_orbitalSolution (h.orbitalSolution hc hi) hw hn

/-- Both the real matrix and its complexification are ground matrices.
The complex comparison permits finite form energy and infinite kinetic energy. -/
theorem ground_matrices (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) (hw : InClosableClass ℝ v) : X.IsGround v ∧ X.toComplex.IsGround v := by
  have hval (i : ℕ) (hi : X.occupation i ≠ 0) : HasClosedFormValue v (X.orbital i) (ε i) := by
    have hn := X.integral_norm_sq_orbital hi
    simp only [Real.norm_eq_abs, sq_abs] at hn
    have hv := (h.orbitalSolution hc hi).hasClosedFormValue hw
    rwa [hn, mul_one] at hv
  have hy := X.isGround_of_zeroGauge_filling h.filled h.energy hval (fun _ ha => h.core_lower ha)
  exact ⟨hy, hy.toComplex hw⟩

/-- The closed inverse uses the very matrix selected by the local
equations. The countable determinant law is a separate input. -/
theorem closedInverse (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) (hw : InClosableClass ℝ v) (hM : HasDeterminantMarginals X.toComplex) :
    HasClosedInverse ρ X T v := by
  obtain ⟨hG, hGC⟩ := h.ground_matrices hc hw
  obtain ⟨S, p, hp, hsum, hcount, hmarginal⟩ := hM
  refine ⟨h.least, hw, (inClosableClass_complex_iff_real v).mpr hw, hG, X.toComplex, hGC,
    h.least.1.toComplex, ⟨S, p, ε, hp, hsum, hcount, hmarginal, ?_⟩⟩
  intro i hi
  refine ⟨h.closedEigenvector hc hw hi, (h.energy i hi).1, fun hlt => (h.energy i hi).2 ?_⟩
  exact fun hiF => hlt.ne ((h.filled i).mp hiF)

end SolvesLocalPotentialEquations

end MolecularGround.Fractional
