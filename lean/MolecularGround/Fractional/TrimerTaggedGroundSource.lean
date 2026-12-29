module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.Mixture
public import MolecularGround.Analysis.RealComponents
public import MolecularGround.Analysis.Multipoles
public import MolecularGround.Analysis.Factors

/-! The actual signed weak equation for the neutral carrier projected on the same ion. -/

open MeasureTheory
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem groundSpin_hasH2 {mol : Molecule} {n : ℕ} (s : State mol n)
    (hs : s.IsGround) (σ : Spins n) :
    HasH2Laplacian (s.ψ σ) (s.grad σ)
      (fun x => (2 * (mol.coulombEnergy x - s.energy)) • s.ψ σ x) :=
  (s.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
    s.equation hs.2.le hs.excess_eq_zero σ hη

/-- The physical up-tag projection, with the same ionic spin component in
each scalar product and the physical `√3` tagged-density normalization. -/
def projectedUpGround {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) (ion : State mol 2) (X : Config 1) : ℂ :=
  Real.sqrt 3 • ∑ σ : Spins 2, e.realComponent (fun y => (ion.ψ σ y).re)
    (neutral.ψ (e.joinSpin (fun _ => 0, σ))) X

/-- The gradient of the same projected up carrier. -/
def projectedUpGroundGradient {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) (ion : State mol 2) (p : Fin 1 × Fin 3) (X : Config 1) : ℂ :=
  Real.sqrt 3 • ∑ σ : Spins 2, e.realComponent (fun y => (ion.ψ σ y).re)
    (neutral.grad (e.joinSpin (fun _ => 0, σ)) (e (.inl p.1), p.2)) X

/-- The signed source of the projected up component. The sector energies
are evaluated on the exact supplied neutral and ionic ground states. -/
def projectedUpGroundSource {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) (ion : State mol 2) (X : Config 1) : ℂ :=
  Real.sqrt 3 • ∑ σ : Spins 2,
    (2 : ℝ) • e.realComponent (fun y => (ion.ψ σ y).re) (fun x =>
      (ion.energy - neutral.energy + mol.tagEnergy (e.leaving x) (e.staying x)) •
        neutral.ψ (e.joinSpin (fun _ => 0, σ)) x) X

private theorem hasH2_sum {ι : Type*} (s : Finset ι) {f : ι → Config 1 → ℂ}
    {g : ι → (Fin 1 × Fin 3) → Config 1 → ℂ} {l : ι → Config 1 → ℂ}
    (h : ∀ i ∈ s, HasH2Laplacian (f i) (g i) (l i)) :
    HasH2Laplacian (fun x => ∑ i ∈ s, f i x) (fun p x => ∑ i ∈ s, g i p x)
      (fun x => ∑ i ∈ s, l i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨MemLp.zero, fun _ => MemLp.zero, fun η hη i => by simp⟩, MemLp.zero,
      fun η hη => by simp⟩
  | insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self j s)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hj] using h₁.add h₂

/-- The physical signed up-tag projection has the claimed weak Laplacian.
No independently selected ionic test function or shifted energy enters. -/
theorem projectedUpGround_hasH2 {mol : Molecule} (e : Division 3 1 2)
    {neutral : State mol 3} {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround) :
    HasH2Laplacian (projectedUpGround e neutral ion)
      (projectedUpGroundGradient e neutral ion) (projectedUpGroundSource e neutral ion) := by
  unfold projectedUpGround projectedUpGroundGradient projectedUpGroundSource
  apply HasH2Laplacian.const_smul
  apply hasH2_sum
  intro σ hσ
  let τ := e.joinSpin (fun _ => 0, σ)
  let φ := fun y => (ion.ψ σ y).re
  let U := neutral.ψ τ
  let lU := fun x => (2 * (mol.coulombEnergy x - neutral.energy)) • U x
  have hIon := (groundSpin_hasH2 ion hi σ).clm Complex.reCLM
  have hIonEq : (fun y => Complex.reCLM ((2 * (mol.coulombEnergy y - ion.energy)) • ion.ψ σ y)) =ᵐ[volume]
      fun y => 2 * ((mol.coulombEnergy y - ion.energy) * φ y) := by
    refine ae_of_all _ fun y => ?_
    change Complex.reCLM ((2 * (mol.coulombEnergy y - ion.energy)) • ion.ψ σ y) = _
    rw [map_smul]
    change (2 * (mol.coulombEnergy y - ion.energy)) * φ y = _
    ring
  have hProj := e.hasH2Laplacian_realComponent_residual hIon hIonEq (groundSpin_hasH2 neutral hn τ)
  have hRes : e.residual mol ion.energy U lU =
      fun x => -((ion.energy - neutral.energy + mol.tagEnergy (e.leaving x) (e.staying x)) • U x) := by
    funext x
    have hEnergy : mol.coulombEnergy x =
        mol.coulombEnergy (e.staying x) + mol.tagEnergy (e.leaving x) (e.staying x) := by
      rw [← coulombEnergy_join, e.join_leaving_staying]
    simp only [Division.residual, lU, hEnergy, smul_smul]
    module
  have hNeg (X : Config 1) :
      e.realComponent φ (e.residual mol ion.energy U lU) X =
        -e.realComponent φ (fun x =>
          (ion.energy - neutral.energy + mol.tagEnergy (e.leaving x) (e.staying x)) • U x) X := by
    rw [hRes]
    simp only [Division.realComponent, smul_neg, integral_neg]
  change HasH2Laplacian (e.realComponent φ U)
    (fun p => e.realComponent φ (neutral.grad τ (e (.inl p.1), p.2)))
    (fun X => (-2 : ℝ) • e.realComponent φ (e.residual mol ion.energy U lU) X) at hProj
  have hEq : (fun X => (-2 : ℝ) • e.realComponent φ (e.residual mol ion.energy U lU) X) =
      fun X => (2 : ℝ) • e.realComponent φ (fun x =>
        (ion.energy - neutral.energy + mol.tagEnergy (e.leaving x) (e.staying x)) • U x) X := by
    funext X
    rw [hNeg, smul_neg, ← neg_smul, neg_neg]
  rw [hEq] at hProj
  exact hProj

end MolecularGround.Fractional.ReciprocalCrossing
