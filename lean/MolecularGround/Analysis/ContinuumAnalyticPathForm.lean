module
public import MolecularGround.Analysis.ContinuumAnalyticTDomain
public import MolecularGround.Analysis.ContinuumContourEnergyFamily
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def ContinuumBoundedCoefficients.difference (A B : ContinuumBoundedCoefficients) : ContinuumBoundedCoefficients where
  value i j x := A.value i j x-B.value i j x
  bound i j := A.bound i j+B.bound i j
  nonneg i j := add_nonneg (A.nonneg i j) (B.nonneg i j)
  measurable i j := (A.measurable i j).sub (B.measurable i j)
  norm_le i j x := (norm_sub_le _ _).trans (add_le_add (A.norm_le i j x) (B.norm_le i j x))

theorem Molecule.continuumTEntry_energy (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ→ℝ)
    (R d : ℝ) (z E : ℂ) (i j : ContinuumJetIndex) (x : R3) :
    mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ E R d z i j x=
      mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ 0 R d z i j x-
        E*(mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ 0 R d z i j x-mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ 1 R d z i j x) := by
  unfold Molecule.continuumTEntry
  split
  · rename_i h
    unfold Molecule.continuumComplexContourRaw continuumContourDifferenceMatrix
    cases i <;> cases j <;> simp only <;> ring
  · rename_i h
    simp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumTotalContourForm_energy_interpolation
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (A A₀ A₁ : ContinuumBoundedCoefficients) (E : ℂ)
    (h : ∀ i j x,A.value i j x=A₀.value i j x-E*(A₀.value i j x-A₁.value i j x)) :
    continuumTotalContourForm J W E A=continuumTotalContourForm J W 0 A₀+
      E • (continuumTotalContourForm J W 1 A₁-continuumTotalContourForm J W 0 A₀) := by
  let M := A₀.difference A₁
  have hE := continuumTotalContourForm_energy J W A A₀ M E h
  have h1 := continuumTotalContourForm_energy J W A₁ A₀ M 1 (by
    intro i j x
    unfold M ContinuumBoundedCoefficients.difference
    dsimp
    ring)
  rw [hE,h1,one_smul]
  module

theorem Molecule.continuumTPath_analyticForm (mol : Molecule) (θ₀ θ₁ τ₀ τ₁ : ℝ → ℝ)
    (hθ₀ : Measurable θ₀) (hθ₁ : Measurable θ₁) (hτ₀ : Measurable τ₀) (hτ₁ : Measurable τ₁)
    (R d B T : ℝ) (hR : 0<R) (hd : 0<d) (hB : 0≤B) (hT : 0≤T)
    (hdB : d*B≤1/4) (hθ : ∀ r,|θ₁ r-θ₀ r|≤B) (hτ : ∀ r,|τ₁ r-τ₀ r|≤B)
    (hτt : ∀ t∈Icc (0:ℝ) 1,∀ r,|τ₀ r+t*(τ₁ r-τ₀ r)|≤T)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (E : ℂ → ℂ) (hE : AnalyticOnNhd ℂ E (continuumTDomain d)) :
    ∃ F : ℂ → (H →L[ℂ] H), AnalyticOnNhd ℂ F (continuumTDomain d) ∧
      ∀ z (A : ContinuumBoundedCoefficients),
        (∀ i j x,A.value i j x=mol.continuumTEntry θ₀ θ₁ τ₀ τ₁ (E z) R d z i j x) →
        F z=continuumTotalContourForm J W (E z) A := by
  obtain ⟨A₀,hA₀,h₀⟩ := mol.continuumTEntry_analyticFamily θ₀ θ₁ τ₀ τ₁ hθ₀ hθ₁ hτ₀ hτ₁ 0 R d B T hR hd hB hT hdB hθ hτ hτt hN
  obtain ⟨A₁,hA₁,h₁⟩ := mol.continuumTEntry_analyticFamily θ₀ θ₁ τ₀ τ₁ hθ₀ hθ₁ hτ₀ hτ₁ 1 R d B T hR hd hB hT hdB hθ hτ hτt hN
  let F₀ := fun z=>continuumTotalContourForm J W 0 (A₀ z)
  let F₁ := fun z=>continuumTotalContourForm J W 1 (A₁ z)
  let F := fun z=>F₀ z+E z • (F₁ z-F₀ z)
  refine ⟨F,?_,?_⟩
  · apply DifferentiableOn.analyticOnNhd _ (continuumTDomain_open d)
    intro z hz
    have hD₀ := continuumTotalContourForm_differentiableAt J W 0 A₀ z (fun i j=>(h₀ i j z hz).differentiableAt)
    have hD₁ := continuumTotalContourForm_differentiableAt J W 1 A₁ z (fun i j=>(h₁ i j z hz).differentiableAt)
    have hDE := (hE z hz).differentiableAt
    exact (hD₀.add (hDE.smul (hD₁.sub hD₀))).differentiableWithinAt
  · intro z A hA
    symm
    apply continuumTotalContourForm_energy_interpolation
    intro i j x
    rw [hA,hA₀,hA₁,mol.continuumTEntry_energy]

end MolecularGround
