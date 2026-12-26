module
public import MolecularGround.Analysis.ContinuumEdgeWeakDifference
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def ContinuumEdgeTraceData (ρ β : ℝ) (u : R3→ℂ) (v : R3→ℂ) (ε : ℝ)
    (F : ContinuumSphere→ℂ→ℂ) : Prop :=
  0<ε ∧ ContinuousOn v (continuumAnnulus (ρ/2) (2*ρ)) ∧
  (∀ y∈continuumAnnulus (ρ/2) (2*ρ),∀ᵐ x,x∈ball y (ε*‖y‖) → u x=v x) ∧
  ContinuousOn (fun p : ContinuumSphere × ℂ =>F p.1 p.2)
    (univ×ˢcontinuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β) ∧
  (∀ ω,AnalyticOnNhd ℂ (F ω) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β)) ∧
  ∀ (ω : ContinuumSphere) (t : ℝ),Real.log (ρ/2)<t → t<Real.log (2*ρ) → F ω t=v (Real.exp t • (ω:R3))

theorem continuumEdgeDifferenceContinuation :
    ∃ K : ℝ,1<K ∧ ∀ mol : Molecule,∃ C : ℝ,0<C ∧
    ∀ (ρ α β : ℝ) (E : ℂ),K≤ρ → |β|≤ Real.pi →
    (∀ a,2*(4*‖mol.position a‖+1)≤ρ/K) →
    ∀ (u₁ u₂ : R3→ℂ),MemLp u₁ 2 volume → MemLp u₂ 2 volume →
    let Ω := continuumAnnulus (ρ/K) (K*ρ)
    let W := mol.continuumPlateauRealCoefficient α E
    MemLp (fun x=>W x*u₁ x) 2 (volume.restrict Ω) →
    MemLp (fun x=>W x*u₂ x) 2 (volume.restrict Ω) →
    HasWeakLaplacianIn Ω u₁ (fun x=>W x*u₁ x) →
    HasWeakLaplacianIn Ω u₂ (fun x=>W x*u₂ x) →
    let A := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
    ∃ (v₁ v₂ : R3→ℂ) (ε₁ ε₂ : ℝ) (F₁ F₂ : ContinuumSphere→ℂ→ℂ),
      ContinuumEdgeTraceData ρ β u₁ v₁ ε₁ F₁ ∧ ContinuumEdgeTraceData ρ β u₂ v₂ ε₂ F₂ ∧
      (∀ w z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β →
        ‖F₁ w z‖≤C*A^2*Real.exp (C*|β| *A)*l2NormOn Ω u₁) ∧
      (∀ w z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β →
        ‖F₂ w z‖≤C*A^2*Real.exp (C*|β| *A)*l2NormOn Ω u₂) ∧
      ∀ ω z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β →
        ‖F₁ ω z-F₂ ω z‖≤C*A^2*Real.exp (C*|β| *A)*l2NormOn Ω (fun x=>u₁ x-u₂ x) := by
  obtain ⟨K,hK,h⟩ := continuumAnnulus_uniform_continuation_joint
  refine ⟨K,hK,fun mol=>?_⟩
  obtain ⟨C,hC,h⟩ := h mol
  refine ⟨C,hC,?_⟩
  intro ρ α β E hρ hβ hN u₁ u₂ hu₁ hu₂ Ω W hW₁ hW₂ hw₁ hw₂ A
  have hΩ : MeasurableSet Ω := (continuumAnnulus_open _ _).measurableSet
  have hw₃ := continuumWeakLaplacian_sub_local Ω hΩ u₁ u₂ W hu₁ hu₂ hW₁ hW₂ hw₁ hw₂
  obtain ⟨v₁,ε₁,hε₁,hv₁,hL₁,F₁,hC₁,hF₁,hR₁,hB₁⟩ := h ρ α β E hρ hβ hN u₁ (hu₁.restrict Ω) hw₁
  obtain ⟨v₂,ε₂,hε₂,hv₂,hL₂,F₂,hC₂,hF₂,hR₂,hB₂⟩ := h ρ α β E hρ hβ hN u₂ (hu₂.restrict Ω) hw₂
  obtain ⟨v₃,ε₃,hε₃,hv₃,hL₃,F₃,hC₃,hF₃,hR₃,hB₃⟩ := h ρ α β E hρ hβ hN
    (fun x=>u₁ x-u₂ x) ((hu₁.sub hu₂).restrict Ω) hw₃
  have hρp := (zero_lt_one.trans hK).trans_le hρ
  have hEq := continuumEdgeLens_linear ρ β hρp ε₁ ε₂ ε₃ hε₁ hε₂ hε₃
    u₁ u₂ (fun x=>u₁ x-u₂ x) v₁ v₂ v₃ (ae_of_all _ fun _=>rfl) hv₁ hv₂ hv₃ hL₁ hL₂ hL₃
    F₁ F₂ F₃ hF₁ hF₂ hF₃ hR₁ hR₂ hR₃
  refine ⟨v₁,v₂,ε₁,ε₂,F₁,F₂,⟨hε₁,hv₁,hL₁,hC₁,hF₁,hR₁⟩,⟨hε₂,hv₂,hL₂,hC₂,hF₂,hR₂⟩,hB₁,hB₂,?_⟩
  intro ω z hz
  have hEq' : F₃ ω z=F₁ ω z-F₂ ω z := hEq ω hz
  rw [←hEq']
  exact hB₃ ω z hz

end MolecularGround
