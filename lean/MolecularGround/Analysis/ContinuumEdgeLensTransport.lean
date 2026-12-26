module
public import MolecularGround.Analysis.ContinuumEdgeDifferenceContinuation
public import MolecularGround.Analysis.ContinuumLensPlateauWeak
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem Molecule.continuumEdgeLens_transport (mol : Molecule)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (B R T : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hθB₀ : ∀ r,|θ₀ r| ≤ B) (hθB₁ : ∀ r,|θ₁ r| ≤ B)
    (hτ₀ : ∀ r,|r*deriv θ₀ r| ≤ T) (hτ₁ : ∀ r,|r*deriv θ₁ r| ≤ T)
    (hleft₀ : ∀ r ≤ R,θ₀ r=0) (hleft₁ : ∀ r ≤ R,θ₁ r=0)
    (hAngle : ∀ r ≥ R,|θ₀ r-θ₁ r| < 2*Real.pi)
    (E : ℂ) (hQ : ∀ a,4*‖mol.position a‖+1 ≤ R)
    (ρ α β s t : ℝ) (hρ : 0 < ρ)
    (hRs : R ≤ s) (hs : ρ/2 < s) (hst : s ≤ t) (ht : t < 2*ρ)
    (hθflat : ∀ r∈Icc s t,θ₀ r=α)
    (hθrange₀ : ∀ r∈Icc s t,∀ᶠ y in 𝓝 r,min 0 β≤ θ₀ y-α ∧ θ₀ y-α≤ max 0 β)
    (hθrange₁ : ∀ r∈Icc s t,∀ᶠ y in 𝓝 r,min 0 β≤ θ₁ y-α ∧ θ₁ y-α≤ max 0 β)
    (hLeft : θ₀ s=θ₁ s) (hRight : θ₀ t=θ₁ t)
    (hOutside : ∀ r,r∉Ioc s t → θ₀ r=θ₁ r)
    (g : ContinuumL2)
    (hg : ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖≠continuumMomentRay θ₁ ‖x‖ → g x=0) :
    let A₀ := mol.continuumContourOperator W θ₀ hθ₀ E R T hR hT hQ hτ₀
    let A₁ := mol.continuumContourOperator W θ₁ hθ₁ E R T hR hT hQ hτ₁
    let s₀ := fun j=>(continuumTestSource θ₀ hθ₀ B T R hR hB hT hθB₀ hτ₀ hleft₀ j).distorted 1
    let s₁ := fun j=>(continuumTestSource θ₁ hθ₁ B T R hR hB hT hθB₁ hτ₁ hleft₁ j).distorted 1
    IsUnit A₀ → IsUnit A₁ →
    (∀ i j,continuumMatrixResolvent A₀ (s₀ i) (s₀ j)=continuumMatrixResolvent A₁ (s₁ i) (s₁ j)) →
    let u₀ := continuumL2FormSolution A₀ (continuumSlopeWeightedSource θ₀ hθ₀ T hT hτ₀ g)
    let u₁ := continuumL2FormSolution A₁ (continuumSlopeWeightedSource θ₁ hθ₁ T hT hτ₁ g)
    ∀ (v : R3→ℂ) (ε : ℝ) (F : ContinuumSphere→ℂ→ℂ),
      ContinuumEdgeTraceData ρ β u₀ v ε F →
      (∃ N : ℝ,0≤N ∧ ∀ w z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β → ‖F w z‖≤N) →
      ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure,∀ᵐ r ∂volume.restrict (Ioc s t),
        u₁ (r • (w:R3))=continuumLensValue θ₁ α (F w) r := by
  intro A₀ A₁ s₀ s₁ hA₀ hA₁ hMat u₀ u₁ v ε F hTrace hBound
  obtain ⟨hε,hv,hLocal,hFc,hF,hReal⟩ := hTrace
  obtain ⟨N,hN,hM⟩ := hBound
  have hsp : 0<s := hR.trans_le hRs
  have htp : 0<t := hsp.trans_le hst
  let a := (Real.log (ρ/2)+Real.log s)/2
  let b := (Real.log (2*ρ)+Real.log t)/2
  have ha₀ : Real.log (ρ/2) < a := by unfold a; linarith [Real.log_lt_log (by positivity : 0 < ρ/2) hs]
  have ha : a < Real.log s := by unfold a; linarith [Real.log_lt_log (by positivity : 0 < ρ/2) hs]
  have hb₀ : b < Real.log (2*ρ) := by unfold b; linarith [Real.log_lt_log htp ht]
  have hb : Real.log t < b := by unfold b; linarith [Real.log_lt_log htp ht]
  have hsub : continuumLogRect a b (min 0 β) (max 0 β)⊆continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β :=
    fun z hz=>⟨ha₀.trans_le hz.1,hz.2.1.trans_lt hb₀,hz.2.2⟩
  have hInitial := continuumLensInitialTrace θ₀ α (ρ/2) (2*ρ) s t ε hsp hε hs ht hθflat u₀ v hv hLocal F
    (fun w z hz₀ hz₁=>hReal w z ((ha₀.trans ha).trans_le hz₀) (hz₁.trans_lt (hb.trans hb₀)))
  have hMatrices := mol.continuumContour_common_source_matrices W hW θ₀ θ₁ hθ₀ hθ₁ B R T hR hB hT
    hθB₀ hθB₁ hτ₀ hτ₁ hleft₀ hleft₁ hAngle E hQ g hg hA₀ hA₁ hMat
  have hMom (m : ℕ) (hm : 0 < m) (S : Set ContinuumSphere) (hS : MeasurableSet S) :
      (∫ x,continuumPhysicalSlope θ₀ ‖x‖*u₀ x*continuumMomentPhysicalTail θ₀ m R S x)=
      (∫ x,continuumPhysicalSlope θ₁ ‖x‖*u₁ x*continuumMomentPhysicalTail θ₁ m R S x) := by
    rw [continuumMatrixTest_tail_pairing θ₀ hθ₀ B R T hR hB hT hθB₀ hτ₀ hleft₀ u₀ m hm S hS,
        continuumMatrixTest_tail_pairing θ₁ hθ₁ B R T hR hB hT hθB₁ hτ₁ hleft₁ u₁ m hm S hS]
    have h := hMatrices (.tail m hm S hS)
    rw [continuumMatrixResolvent_solution,continuumMatrixResolvent_solution] at h
    exact h
  exact continuumLens_transfer θ₀ θ₁ hθ₀ hθ₁ α β a b R s t hR hRs hst ha hb hθrange₀ hθrange₁
    hLeft hRight hOutside hAngle F (fun w=>(hF w).mono hsub)
    (hFc.mono (prod_mono_right hsub)) N (fun w z hz=>hM w z (hsub hz)) u₀ u₁ T hT hτ₀ hτ₁ hInitial hMom

end MolecularGround
