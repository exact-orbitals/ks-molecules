module

public import MolecularGround.Analysis.ContinuumPolarMeasure
public import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Filter Set Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Differentiation under the sphere integral. A jointly continuous
radial derivative on a compact radial interval times the sphere supplies
an integrable uniform majorant. -/
theorem continuumSphere_integral_hasDerivAt (F F' : ℝ → ContinuumSphere → ℝ)
    (r d : ℝ) (hd : 0<d)
    (hF : ContinuousOn (fun p : ℝ × ContinuumSphere => F p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hF' : ContinuousOn (fun p : ℝ × ContinuumSphere => F' p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hD : ∀ t∈Icc (r-d) (r+d),∀ ω,HasDerivAt (fun s=>F s ω) (F' t ω) t) :
    HasDerivAt (fun t => ∫ ω,F t ω ∂continuumSphereMeasure) (∫ ω,F' r ω ∂continuumSphereMeasure) r := by
  let K := Icc (r-d) (r+d) ×ˢ (univ:Set ContinuumSphere)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hF'
  have hSlice (t : ℝ) (ht : t∈Icc (r-d) (r+d)) : Continuous (F t) := by
    rw [←continuousOn_univ]
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun ω _=>⟨ht,mem_univ _⟩)
  have hSlice' (t : ℝ) (ht : t∈Icc (r-d) (r+d)) : Continuous (F' t) := by
    rw [←continuousOn_univ]
    exact hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun ω _=>⟨ht,mem_univ _⟩)
  have hr : r∈Icc (r-d) (r+d) := by constructor <;> linarith
  have hN : ∀ᶠ t in 𝓝 r,t ∈ Icc (r-d) (r+d) := Icc_mem_nhds (by linarith) (by linarith)
  have hMeas : ∀ᶠ t in 𝓝 r,AEStronglyMeasurable (F t) continuumSphereMeasure := hN.mono fun t ht => (hSlice t ht).aestronglyMeasurable
  have hI : Integrable (F r) continuumSphereMeasure := (hSlice r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM' : ∀ᵐ ω ∂continuumSphereMeasure,∀ t∈Icc (r-d) (r+d),‖F' t ω‖≤M :=
    Eventually.of_forall fun ω t ht=>hM (t,ω) ⟨ht,mem_univ _⟩
  have hD' : ∀ᵐ ω ∂continuumSphereMeasure,∀ t∈Icc (r-d) (r+d),HasDerivAt (fun s=>F s ω) (F' t ω) t :=
    Eventually.of_forall fun ω t ht=>hD t ht ω
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hN hMeas hI (hSlice' r hr).aestronglyMeasurable
    hM' (integrable_const M) hD').2

end MolecularGround
