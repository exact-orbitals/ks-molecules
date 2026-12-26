module

public import MolecularGround.Analysis.ContinuumPlateauAnalytic

open Set Filter Metric
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- One-dimensional continuation of a joint holomorphic identity along a
complex Cartesian line: equality on nearby real parameters suffices on the
whole convex line-domain. -/
theorem continuumAnalytic_line_identity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {U : Set V} (hU : Convex ℝ U) {F G : V→ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (x y : V) (hx : x∈U)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, F (x+(t:ℂ) • y)=G (x+(t:ℂ) • y)) :
    ∀ z : ℂ, x+z • y∈U → F (x+z • y)=G (x+z • y) := by
  let L : ℂ→V := fun z => x+z • y
  let S := L ⁻¹' U
  have hL (z : ℂ) : AnalyticAt ℂ L z := by
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hSa : Convex ℝ S := by
    intro a ha b hb p q hp hq hs
    change x+(p • a+q • b) • y ∈ U
    have he : x+(p • a+q • b) • y = p • (x+a • y)+q • (x+b • y) := by
      rw [add_smul,smul_add,smul_add,smul_assoc,smul_assoc]
      have heq : p • x+q • x=x := by rw [← add_smul,hs,one_smul]
      calc
        _ = (p • x+q • x)+(p • a • y+q • b • y) := by rw [heq]
        _ = _ := by abel
    rw [he]
    exact hU ha hb hp hq hs
  have h0 : (0:ℂ)∈S := by simpa [S,L] using hx
  have hFa : AnalyticOnNhd ℂ (F ∘ L) S := fun z hz => (hF (L z) hz).comp (hL z)
  have hGa : AnalyticOnNhd ℂ (G ∘ L) S := fun z hz => (hG (L z) hz).comp (hL z)
  have ht : Tendsto Complex.ofReal (𝓝[({0}ᶜ : Set ℝ)] 0) (𝓝[({0}ᶜ : Set ℂ)] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hh : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (Complex.ofReal 0)) := Complex.continuous_ofReal.continuousAt.tendsto
      rw [Complex.ofReal_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ)) (a:=0)] with t ht
      simpa using ht
  have hFreq : ∃ᶠ z in 𝓝[({0}ᶜ : Set ℂ)] 0, (F ∘ L) z=(G ∘ L) z := by
    apply ht.frequently
    have hh : ∀ᶠ t : ℝ in 𝓝[({0}ᶜ : Set ℝ)] 0, F (x+(t:ℂ) • y)=G (x+(t:ℂ) • y) := hreal.filter_mono nhdsWithin_le_nhds
    exact hh.frequently
  exact fun z hz => hFa.eqOn_of_preconnected_of_frequently_eq hGa hSa.isPreconnected h0 hFreq hz

end MolecularGround
