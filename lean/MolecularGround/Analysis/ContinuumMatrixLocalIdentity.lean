module
public import MolecularGround.Analysis.ContinuumMatrixAnalytic
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMatrix_local_identity {U : Set ℂ} (hU : IsOpen U) (h0 : (0:ℂ)∈U)
    {F : ℂ→ℂ} (hF : AnalyticOnNhd ℂ F U) (c : ℂ)
    (hEq : ∀ᶠ σ : ℝ in 𝓝 0,F (-(σ:ℂ)*Complex.I)=c) :
    ∀ᶠ z in 𝓝 (0:ℂ),F z=c := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let L : ℝ→ℂ := fun σ=> -(σ:ℂ)*Complex.I
  have hL : Continuous L := by unfold L;fun_prop
  have hT : Tendsto L (𝓝[({0}ᶜ : Set ℝ)] 0) (𝓝[({0}ᶜ : Set ℂ)] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have ht := hL.continuousAt (x:=(0:ℝ)).tendsto
      have hL0 : L 0=0 := by simp [L]
      rw [hL0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ)) (a:=0)] with x hx
      have hx' : x≠0 := by simpa using hx
      have hne : L x≠0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hx')) Complex.I_ne_zero
      simpa using hne
  have hFreq : ∃ᶠ z in 𝓝[({0}ᶜ : Set ℂ)] 0,F z=c := by
    apply hT.frequently
    exact (hEq.filter_mono nhdsWithin_le_nhds).frequently
  have h := (hF.mono hsub).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ=>c) (ball 0 d))
    (convex_ball (0:ℂ) d).isPreconnected (mem_ball_self hd) hFreq
  filter_upwards [ball_mem_nhds (0:ℂ) hd] with z hz
  exact h hz

end MolecularGround
