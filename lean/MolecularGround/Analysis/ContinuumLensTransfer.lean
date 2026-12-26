module
public import MolecularGround.Analysis.ContinuumLensInitialTrace
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLens_transfer (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (α β a b R s t : ℝ) (hR : 0 < R) (hRs : R ≤ s) (hst : s ≤ t)
    (ha : a < Real.log s) (hb : Real.log t < b)
    (hθrange₀ : ∀ r∈Icc s t, ∀ᶠ y in 𝓝 r, min 0 β ≤ θ₀ y-α ∧ θ₀ y-α ≤ max 0 β)
    (hθrange₁ : ∀ r∈Icc s t, ∀ᶠ y in 𝓝 r, min 0 β ≤ θ₁ y-α ∧ θ₁ y-α ≤ max 0 β)
    (hLeft : θ₀ s=θ₁ s) (hRight : θ₀ t=θ₁ t)
    (hOutside : ∀ r, r∉Ioc s t → θ₀ r=θ₁ r)
    (hAngle : ∀ r ≥ R,|θ₀ r-θ₁ r|<2*Real.pi)
    (F : ContinuumSphere → ℂ → ℂ)
    (hF : ∀ w, AnalyticOnNhd ℂ (F w) (continuumLogRect a b (min 0 β) (max 0 β)))
    (hFc : ContinuousOn (fun p : ContinuumSphere × ℂ => F p.1 p.2)
      (univ×ˢcontinuumLogRect a b (min 0 β) (max 0 β)))
    (M : ℝ) (hM : ∀ w z,z∈continuumLogRect a b (min 0 β) (max 0 β) → ‖F w z‖ ≤ M)
    (u₀ u₁ : ContinuumL2) (Smax : ℝ) (hSmax : 0 ≤ Smax)
    (hτ₀ : ∀ r,|r*deriv θ₀ r| ≤ Smax) (hτ₁ : ∀ r,|r*deriv θ₁ r| ≤ Smax)
    (hInitial : ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
       u₀ (r • (w:R3))=continuumLensValue θ₀ α (F w) r)
    (hMom : ∀ m : ℕ,0 < m → ∀ S : Set ContinuumSphere, MeasurableSet S →
      (∫ x,continuumPhysicalSlope θ₀ ‖x‖*u₀ x*continuumMomentPhysicalTail θ₀ m R S x) =
      (∫ x,continuumPhysicalSlope θ₁ ‖x‖*u₁ x*continuumMomentPhysicalTail θ₁ m R S x)) :
    ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
      u₁ (r • (w:R3))=continuumLensValue θ₁ α (F w) r := by
  obtain ⟨v,hOut,hIn⟩ := continuumLensCandidate_exists θ₁ hθ₁.continuous α β a b s t (hR.trans_le hRs)
    hst ha hb (fun r hr=>(hθrange₁ r hr).self_of_nhds) F hFc u₀ M hM
  let φ := fun p : ContinuumSphere  × ℝ =>p.2 • (p.1:R3)
  have hφ : Measurable φ := measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  have hOut' := continuumLens_ae_polar_restrict (fun x=>‖x‖∉Ioc s t→v x=u₀ x) hOut (Ioi R)
    (Ioi_subset_Ioi hR.le)
    (((measurableSet_Ioc.preimage (measurable_norm.comp hφ)).compl).imp
      (measurableSet_eq_fun ((Lp.stronglyMeasurable v).measurable.comp hφ) ((Lp.stronglyMeasurable u₀).measurable.comp hφ)))
  have hPair := continuumLensPhysical_moments_eq θ₀ θ₁ hθ₀ hθ₁ α β a b R s t hR hRs hst ha hb
    hθrange₀ hθrange₁ hLeft hRight F hF u₀ v (1+Smax) (1+Smax) (by positivity) (by positivity)
    (continuumPhysicalSlope_measurable θ₀ hθ₀) (continuumPhysicalSlope_measurable θ₁ hθ₁)
    (continuumPhysicalSlope_bound θ₀ Smax hτ₀) (continuumPhysicalSlope_bound θ₁ Smax hτ₁) (by
      filter_upwards [hOut'] with w hw
      filter_upwards [hw,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R)),
        continuumPhysicalSlope_ae_shared θ₀ θ₁ hθ₀ hθ₁ R hR hAngle] with r hr hrr hd hNot
      have hθ := hOutside r hNot
      have hn : ‖r • (w:R3)‖=r := by
        rw [norm_smul,Real.norm_of_nonneg (hR.trans hrr).le]
        have hs : ‖(w:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
        rw [hs,mul_one]
      exact ⟨hθ,(hd (by unfold continuumMomentRay;rw [hθ])).1,(hr (by rwa [hn])).symm⟩) (by
      filter_upwards [hInitial,hIn] with w hw₀ hw₁
      filter_upwards [hw₀,hw₁] with r hr₀ hr₁
      exact ⟨hr₀,hr₁⟩)
  have hEq := continuumMomentPhysical_ae_eq_shared_of_pairings θ₁ θ₁ hθ₁.continuous hθ₁.continuous v u₁ R hR
    (fun r hr=>by simp [Real.pi_pos]) (continuumPhysicalSlope θ₁) (continuumPhysicalSlope θ₁)
    (continuumPhysicalSlope_measurable θ₁ hθ₁) (continuumPhysicalSlope_measurable θ₁ hθ₁)
    (1+Smax) (1+Smax) (by positivity) (by positivity)
    (continuumPhysicalSlope_bound θ₁ Smax hτ₁) (continuumPhysicalSlope_bound θ₁ Smax hτ₁)
    (.of_forall fun r _=>⟨rfl,continuumPhysicalSlope_nonzero θ₁ r⟩)
    (fun m hm S hS=>(hPair m hm S hS).symm.trans (hMom m hm S hS))
  have hEq' : ∀ᵐ x : R3, R<‖x‖→v x=u₁ x := by
    filter_upwards [hEq] with x hx hRx
    exact hx hRx rfl
  have hEq'' := continuumLens_ae_polar_restrict (fun x=>R<‖x‖→v x=u₁ x) hEq' (Ioc s t)
    (fun r hr=>hR.trans (hRs.trans_lt hr.1))
    (((measurableSet_Ioi.preimage (measurable_norm.comp hφ))).imp
      (measurableSet_eq_fun ((Lp.stronglyMeasurable v).measurable.comp hφ) ((Lp.stronglyMeasurable u₁).measurable.comp hφ)))
  filter_upwards [hEq'',hIn] with w hw hwi
  filter_upwards [hw,hwi,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=s) (b:=t))] with r hr hri hrt
  have hrR := hRs.trans_lt hrt.1
  have hn : ‖r • (w:R3)‖=r := by
    rw [norm_smul,Real.norm_of_nonneg (hR.trans hrR).le]
    have hs : ‖(w:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
    rw [hs,mul_one]
  exact (hr (by rwa [hn])).symm.trans hri

end MolecularGround
