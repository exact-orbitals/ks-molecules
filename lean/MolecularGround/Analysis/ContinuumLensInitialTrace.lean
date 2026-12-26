module
public import MolecularGround.Analysis.ContinuumLensCandidate
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLensInitialTrace (θ : ℝ → ℝ) (α lo hi s t ε : ℝ)
    (hs : 0<s) (hε : 0<ε) (hlo : lo<s) (hhi : t<hi)
    (hθ : ∀ r∈Icc s t,θ r=α)
    (u : ContinuumL2) (v : R3→ℂ)
    (hv : ContinuousOn v (continuumAnnulus lo hi))
    (hLocal : ∀ y∈continuumAnnulus lo hi, ∀ᵐ x, x∈ball y (ε*‖y‖) → u x=v x)
    (F : ContinuumSphere → ℂ → ℂ)
    (hF : ∀ (w : ContinuumSphere) (z : ℝ), Real.log s≤z → z≤Real.log t →
        F w z=v (Real.exp z • (w:R3))) :
    ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
      u (r • (w:R3))=continuumLensValue θ α (F w) r := by
  classical
  let A : Set R3 := {x | ‖x‖∈Icc s t}
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_norm
  have hSub : A⊆continuumAnnulus lo hi := fun _ hx=>⟨hlo.trans_le hx.1,hx.2.trans_lt hhi⟩
  let v' := A.piecewise v (fun _=>0)
  have hv' : Measurable v' := (hv.mono hSub).measurable_piecewise continuous_const.continuousOn hA
  have hEq : ∀ᵐ x : R3, x∈A → u x=v' x := by
    filter_upwards [continuumLensTrace_ae u v lo hi s t ε hs hε hlo hhi hLocal] with x hx hmem
    rw [show v' x=v x by simp [v',hmem]]
    exact hx hmem
  let φ := fun p : ContinuumSphere × ℝ=>p.2 • (p.1:R3)
  have hφ : Measurable φ := measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)
  have hEq' := continuumLens_ae_polar_restrict (fun x=>x∈A→u x=v' x) hEq (Ioc s t)
    (fun r hr=>hs.trans hr.1)
    ((hA.preimage hφ).imp (measurableSet_eq_fun ((Lp.stronglyMeasurable u).measurable.comp hφ) (hv'.comp hφ)))
  filter_upwards [hEq'] with w hw
  filter_upwards [hw,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=s) (b:=t))] with r hr hri
  have hri' : r∈Icc s t := ⟨hri.1.le,hri.2⟩
  have hrp := hs.trans hri.1
  have hn : ‖r • (w:R3)‖=r := by
    rw [norm_smul,Real.norm_of_nonneg hrp.le]
    have hs : ‖(w:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
    rw [hs,mul_one]
  have hm : r • (w:R3)∈A := by change ‖r • (w:R3)‖∈Icc s t; rwa [hn]
  rw [hr hm,show v' (r • (w:R3))=v (r • (w:R3)) by simp [v',hm]]
  unfold continuumLensValue continuumLensLogPoint
  rw [hθ r hri',sub_self]
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,add_zero]
  rw [hF w (Real.log r) (Real.log_le_log hs hri'.1) (Real.log_le_log hrp hri'.2),Real.exp_log hrp]

end MolecularGround
