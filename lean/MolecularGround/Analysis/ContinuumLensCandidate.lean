module
public import MolecularGround.Analysis.ContinuumLensTraceAE
public import MolecularGround.Analysis.ContinuumLensPhysicalMoments
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLens_polarPoint_norm (p : ContinuumPolar) : ‖continuumPolarPoint p‖=(p.2:ℝ) := by
  rw [continuumPolarPoint_smul,norm_smul,Real.norm_of_nonneg p.2.property.le]
  have h : ‖(p.1:R3)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using p.1.property
  rw [h,mul_one]

theorem continuumLensCandidate_exists (θ : ℝ → ℝ) (hθ : Continuous θ) (α β a b s t : ℝ)
    (hs : 0<s) (hst : s≤t) (ha : a<Real.log s) (hb : Real.log t<b)
    (hRange : ∀ r∈Icc s t,min 0 β≤ θ r-α ∧ θ r-α≤ max 0 β)
    (F : ContinuumSphere → ℂ → ℂ)
    (hF : ContinuousOn (fun p : ContinuumSphere × ℂ => F p.1 p.2) (univ×ˢcontinuumLogRect a b (min 0 β) (max 0 β)))
    (u : Lp ℂ 2 (volume:Measure R3)) (M : ℝ)
    (hM : ∀ w z,z∈continuumLogRect a b (min 0 β) (max 0 β) → ‖F w z‖≤M) :
    ∃ v : Lp ℂ 2 (volume:Measure R3),
      (∀ᵐ x : R3,‖x‖∉Ioc s t → v x=u x) ∧
      ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc s t),
        v (r • (w:R3))=continuumLensValue θ α (F w) r := by
  classical
  let D : Set ContinuumPolar := {p | (p.2:ℝ)∈Ioc s t}
  have hD : MeasurableSet D := measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_snd)
  let f := fun p : ContinuumPolar=>continuumLensValue θ α (F p.1) (p.2:ℝ)
  let U := continuumLogRect a b (min 0 β) (max 0 β)
  have hLog (p : ContinuumPolar) (hp : p∈D) : continuumLensLogPoint θ α (p.2:ℝ)∈U := by
    have hp' : (p.2:ℝ)∈Icc s t := ⟨hp.1.le,hp.2⟩
    exact continuumLensLogPoint_mem θ α β a b _ p.2.property
      (ha.le.trans (Real.log_le_log hs hp'.1)) ((Real.log_le_log p.2.property hp'.2).trans hb.le) (hRange _ hp')
  have hC : ContinuousOn f D := by
    have hr : Continuous (fun p : ContinuumPolar=>(p.2:ℝ)) := continuous_subtype_val.comp continuous_snd
    have hL : ContinuousOn (fun p : ContinuumPolar=>continuumLensLogPoint θ α (p.2:ℝ)) D :=
      (continuumLensLogPoint_continuousOn θ hθ α).comp hr.continuousOn (fun p _=>p.2.property)
    have hG : ContinuousOn (fun p : ContinuumPolar=>F p.1 (continuumLensLogPoint θ α (p.2:ℝ))) D :=
      hF.comp (continuous_fst.continuousOn.prodMk hL) (fun p hp=>⟨mem_univ _,hLog p hp⟩)
    unfold f continuumLensValue
    apply ContinuousOn.mul _ hG
    fun_prop
  have hB (p : ContinuumPolar) (hp : p∈D) : ‖f p‖≤M := by
    unfold f continuumLensValue
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact hM _ _ (hLog p hp)
  letI : IsFiniteMeasure (continuumPolarMeasure.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    have hsub : D ⊆ continuumPolarPoint ⁻¹' closedBall (0:R3) t := by
      intro p hp
      change dist (continuumPolarPoint p) 0≤t
      rw [dist_zero_right,continuumLens_polarPoint_norm]
      exact hp.2
    exact (measure_mono hsub).trans_lt (by rw [continuumPolarPoint_measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet];exact measure_closedBall_lt_top)⟩
  have hf : MemLp f 2 (continuumPolarMeasure.restrict D) :=
    MemLp.of_bound (hC.aestronglyMeasurable hD) M (by filter_upwards [ae_restrict_mem hD] with p hp; exact hB p hp)
  let g := D.indicator f
  have hg : MemLp g 2 continuumPolarMeasure := (memLp_indicator_iff_restrict hD.nullMeasurableSet).2 hf
  have hgm : Measurable g := by
    convert hC.measurable_piecewise (g:=fun _=>0) continuous_const.continuousOn hD using 1
    funext p
    by_cases hp : p∈D <;> simp [g,hp]
  let k := Dᶜ.indicator (fun p=>u (continuumPolarPoint p))
  have hk : MemLp k 2 continuumPolarMeasure := ((Lp.memLp u).comp_measurePreserving continuumPolarPoint_measurePreserving).indicator hD.compl.nullMeasurableSet
  have hkm : Measurable k := ((Lp.stronglyMeasurable u).measurable.comp continuumPolarPoint_measurableEmbedding.measurable).indicator hD.compl
  let ψ := continuumPhysicalPolarExtend (g+k)
  have hψm : Measurable ψ := continuumPhysicalPolarExtend_measurable _ (hgm.add hkm)
  have hψ : MemLp ψ 2 volume := continuumPhysicalPolarExtend_memLp _ (hgm.add hkm) (hg.add hk)
  let v := hψ.toLp ψ
  have hv : (v : R3→ℂ)=ᵐ[volume] ψ := hψ.coeFn_toLp
  have hψ_apply (p : ContinuumPolar) : ψ (continuumPolarPoint p) =
      if p∈D then f p else u (continuumPolarPoint p) := by
    unfold ψ
    rw [continuumPhysicalPolarExtend_apply]
    by_cases hp : p∈D <;> simp [g,k,hp]
  refine ⟨v,?_,?_⟩
  · have hOutside : ∀ᵐ x : R3,‖x‖∉Ioc s t→ψ x=u x := by
      have hpol : ∀ᵐ p : ContinuumPolar ∂continuumPolarMeasure, ‖continuumPolarPoint p‖∉Ioc s t → ψ (continuumPolarPoint p)=u (continuumPolarPoint p) := by
        filter_upwards with p hp
        rw [hψ_apply,if_neg]
        simpa [D,continuumLens_polarPoint_norm] using hp
      have hmap := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure) (p:=fun x : R3=>‖x‖∉Ioc s t→ψ x=u x)).2 hpol
      rw [continuumPolarPoint_measurePreserving.map_eq] at hmap
      exact hmap
    filter_upwards [hv,hOutside] with x hx hOut hNot
    exact hx.trans (hOut hNot)
  · have hEq := continuumLens_ae_polar_restrict (fun x=>v x=ψ x) hv (Ioc s t)
      (fun r hr=>hs.trans hr.1)
      (measurableSet_eq_fun ((Lp.stronglyMeasurable v).measurable.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
        (hψm.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))))
    filter_upwards [hEq] with w hw
    filter_upwards [hw,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=s) (b:=t))] with r hr hri
    let p : ContinuumPolar := (w,⟨r,hs.trans hri.1⟩)
    rw [hr,←show continuumPolarPoint p=r • (w:R3) by rfl,hψ_apply,if_pos (show p∈D from hri)]

end MolecularGround
