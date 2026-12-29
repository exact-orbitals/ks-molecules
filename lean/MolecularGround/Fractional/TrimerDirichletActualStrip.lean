module

public import MolecularGround.Fractional.TrimerDirichletNormalChart
public import MolecularGround.Fractional.TrimerDirichletOddApproximation
public import MolecularGround.Fractional.TrimerDirichletPlaneFubini

/-! The actual trimer mirror strip estimate for a real odd H1 orbital. -/

open Filter MeasureTheory Topology Metric
open scoped ContDiff InnerProductSpace Interval ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The positive-side strip of a given true normal width. -/
def positiveMirrorStrip (δ : ℝ) : Set R3 :=
  {x | g.mirrorHeight x ∈ Set.Ioc 0 (δ * ‖g.mirrorAxis‖)}

/-- The weak derivative in the unit normal direction. -/
def mirrorNormalGradient (d : Fin 3 → R3 → ℝ) (x : R3) : ℝ :=
  ∑ i, g.mirrorUnitNormal i * d i x

private theorem positiveMirrorStrip_measurable (δ : ℝ) : MeasurableSet (g.positiveMirrorStrip δ) := by
  change MeasurableSet (g.mirrorHeight ⁻¹' Set.Ioc 0 (δ * ‖g.mirrorAxis‖))
  have h : Continuous g.mirrorHeight := by unfold mirrorHeight; fun_prop
  exact h.measurable measurableSet_Ioc

private theorem normalChart_preimage_positiveMirrorStrip (δ : ℝ) :
    g.normalChart ⁻¹' g.positiveMirrorStrip δ = Set.univ ×ˢ Set.Ioc 0 δ := by
  ext p
  have h : 0 < ‖g.mirrorAxis‖ := norm_pos_iff.mpr g.mirrorAxis_ne_zero
  change (g.mirrorHeight (g.normalChart p) ∈ Set.Ioc 0 (δ * ‖g.mirrorAxis‖)) ↔
    p.1 ∈ Set.univ ∧ p.2 ∈ Set.Ioc 0 δ
  rw [g.mirrorHeight_normalChart]
  simp only [Set.mem_Ioc, Set.mem_univ, true_and, mul_pos_iff_of_pos_right h, mul_le_mul_iff_left₀ h]

private theorem integral_positiveMirrorStrip_chart (δ : ℝ) (f : R3 → ℝ) :
    (∫ x in g.positiveMirrorStrip δ, f x) =
      ∫ p : g.MirrorTangent × ℝ, f (g.normalChart p) ∂(volume.prod (volume.restrict (Set.Ioc 0 δ))) := by
  have mp := g.measurePreserving_normalChart.restrict_preimage (g.positiveMirrorStrip_measurable δ)
  have he := mp.integral_comp g.measurableEmbedding_normalChart f
  rw [g.normalChart_preimage_positiveMirrorStrip, ← Measure.prod_restrict, Measure.restrict_univ] at he
  exact he.symm

private theorem normalChart_hasDerivAt {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : g.MirrorTangent) (t : ℝ) :
    HasDerivAt (fun s => f (g.normalChart (y, s)))
      (g.mirrorNormalGradient (fun i => partialDeriv i f) (g.normalChart (y, t))) t := by
  have hpath : HasDerivAt (fun s => g.normalChart (y, s)) g.mirrorUnitNormal t := by
    simp_rw [normalChart_apply]
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id t).smul_const g.mirrorUnitNormal).const_add (y : R3)).add_const
        ((1 / 2 : ℝ) • (g.position 1 + g.position 2))
  have h := ((hf.differentiable (by simp) (g.normalChart (y, t))).hasFDerivAt.comp_hasDerivAt t hpath)
  change HasDerivAt (f ∘ fun s => g.normalChart (y, s)) _ t
  simpa only [fderiv_apply_eq_sum, mirrorNormalGradient, smul_eq_mul] using h

private theorem L2Limit_restrict_sq {f : ℕ → R3 → ℝ} {u : R3 → ℝ}
    (h : L2Limit Set.univ f u) (A : Set R3) :
    Tendsto (fun k => ∫ x in A, ‖f k x‖ ^ 2) atTop (𝓝 (∫ x in A, ‖u x‖ ^ 2)) := by
  let μ := volume.restrict A
  have hp (k : ℕ) : MemLp (f k) 2 μ := (h.memLp k).mono_measure Measure.restrict_le_self
  have hpu : MemLp u 2 μ := h.memLp_limit.mono_measure Measure.restrict_le_self
  have ht : Tendsto (fun k => eLpNorm (f k - u) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      h.tendsto (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hpL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hp u hpu).2 ht
  have hsq := hpL.norm.pow 2
  have he (k : ℕ) : ‖(hp k).toLp (f k)‖ ^ 2 = ∫ x in A, ‖f k x‖ ^ 2 := by
    rw [Lp.norm_toLp, toReal_eLpNorm_sq (hp k)]
  have hE : ‖hpu.toLp u‖ ^ 2 = ∫ x in A, ‖u x‖ ^ 2 := by
    rw [Lp.norm_toLp, toReal_eLpNorm_sq hpu]
  rw [hE] at hsq
  exact hsq.congr he

/-- The positive strip cutoff estimate on smooth odd Sobolev functions. -/
theorem positiveStrip_mass_le_of_smooth_odd {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hH : HasH1Gradient f (fun i => partialDeriv i f)) (hOdd : ∀ x, f (g.reflect x) = -f x)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in g.positiveMirrorStrip δ, ‖f x‖ ^ 2) ≤
      δ ^ 2 / 2 * ∫ x in g.positiveMirrorStrip δ,
        ‖g.mirrorNormalGradient (fun i => partialDeriv i f) x‖ ^ 2 := by
  let u (y : g.MirrorTangent) (s : ℝ) := f (g.normalChart (y, s))
  let d (y : g.MirrorTangent) (s : ℝ) :=
    g.mirrorNormalGradient (fun i => partialDeriv i f) (g.normalChart (y, s))
  have hMem : MemLp (g.mirrorNormalGradient (fun i => partialDeriv i f)) 2 volume := by
    unfold mirrorNormalGradient
    exact memLp_finsetSum _ fun i _ => (hH.memLp_gradient i).const_mul (g.mirrorUnitNormal i)
  have hm : MeasurableSet (g.positiveMirrorStrip δ) := g.positiveMirrorStrip_measurable δ
  have mp := g.measurePreserving_normalChart.restrict_preimage hm
  rw [g.normalChart_preimage_positiveMirrorStrip, ← Measure.prod_restrict, Measure.restrict_univ] at mp
  have hU := mp.integrable_comp_of_integrable (hH.memLp.integrable_norm_pow two_ne_zero).integrableOn
  have hD := mp.integrable_comp_of_integrable (hMem.integrable_norm_pow two_ne_zero).integrableOn
  have hDc (y : g.MirrorTangent) : Continuous (d y) := by
    unfold d mirrorNormalGradient
    simp_rw [normalChart_apply]
    exact continuous_finsetSum _ fun i _ =>
      ((contDiff_partialDeriv hf i).continuous.comp ((continuous_const.add
        (continuous_id.smul continuous_const)).add continuous_const)).const_mul _
  have hF (y : g.MirrorTangent) (s : ℝ) (hs : s ∈ Set.Icc 0 δ) :
      (∫ x in Set.Ioc 0 s, d y x) = u y s := by
    have hzero : u y 0 = 0 := by
      have he := hOdd (g.normalChart (y, 0))
      rw [g.reflect_normalChart, neg_zero] at he
      change u y 0 = -u y 0 at he
      linarith
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => g.normalChart_hasDerivAt hf y x) ((hDc y).intervalIntegrable 0 s)
    change (∫ x in 0..s, d y x) = u y s - u y 0 at ht
    rwa [intervalIntegral.integral_of_le hs.1, hzero, sub_zero] at ht
  have hLs : ∀ᵐ y ∂(volume : Measure g.MirrorTangent), MemLp (d y) 2 (volume.restrict (Set.Ioc 0 δ)) := by
    filter_upwards [hD.prod_right_ae] with y hy
    change Integrable (fun x => ‖d y x‖ ^ 2) (volume.restrict (Set.Ioc 0 δ)) at hy
    exact (memLp_two_iff_integrable_sq (hDc y).aestronglyMeasurable).2
      (by simpa only [Real.norm_eq_abs, sq_abs] using hy)
  rw [g.integral_positiveMirrorStrip_chart, g.integral_positiveMirrorStrip_chart]
  exact dirichlet_strip_prod_mass_le hδ hU hD hLs (ae_of_all _ hF)

/-- Strong odd approximation transfers the strip inequality to the
actual weak trimer orbital, with its true weak normal derivative. -/
theorem positiveStrip_mass_le {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hu : HasH1Gradient u du) (hOdd : ∀ x, u (g.reflect x) = -u x)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in g.positiveMirrorStrip δ, ‖u x‖ ^ 2) ≤
      δ ^ 2 / 2 * ∫ x in g.positiveMirrorStrip δ, ‖g.mirrorNormalGradient du x‖ ^ 2 := by
  obtain ⟨f, hf, hOddF, hF, hD⟩ := g.exists_smooth_odd_approximation hu hOdd
  have hfH (k : ℕ) : HasH1Gradient (f k) (fun i => partialDeriv i (f k)) :=
    ⟨hF.memLp k, fun i => (hD i).memLp k, hasWeakGradient_of_contDiff (hf k)⟩
  have htD : L2Limit Set.univ (fun k x => g.mirrorNormalGradient (fun i => partialDeriv i (f k)) x)
      (g.mirrorNormalGradient du) := by
    unfold mirrorNormalGradient
    simpa only [smul_eq_mul] using L2Limit.sum (s := Finset.univ)
      (fun i _ => (hD i).const_smul (g.mirrorUnitNormal i))
  exact le_of_tendsto_of_tendsto' (L2Limit_restrict_sq hF _) ((L2Limit_restrict_sq htD _).const_mul _)
    (fun k => g.positiveStrip_mass_le_of_smooth_odd (hf k) (hfH k) (hOddF k) hδ)

end MolecularGround.Fractional.EquilateralTrimer
