module

public import MolecularGround.Fractional.TrimerBridgeDomination
public import MolecularGround.Fractional.TrimerDirichletNormalChart

/-! Physical midpoint coordinates with longitudinal scale one and
transverse scale √D. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D : ℝ} (g : EquilateralTrimer D)

def pairIso : DiskPlane ≃ₗᵢ[ℝ] g.MirrorTangent :=
  have : Fact (Module.finrank ℝ R3 = 2+1) := ⟨by simp [R3]⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 g.mirrorAxis_ne_zero).repr.symm

def pairChart (z : BridgePlane) :=
  g.normalChart (pairIso g (√D • z.1),z.2)

lemma map_pairChart (hD : 0 < D) :
    Measure.map (pairChart g) volume = ENNReal.ofReal D⁻¹ • volume := by
  let e := Prod.map (pairIso g) (id : ℝ → ℝ)
  let a := Prod.map (fun u : DiskPlane => √D • u) (id : ℝ → ℝ)
  have he : MeasurePreserving e (volume : Measure BridgePlane) volume :=
    (pairIso g).measurePreserving.prod (MeasurePreserving.id volume)
  have ha : Measurable a := by unfold a;fun_prop
  have hs : Measure.map a volume = ENNReal.ofReal D⁻¹ • volume := by
    change Measure.map (Prod.map _ _) (volume.prod volume) = _ • (volume.prod volume)
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,Measure.map_id,
      Measure.map_addHaar_smul volume (Real.sqrt_pos.mpr hD).ne',
      show Module.finrank ℝ DiskPlane = 2 by simp [DiskPlane],Real.sq_sqrt hD.le,
      abs_of_pos (inv_pos.mpr hD),Measure.prod_smul_left]
  have hm := g.measurePreserving_normalChart.comp he
  change Measure.map ((g.normalChart ∘ e) ∘ a) volume = _
  rw [← Measure.map_map hm.measurable ha,hs,Measure.map_smul,hm.map_eq]
  exact hm.measurable.aemeasurable

lemma pairChart_measurable : Measurable (pairChart g) :=
  g.measurePreserving_normalChart.measurable.comp (show Measurable
    (fun z : BridgePlane => (pairIso g (√D • z.1),z.2)) by fun_prop)

lemma pairChart_quasi (hD : 0 < D) : QuasiMeasurePreserving (pairChart g) volume volume :=
  ⟨(pairChart_measurable g).aemeasurable,by rw [map_pairChart g hD];exact Measure.smul_absolutelyContinuous⟩

lemma integral_pairChart (hD : 0 < D) {f : R3 → ℝ} (hf : Integrable f) :
    (∫ z, f (pairChart g z)) = D⁻¹ * ∫ x, f x := by
  rw [← integral_map (pairChart_measurable g).aemeasurable
    (hf.aestronglyMeasurable.mono_ac (pairChart_quasi g hD).absolutelyContinuous),
    map_pairChart g hD,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

lemma pair_axis : D • g.mirrorUnitNormal = g.mirrorAxis := by
  have he : ‖g.mirrorAxis‖ = D := by rw [EquilateralTrimer.mirrorAxis,← dist_eq_norm,g.equilateral _ _ (by decide)]
  rw [EquilateralTrimer.mirrorUnitNormal,he,smul_inv_smul₀ (he ▸ norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero : D ≠ 0)]

lemma pair_norm (hD : 0 ≤ D) (z : BridgePlane) (l : ℝ) :
    ‖(pairIso g (√D • z.1) : R3) + l • g.mirrorUnitNormal‖ ^ 2 =
      l^2 + D * ‖z.1‖^2 := by
  let u := pairIso g (√D • z.1)
  have hu : ⟪g.mirrorAxis,(u : R3)⟫_ℝ = 0 :=
    u.2 _ (Submodule.mem_span_singleton_self _)
  have h₀ : ⟪(u : R3),l • g.mirrorUnitNormal⟫_ℝ = 0 := by
    rw [real_inner_smul_right,EquilateralTrimer.mirrorUnitNormal,real_inner_smul_right,
      real_inner_comm g.mirrorAxis,hu,mul_zero,mul_zero]
  have he : ‖(u : R3)‖^2 = D * ‖z.1‖^2 := by
    change ‖pairIso g (√D • z.1)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hD]
  rw [norm_add_sq_real,h₀,he,norm_smul,g.norm_mirrorUnitNormal,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem pair_dist_one (hD : 0 ≤ D) (z : BridgePlane) :
    dist (pairChart g z) (g.position 1) ^ 2 = (D/2+z.2)^2 + D*‖z.1‖^2 := by
  have h : pairChart g z - g.position 1 =
      (pairIso g (√D • z.1) : R3) + (D/2+z.2) • g.mirrorUnitNormal := by
    rw [pairChart,g.normalChart_apply,add_smul,show D/2 = 1/2*D by ring,mul_smul,pair_axis]
    unfold EquilateralTrimer.mirrorAxis
    dsimp only
    module
  rw [dist_eq_norm,h,pair_norm g hD]

theorem pair_dist_two (hD : 0 ≤ D) (z : BridgePlane) :
    dist (pairChart g z) (g.position 2) ^ 2 = (D/2-z.2)^2 + D*‖z.1‖^2 := by
  have h : pairChart g z - g.position 2 =
      (pairIso g (√D • z.1) : R3) + (z.2-D/2) • g.mirrorUnitNormal := by
    rw [pairChart,g.normalChart_apply,sub_smul,show D/2 = 1/2*D by ring,mul_smul,pair_axis]
    unfold EquilateralTrimer.mirrorAxis
    dsimp only
    module
  rw [dist_eq_norm,h,pair_norm g hD];ring

end MolecularGround.Fractional.Trimer
