module

public import MolecularGround.Fractional.TrimerOddDirichlet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The affine, volume-preserving normal chart for the actual trimer mirror. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The axis joining the mirror-exchanged sites. -/
def mirrorAxis : R3 := g.position 2 - g.position 1

theorem mirrorAxis_ne_zero : g.mirrorAxis ≠ 0 :=
  sub_ne_zero.mpr fun he => (by decide : (2 : Fin 3) ≠ 1) (g.injective he)

/-- The unit normal pointing towards the third labeled site. -/
def mirrorUnitNormal : R3 := ‖g.mirrorAxis‖⁻¹ • g.mirrorAxis

theorem norm_mirrorUnitNormal : ‖g.mirrorUnitNormal‖ = 1 := by
  simp only [mirrorUnitNormal, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero)]

/-- The linear space parallel to the mirror. -/
abbrev MirrorTangent := (ℝ ∙ g.mirrorAxis)ᗮ

/-- The unit normal as an element of the normal line. -/
def mirrorUnitLine : (ℝ ∙ g.mirrorAxis : Submodule ℝ R3) :=
  ⟨g.mirrorUnitNormal, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- Scalar normal coordinate as an isometry onto the normal line. -/
def mirrorLineIsometry : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ g.mirrorAxis : Submodule ℝ R3) :=
  LinearIsometryEquiv.ofSurjective (LinearIsometry.toSpanSingleton ℝ _ (show ‖g.mirrorUnitLine‖ = 1
    from g.norm_mirrorUnitNormal)) (by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
      refine ⟨a * ‖g.mirrorAxis‖, Subtype.ext ?_⟩
      change (a * ‖g.mirrorAxis‖) • g.mirrorUnitNormal = x.1
      rw [mirrorUnitNormal, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero),
        mul_one, ha])

/-- The linear part of the normal coordinate chart. -/
def normalLinearChart : WithLp 2 (g.MirrorTangent × ℝ) ≃ₗᵢ[ℝ] R3 :=
  ((LinearIsometryEquiv.refl ℝ g.MirrorTangent).withLpProdCongr 2 g.mirrorLineIsometry).trans
    ((LinearIsometryEquiv.withLpProdComm 2 ℝ _ _).trans
      (Submodule.orthogonalDecomposition (ℝ ∙ g.mirrorAxis : Submodule ℝ R3)).symm)

/-- Tangential and real normal coordinates centered on the mirror plane. -/
def normalChart (p : g.MirrorTangent × ℝ) : R3 :=
  g.normalLinearChart (WithLp.toLp 2 p) + (1 / 2 : ℝ) • (g.position 1 + g.position 2)

theorem normalChart_apply (p : g.MirrorTangent × ℝ) :
    g.normalChart p = (p.1 : R3) + p.2 • g.mirrorUnitNormal +
      (1 / 2 : ℝ) • (g.position 1 + g.position 2) := by
  unfold normalChart normalLinearChart
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.withLpProdCongr_apply,
    LinearIsometryEquiv.withLpProdComm_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, Submodule.orthogonalDecomposition_symm_apply]
  congr 1
  change p.2 • g.mirrorUnitNormal + (p.1 : R3) = _
  exact add_comm _ _

/-- The chart transports product Haar measure to three-dimensional volume. -/
theorem measurePreserving_normalChart :
    MeasurePreserving g.normalChart ((volume : Measure g.MirrorTangent).prod volume) volume := by
  have h := (measurePreserving_add_right volume ((1 / 2 : ℝ) • (g.position 1 + g.position 2))).comp
    (g.normalLinearChart.measurePreserving.comp (WithLp.volume_preserving_toLp g.MirrorTangent ℝ))
  exact h

/-- The chart is a measurable embedding, including when restricted to a
normal strip. -/
theorem measurableEmbedding_normalChart : MeasurableEmbedding g.normalChart :=
  (Homeomorph.addRight ((1 / 2 : ℝ) • (g.position 1 + g.position 2))).measurableEmbedding.comp
    (g.normalLinearChart.toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (g.MirrorTangent × ℝ)).measurableEmbedding)

/-- The signed mirror coordinate is the normal chart coordinate
multiplied by the original axis length. -/
theorem mirrorHeight_normalChart (p : g.MirrorTangent × ℝ) :
    g.mirrorHeight (g.normalChart p) = p.2 * ‖g.mirrorAxis‖ := by
  let b := g.mirrorAxis
  have hy : ⟪(p.1 : R3), b⟫_ℝ = 0 := by
    rw [real_inner_comm b (p.1 : R3)]
    exact p.1.2 b (Submodule.mem_span_singleton_self b)
  have hn : ⟪g.mirrorUnitNormal, b⟫_ℝ = ‖b‖ := by
    rw [mirrorUnitNormal, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ‖b‖⁻¹ * ‖b‖ ^ 2 = ‖b‖
    have hb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero
    field_simp
  have hc : (1 / 2 : ℝ) • (g.position 1 + g.position 2) - g.position 1 = (1 / 2 : ℝ) • b := by
    dsimp only [b, mirrorAxis]
    module
  unfold mirrorHeight
  change ⟪g.normalChart p - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2 = p.2 * ‖b‖
  rw [normalChart_apply, add_sub_assoc, hc, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hy, hn, real_inner_self_eq_norm_sq]
  ring

/-- Reflection is exactly sign change of the real normal coordinate. -/
theorem reflect_normalChart (p : g.MirrorTangent × ℝ) :
    g.reflect (g.normalChart p) = g.normalChart (p.1, -p.2) := by
  let b := g.mirrorAxis
  have hb₀ := norm_ne_zero_iff.mpr g.mirrorAxis_ne_zero
  have hb : ‖b‖ ≠ 0 := hb₀
  have hy : ⟪(p.1 : R3), b⟫_ℝ = 0 := by
    rw [real_inner_comm b (p.1 : R3)]
    exact p.1.2 b (Submodule.mem_span_singleton_self b)
  have hn : ⟪g.mirrorUnitNormal, b⟫_ℝ = ‖b‖ := by
    rw [mirrorUnitNormal, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change ‖b‖⁻¹ * ‖b‖ ^ 2 = ‖b‖
    field_simp
  have hC (y : R3) : (1 / 2 : ℝ) • (g.position 1 + g.position 2) + y - g.position 1 =
      (1 / 2 : ℝ) • b + y := by
    dsimp only [b, mirrorAxis]
    module
  have hi : ⟪g.normalChart p - g.position 1, b⟫_ℝ = p.2 * ‖b‖ + ‖b‖ ^ 2 / 2 := by
    rw [normalChart_apply, add_comm (_ + _) _, hC, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hy, hn, real_inner_self_eq_norm_sq]
    ring
  unfold reflect
  change g.normalChart p - (2 * ⟪g.normalChart p - g.position 1, b⟫_ℝ / ‖b‖ ^ 2 - 1) • b = _
  rw [hi, normalChart_apply, normalChart_apply]
  have hq : 2 * (p.2 * ‖b‖ + ‖b‖ ^ 2 / 2) / ‖b‖ ^ 2 - 1 = 2 * p.2 * ‖b‖⁻¹ := by
    field_simp
    ring
  rw [hq]
  change _ + p.2 • (‖b‖⁻¹ • b) + _ - (2 * p.2 * ‖b‖⁻¹) • b = _
  simp only [mirrorUnitNormal, smul_smul]
  change _ + (p.2 * ‖b‖⁻¹) • b + _ - (2 * p.2 * ‖b‖⁻¹) • b =
    _ + (-p.2 * ‖b‖⁻¹) • b + _
  module

end MolecularGround.Fractional.EquilateralTrimer
