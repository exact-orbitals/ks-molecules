module

public import MolecularGround.Analysis.ContinuumWeightedCoerciveAssembly

open MeasureTheory Filter Set
open scoped ENNReal Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Nonnegative real Fatou closure with a finite uniform integral bound,
the form used for smooth logarithmic weight truncations. -/
theorem continuumWeightFatou {F : ℕ→R3→ℝ} {f : R3→ℝ} (B : ℝ) (hB : 0≤B)
    (hI : ∀ n, Integrable (F n)) (hFn : ∀ n, ∀ᵐ x, 0≤F n x)
    (hfn : ∀ᵐ x, 0≤f x) (hfm : AEMeasurable f volume)
    (hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hBound : ∀ n, (∫ x,F n x)≤B) :
    Integrable f ∧ (∫ x,f x)≤B := by
  let G : ℕ→R3→ℝ≥0∞ := fun n x => ENNReal.ofReal (F n x)
  let g : R3→ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  have hGm (n : ℕ) : AEMeasurable (G n) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hI n).aestronglyMeasurable.aemeasurable
  have hGlim : ∀ᵐ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    filter_upwards [hlim] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
  have hL : (fun x => Filter.liminf (fun n => G n x) atTop)=ᵐ[volume] g := by
    filter_upwards [hGlim] with x hx
    exact hx.liminf_eq
  have hFat : (∫⁻ x,Filter.liminf (fun n => G n x) atTop)≤Filter.liminf (fun n => ∫⁻ x,G n x) atTop := lintegral_liminf_le' hGm
  rw [lintegral_congr_ae hL] at hFat
  have hGb (n : ℕ) : (∫⁻ x,G n x)≤ENNReal.ofReal B := by
    unfold G
    rw [ofReal_integral_eq_lintegral_ofReal (hI n) (hFn n) |>.symm]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hLimb : Filter.liminf (fun n => ∫⁻ x,G n x) atTop≤ENNReal.ofReal B :=
    Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall hGb).frequently
  have hgB : (∫⁻ x,g x)≤ENNReal.ofReal B := hFat.trans hLimb
  have hfin : (∫⁻ x,‖f x‖ₑ)<∞ := by
    have he : (∫⁻ x,‖f x‖ₑ)=∫⁻ x,g x := by
      apply lintegral_congr_ae
      filter_upwards [hfn] with x hx
      simp [g,Real.enorm_eq_ofReal_abs,abs_of_nonneg hx]
    rw [he]
    exact lt_of_le_of_lt hgB ENNReal.ofReal_lt_top
  have hfI : Integrable f := ⟨hfm.aestronglyMeasurable,hfin⟩
  refine ⟨hfI,?_⟩
  unfold g at hgB
  rw [← ofReal_integral_eq_lintegral_ofReal hfI hfn] at hgB
  exact ENNReal.ofReal_le_ofReal_iff hB |>.mp hgB

end MolecularGround
