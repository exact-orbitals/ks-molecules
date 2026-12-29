module

public import MolecularGround.Fractional.ComplexCutoffParts
public import MolecularGround.Fractional.CutoffTraceValues
public import MolecularGround.Fractional.RealCutoffFormIdentity

/-! Aggregate form and kinetic traces for the original complex competitor. -/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace MolecularGround.Fractional.DensityMatrix

variable {N E : ℝ} {Y : DensityMatrix ℂ N} {ρ w : R3 → ℝ}

private theorem complex_formValue_unique {f : R3 → ℂ} (hw : InClosableClass ℝ w)
    (hf : MemLp f 2 volume) {A B : ℝ} (hA : HasClosedFormValue w f A)
    (hB : HasClosedFormValue w f B) : A = B := by
  let d := formDataOfInC2 w hw
  obtain ⟨r, i, hr, hi, he⟩ := closedForm_real_imaginary_vectors hw hf hA
  obtain ⟨s, j, hs, hj, hB⟩ := closedForm_real_imaginary_vectors hw hf hB
  have hrs : r = s := d.formEmbed_injective (Lp.ext (hr.trans hs.symm))
  have hij : i = j := d.formEmbed_injective (Lp.ext (hi.trans hj.symm))
  rw [hrs, hij, hB] at he
  linarith

private theorem complexLocalizedFormTrace_eq (hw : InClosableClass ℝ w)
    {χ : R3 → ℝ} {e : ℕ → ℝ} {E : ℝ}
    (hf : ∀ i, Y.occupation i ≠ 0 → MemLp (fun x => χ x • Y.orbital i x) 2 volume)
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue w (fun x => χ x • Y.orbital i x) (e i))
    (hE : HasSum (fun i => Y.occupation i * e i) E) :
    Y.localizedFormTrace w χ = (E : EReal) := by
  refine extendedTrace_eq_of_unique ⟨e, he, hE⟩ ?_
  rintro _ ⟨a, ha, hA⟩
  refine (hA.congr_fun fun i => ?_).unique hE
  by_cases hi : Y.occupation i = 0
  · simp [hi]
  · rw [complex_formValue_unique hw (hf i hi) (he i hi) (ha i hi)]

/-- The form trace equals the kinetic trace plus the compact potential integral. -/
theorem exists_complex_cut_traceValues (hρ : Y.HasDensity ρ) (hc : Continuous ρ)
    (hw : InClosableClass ℝ w) (hE : Y.HasEnergy w E)
    {θ : R3 → ℝ} {B : ℝ} (hχ : IsCosCutoff θ B) :
    let χ := fun x => Real.cos (θ x)
    let shift := (formDataOfInC2 w hw).shift
    ∃ U : ℝ, Y.localizedKineticTrace χ = (U : EReal) ∧
      Y.localizedFormTrace w χ = ((U + ∫ x, w x * (χ x ^ 2 * ρ x) : ℝ) : EReal) ∧
      U + (∫ x, w x * (χ x ^ 2 * ρ x)) + shift * (∫ x, χ x ^ 2 * ρ x) ≤ E + shift * N + B / 2 * N := by
  obtain ⟨e, he, hs⟩ := hE
  let χ := fun x => Real.cos (θ x)
  let shift := (formDataOfInC2 w hw).shift
  have hcut (i) : ∃ g, Y.occupation i ≠ 0 →
      HasH1Gradient (fun x => χ x • Y.orbital i x) g ∧
      HasClosedFormValue w (fun x => χ x • Y.orbital i x)
        (1 / 2 * (∫ x, ∑ j, ‖g j x‖ ^ 2) + ∫ x, w x * ‖χ x • Y.orbital i x‖ ^ 2) := by
    by_cases hi : Y.occupation i = 0
    · exact ⟨0, fun h => (h hi).elim⟩
    · obtain ⟨g, hg, -, hF⟩ := complex_cut_integral_form hw (Y.memLp i hi) (he i hi)
        (hρ.locallyMemLp_orbital hc hi) hχ
      exact ⟨g, fun _ => ⟨hg, hF⟩⟩
  choose g hg using hcut
  let K := fun i => 1 / 2 * (∫ x, ∑ j, ‖g i j x‖ ^ 2)
  let V := fun i => ∫ x, w x * ‖χ x • Y.orbital i x‖ ^ 2
  let M := fun i => ∫ x, ‖χ x • Y.orbital i x‖ ^ 2
  let S := fun i => Y.occupation i * (K i + V i + shift * M i)
  let P := ∫ x, w x * (χ x ^ 2 * ρ x)
  let Mcut := ∫ x, χ x ^ 2 * ρ x
  have hV : HasSum (fun i => Y.occupation i * V i) P :=
    hasSum_cutPotential hρ hc hw.locallyIntegrable hχ.isTest
  have hM : HasSum (fun i => Y.occupation i * M i) Mcut := by
    simpa only [one_mul] using hasSum_cutPotential hρ hc (locallyIntegrable_const (1 : ℝ)) hχ.isTest
  have hS0 : ∀ i, 0 ≤ S i := by
    intro i
    by_cases hi : Y.occupation i = 0
    · simp [S, hi]
    · exact mul_nonneg (Y.occupation_nonneg i)
        (complex_shifted_form_nonneg hw (hg i hi).1.memLp (hg i hi).2)
  have hSup : ∀ i, S i ≤ Y.occupation i * e i + Y.occupation i * (shift + B / 2) := by
    intro i
    by_cases hi : Y.occupation i = 0
    · simp [S, hi]
    · have hle := complex_shifted_form_le_of_cut hw (Y.memLp i hi) (he i hi) hχ
        (hg i hi).1.memLp (hg i hi).2
      simp only [Y.integral_norm_sq_orbital hi, mul_one] at hle
      change K i + V i + shift * M i ≤ e i + shift + B / 2 at hle
      unfold S
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hle.trans_eq (by ring)) (Y.occupation_nonneg i)
  have hUpper := hs.add (Y.trace.mul_right (shift + B / 2))
  have hS := (hUpper.summable.of_nonneg_of_le hS0 hSup).hasSum
  let U := (∑' i, S i) - P - shift * Mcut
  have hK : HasSum (fun i => Y.occupation i * K i) U :=
    ((hS.sub hV).sub (hM.mul_left shift)).congr_fun fun i => by
      dsimp [S]
      ring
  have hF : HasSum (fun i => Y.occupation i * (K i + V i)) (U + P) :=
    (hK.add hV).congr_fun fun i => by ring
  refine ⟨U, Y.localizedKineticTrace_eq (fun i hi => (hg i hi).1) hK,
    complexLocalizedFormTrace_eq hw (fun i hi => (hg i hi).1.memLp)
      (fun i hi => (hg i hi).2) hF, ?_⟩
  have hbound := hasSum_le hSup hS hUpper
  change U + P + shift * Mcut ≤ E + shift * N + B / 2 * N
  dsimp [U]
  linarith

private theorem integrable_density_of_hasDensity (hρ : Y.HasDensity ρ) : Integrable ρ := by
  let f := fun i x => Y.occupation i * ‖Y.orbital i x‖ ^ 2
  have hf : ∀ i, Integrable (f i) := by
    intro i
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · exact ((Y.memLp i hi).integrable_norm_pow two_ne_zero).const_mul _
  have hfI : ∀ i, (∫ x, ‖f i x‖) = Y.occupation i := by
    intro i
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · simp [f, Real.norm_of_nonneg (mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)),
        integral_const_mul, Y.integral_norm_sq_orbital hi]
  obtain ⟨σ, hσ, hs, -⟩ := exists_integrable_hasSum hf (by simpa only [hfI] using Y.trace.summable)
  refine hσ.congr ?_
  filter_upwards [hs, hρ] with x hx hy
  exact hx.unique hy

/-- The original complex form gives the upper limit under an exhausting cosine cutoff. -/
theorem limsup_localizedComplexFormTrace_le (hρ : Y.HasDensity ρ) (hc : Continuous ρ)
    (hw : InClosableClass ℝ w) (hE : Y.HasEnergy w E)
    {θ : ℕ → R3 → ℝ} {B : ℕ → ℝ} (hχ : ∀ k, IsCosCutoff (θ k) (B k))
    (hθ : ∀ x, ∀ᶠ k in atTop, θ k x = 0) (hB : Tendsto B atTop (𝓝 0)) :
    limsup (fun k => Y.localizedFormTrace w (fun x => Real.cos (θ k x))) atTop ≤ (E : EReal) := by
  let shift := (formDataOfInC2 w hw).shift
  let M := fun k => ∫ x, Real.cos (θ k x) ^ 2 * ρ x
  have hM : Tendsto M atTop (𝓝 N) := by
    rw [← Y.integral_density hρ]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖)
      (fun k => (((hχ k).isTest.smooth.continuous.pow 2).mul hc).aestronglyMeasurable)
      (integrable_density_of_hasDensity hρ).norm (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by nlinarith [Real.sin_sq_add_cos_sq (θ k x), sq_nonneg (Real.sin (θ k x))])
    · exact tendsto_const_nhds.congr' ((hθ x).mono fun k hk => by simp [hk])
  have hbound : Tendsto (fun k => E + B k / 2 * N + shift * (N - M k)) atTop (𝓝 E) := by
    simpa using (((hB.div_const 2).mul_const N).const_add E).add
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => N) atTop (𝓝 N)).sub hM).const_mul shift)
  refine le_trans (limsup_le_limsup (.of_forall fun k => ?_))
    (EReal.tendsto_coe.mpr hbound).limsup_eq.le
  obtain ⟨U, -, hform, hle⟩ := exists_complex_cut_traceValues hρ hc hw hE (hχ k)
  rw [hform]
  apply EReal.coe_le_coe_iff.mpr
  change U + (∫ x, w x * (Real.cos (θ k x) ^ 2 * ρ x)) + shift * M k ≤ _ at hle
  linarith

end MolecularGround.Fractional.DensityMatrix
