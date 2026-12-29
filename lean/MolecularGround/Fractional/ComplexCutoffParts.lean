module

public import MolecularGround.Fractional.FormClipping

public import MolecularGround.Analysis.Factors
public import MolecularGround.Fractional.OneBody
/-!
# Complex orbitals under compact cutoffs

The closed form splits into real and imaginary parts before localization.
Clipping each part gives the Sobolev gradient of the original cut orbital,
even when the uncut orbital has no finite kinetic witness.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private def imaginaryEmbed : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM

@[simp] private lemma imaginaryEmbed_apply (r : ℝ) : imaginaryEmbed r = Complex.I * (r : ℂ) := rfl

private lemma tendstoL2_add {u v : ℕ → R3 → ℂ} {f g : R3 → ℂ}
    (hu : TendstoL2 u f) (hv : TendstoL2 v g) :
    TendstoL2 (fun k => u k + v k) (f + g) := by
  have h := hu.add hv
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  rw [show u k + v k - (f + g) = (u k - f) + (v k - g) by abel]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma potentialForm_of_parts {w : R3 → ℝ} (hw : LocallyIntegrable w volume)
    {r i : R3 → ℝ} (hr : IsTest r) (hi : IsTest i) :
    potentialForm w (fun x => (r x : ℂ) + imaginaryEmbed (i x)) =
      potentialForm w r + potentialForm w i := by
  have hrc := hr.clm Complex.ofRealCLM
  have hic := hi.clm imaginaryEmbed
  have ht : IsTest (fun x => (r x : ℂ) + imaginaryEmbed (i x)) :=
    ⟨hrc.smooth.add hic.smooth, hrc.compact.add hic.compact⟩
  simpa [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] using
    potentialForm_re_im w hw ht

/-- Recombine the two closed real forms without assuming a global kinetic witness. -/
theorem closedFormValue_of_real_imaginary {w : R3 → ℝ} (hw : LocallyIntegrable w volume)
    {f : R3 → ℂ} (hf : MemLp f 2 volume) {E F : ℝ}
    (hr : HasClosedFormValue w (fun x => (f x).re) E)
    (hi : HasClosedFormValue w (fun x => (f x).im) F) :
    HasClosedFormValue w f (E + F) := by
  obtain ⟨r, hrc, hrl, hre⟩ := hr
  obtain ⟨i, hic, hil, hie⟩ := hi
  let u := fun k x => (r k x : ℂ) + imaginaryEmbed (i k x)
  have hu : ∀ k, IsTest (u k) := fun k => by
    have h₁ := (hrc.1 k).clm Complex.ofRealCLM
    have h₂ := (hic.1 k).clm imaginaryEmbed
    exact ⟨h₁.smooth.add h₂.smooth, h₁.compact.add h₂.compact⟩
  refine ⟨u, ⟨hu, ?_⟩, ?_, ?_⟩
  · have h := hrc.2.add hic.2
    rw [add_zero] at h
    refine h.congr fun p => ?_
    rw [← potentialForm_of_parts hw (isTest_sub (hrc.1 p.1) (hrc.1 p.2))
      (isTest_sub (hic.1 p.1) (hic.1 p.2))]
    congr 1
    funext x
    simp only [u, Pi.sub_apply, Complex.ofReal_sub, map_sub]
    abel
  · have h₁ := hrl.clm Complex.ofRealCLM (fun z => (Complex.norm_real z).le)
      (fun k => (hrc.1 k).memLp) (Complex.reCLM.comp_memLp' hf)
    have h₂ := hil.clm imaginaryEmbed (fun z => by simp)
      (fun k => (hic.1 k).memLp) (Complex.imCLM.comp_memLp' hf)
    have hfg : (fun x => Complex.ofRealCLM (f x).re) +
        (fun x => imaginaryEmbed (f x).im) = f := by
      funext x
      simpa [Pi.add_apply, mul_comm] using Complex.re_add_im (f x)
    exact hfg ▸ tendstoL2_add h₁ h₂
  · exact (hre.add hie).congr fun k => (potentialForm_of_parts hw (hrc.1 k) (hic.1 k)).symm

/-- The real and imaginary form witnesses of an original complex orbital. -/
theorem closedForm_real_imaginary_vectors {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {f : R3 → ℂ} {E : ℝ} (hf : MemLp f 2 volume) (hE : HasClosedFormValue w f E) :
    let d := formDataOfInC2 w hw
    ∃ r i : UniformSpace.Completion d.Test,
      d.formEmbed r =ᵐ[volume] (fun x => (f x).re) ∧
      d.formEmbed i =ᵐ[volume] (fun x => (f x).im) ∧
      ‖r‖ ^ 2 + ‖i‖ ^ 2 = E + d.shift * ∫ x, ‖f x‖ ^ 2 := by
  let d := formDataOfInC2 w hw
  obtain ⟨Er, Ei, hr, hi, hsum⟩ := hE.re_im hw hf
  have hfr : MemLp (fun x => (f x).re) 2 volume := Complex.reCLM.comp_memLp' hf
  have hfi : MemLp (fun x => (f x).im) 2 volume := Complex.imCLM.comp_memLp' hf
  obtain ⟨r, hr', -⟩ := d.domain_of_closureValue hfr hr
  obtain ⟨i, hi', -⟩ := d.domain_of_closureValue hfi hi
  refine ⟨r, i, hr' ▸ hfr.coeFn_toLp, hi' ▸ hfi.coeFn_toLp, ?_⟩
  have hnorm : (∫ x, (f x).re ^ 2) + (∫ x, (f x).im ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
    rw [← integral_add hfr.integrable_sq hfi.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_im (f x)).symm)
  linear_combination d.norm_sq_of_closureValue hfr hr hr' +
    d.norm_sq_of_closureValue hfi hi hi' + hsum + d.shift * hnorm

/-- The shift chosen in the real form data also makes the complex form nonnegative. -/
theorem complex_shifted_form_nonneg {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {f : R3 → ℂ} {E : ℝ} (hf : MemLp f 2 volume) (hE : HasClosedFormValue w f E) :
    0 ≤ E + (formDataOfInC2 w hw).shift * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨r, i, -, -, h⟩ := closedForm_real_imaginary_vectors hw hf hE
  rw [← h]
  positivity

/-- Continuous density locally bounds every occupied orbital at real trace. -/
theorem DensityMatrix.HasDensity.locallyMemLp_orbital {𝕜 : Type} [RCLike 𝕜] {N : ℝ}
    {Y : DensityMatrix 𝕜 N} {ρ : R3 → ℝ} (hρ : Y.HasDensity ρ) (hc : Continuous ρ)
    {i : ℕ} (hi : Y.occupation i ≠ 0) : LocallyMemLp Set.univ (Y.orbital i) ∞ := by
  have hp : 0 < Y.occupation i := (Y.occupation_nonneg i).lt_of_ne' hi
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound (Y.memLp i hi).aestronglyMeasurable.restrict
    √((Y.occupation i)⁻¹ * C) ((ae_restrict_iff' hK.measurableSet).2 ?_)
  filter_upwards [hρ] with x hx hxK
  have hh : ‖Y.orbital i x‖ ^ 2 ≤ (Y.occupation i)⁻¹ * C := by
    rw [le_inv_mul_iff₀ hp]
    exact (le_hasSum hx i fun j _ => mul_nonneg (Y.occupation_nonneg j) (sq_nonneg _)).trans
      ((le_abs_self _).trans (hC x hxK))
  simpa only [abs_of_nonneg (norm_nonneg _)] using Real.abs_le_sqrt hh

/-- Clipping the two real components yields a gradient of the actual complex cut orbital. -/
theorem hasH1Gradient_complex_cut_of_form {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {f : R3 → ℂ} {E : ℝ} (hf : MemLp f 2 volume) (hE : HasClosedFormValue w f E)
    (hb : LocallyMemLp Set.univ f ∞) {θ : R3 → ℝ} {B : ℝ} (hχ : IsCosCutoff θ B) :
    ∃ g, HasH1Gradient (fun x => Real.cos (θ x) • f x) g := by
  let d := formDataOfInC2 w hw
  obtain ⟨r, i, hr, hi, -⟩ := closedForm_real_imaginary_vectors hw hf hE
  obtain ⟨gr, hgr⟩ := hasH1Gradient_cut_of_form d hχ hr (hb.clm Complex.reCLM)
  obtain ⟨gi, hgi⟩ := hasH1Gradient_cut_of_form d hχ hi (hb.clm Complex.imCLM)
  refine ⟨fun j x => (gr j x : ℂ) + imaginaryEmbed (gi j x), ?_⟩
  have hcut : (fun x => Real.cos (θ x) • f x) =
      (fun x => Complex.ofRealCLM (Real.cos (θ x) * (f x).re)) +
      (fun x => imaginaryEmbed (Real.cos (θ x) * (f x).im)) := by
    funext x
    simp only [Pi.add_apply, Complex.ofRealCLM_apply, imaginaryEmbed_apply, Complex.ofReal_mul,
      Complex.real_smul]
    rw [mul_left_comm Complex.I, ← mul_add, mul_comm Complex.I, Complex.re_add_im]
  rw [hcut]
  exact (hgr.clm Complex.ofRealCLM).add (hgi.clm imaginaryEmbed)

/-- Real/imaginary kinetic energies recombine with the original occupation weight. -/
theorem weighted_kinetic_complex_parts (a : ℝ) (g : Fin 3 → R3 → ℂ)
    (hg : ∀ j, MemLp (g j) 2 volume) :
    a * (1 / 2 * ∫ x, ∑ j, ‖g j x‖ ^ 2) =
      a * (1 / 2 * ∫ x, ∑ j, (g j x).re ^ 2) + a * (1 / 2 * ∫ x, ∑ j, (g j x).im ^ 2) := by
  simp only [norm_sq_eq_re_im, Finset.sum_add_distrib]
  have hr : Integrable fun x => ∑ j, (g j x).re ^ 2 :=
    integrable_finsetSum _ fun j _ => (Complex.reCLM.comp_memLp' (hg j)).integrable_sq
  have hi : Integrable fun x => ∑ j, (g j x).im ^ 2 :=
    integrable_finsetSum _ fun j _ => (Complex.imCLM.comp_memLp' (hg j)).integrable_sq
  rw [integral_add hr hi]
  ring

/-- A bounded complex Sobolev function on compact support has the integral closed-form value. -/
theorem complexClosedFormValue_of_compact {w : R3 → ℝ} (hw : LocallyIntegrable w volume)
    {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg : HasH1Gradient f g)
    (hb : LocallyMemLp Set.univ f ∞) (hc : HasCompactSupport f) :
    Integrable (fun x => w x * ‖f x‖ ^ 2) ∧
      HasClosedFormValue w f (1 / 2 * (∫ x, ∑ j, ‖g j x‖ ^ 2) + ∫ x, w x * ‖f x‖ ^ 2) := by
  have hr := IsLocalH1.of_hasH1Gradient (hg.clm Complex.reCLM) (hb.clm Complex.reCLM)
  have hi := IsLocalH1.of_hasH1Gradient (hg.clm Complex.imCLM) (hb.clm Complex.imCLM)
  have hcr := hc.comp_left (g := Complex.re) Complex.zero_re
  have hci := hc.comp_left (g := Complex.im) Complex.zero_im
  have hR := hr.hasClosedFormValue hw hcr
  have hI := hi.hasClosedFormValue hw hci
  have hpr := integrable_mul_of_bounded hw ((hr.mul isOpen_univ hr).memLp_top hcr.mul_right) hcr.mul_right
  have hpi := integrable_mul_of_bounded hw ((hi.mul isOpen_univ hi).memLp_top hci.mul_right) hci.mul_right
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, ← sq] at hpr hpi hR hI
  have hpot : (fun x => w x * ‖f x‖ ^ 2) =
      fun x => w x * (f x).re ^ 2 + w x * (f x).im ^ 2 := by
    funext x
    rw [norm_sq_eq_re_im, mul_add]
  refine ⟨hpot ▸ hpr.add hpi, ?_⟩
  have hkin := weighted_kinetic_complex_parts 1 g hg.memLp_gradient
  simp only [one_mul] at hkin
  rw [hkin, hpot, integral_add hpr hpi]
  convert closedFormValue_of_real_imaginary hw hg.memLp hR hI using 1; abel

/-- The cut of an original complex form-domain orbital has both finite kinetic and integral form values. -/
theorem complex_cut_integral_form {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {f : R3 → ℂ} {E : ℝ} (hf : MemLp f 2 volume) (hE : HasClosedFormValue w f E)
    (hb : LocallyMemLp Set.univ f ∞) {θ : R3 → ℝ} {B : ℝ} (hχ : IsCosCutoff θ B) :
    ∃ g, HasH1Gradient (fun x => Real.cos (θ x) • f x) g ∧
      Integrable (fun x => w x * ‖Real.cos (θ x) • f x‖ ^ 2) ∧
      HasClosedFormValue w (fun x => Real.cos (θ x) • f x)
        (1 / 2 * (∫ x, ∑ j, ‖g j x‖ ^ 2) + ∫ x, w x * ‖Real.cos (θ x) • f x‖ ^ 2) := by
  obtain ⟨g, hg⟩ := hasH1Gradient_complex_cut_of_form hw hf hE hb hχ
  have hbcut : MemLp (fun x => Real.cos (θ x) • f x) ∞ volume :=
    hb.memLp_smul hχ.isTest.smooth.continuous hχ.isTest.compact (Set.subset_univ _)
  have hc : HasCompactSupport (fun x => Real.cos (θ x) • f x) :=
    .intro hχ.isTest.compact.isCompact fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  exact ⟨g, hg, complexClosedFormValue_of_compact hw.locallyIntegrable hg (.of_memLp hbcut) hc⟩

/-- The shifted form of the original complex cut orbital obeys the cosine cutoff bound. -/
theorem complex_shifted_form_le_of_cut {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {f : R3 → ℂ} {E Ecut : ℝ} (hf : MemLp f 2 volume) (hE : HasClosedFormValue w f E)
    {θ : R3 → ℝ} {B : ℝ} (hχ : IsCosCutoff θ B)
    (hfcut : MemLp (fun x => Real.cos (θ x) • f x) 2 volume)
    (hEcut : HasClosedFormValue w (fun x => Real.cos (θ x) • f x) Ecut) :
    let shift := (formDataOfInC2 w hw).shift
    Ecut + shift * (∫ x, ‖Real.cos (θ x) • f x‖ ^ 2) ≤
      E + shift * (∫ x, ‖f x‖ ^ 2) + B / 2 * (∫ x, ‖f x‖ ^ 2) := by
  let d := formDataOfInC2 w hw
  obtain ⟨r, i, hr, hi, hq⟩ := closedForm_real_imaginary_vectors hw hf hE
  obtain ⟨s, j, hs, hj, hqcut⟩ := closedForm_real_imaginary_vectors hw hfcut hEcut
  have hsr : d.formEmbed s =ᵐ[volume] fun x => Real.cos (θ x) * d.formEmbed r x := by
    filter_upwards [hs, hr] with x h₁ h₂
    rw [h₂, h₁]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hji : d.formEmbed j =ᵐ[volume] fun x => Real.cos (θ x) * d.formEmbed i x := by
    filter_upwards [hj, hi] with x h₁ h₂
    rw [h₂, h₁]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hrnorm : ‖d.formEmbed r‖ ^ 2 = ∫ x, (f x).re ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hr hr]
    simp only [Real.inner_apply, ← sq]
  have hinorm : ‖d.formEmbed i‖ ^ 2 = ∫ x, (f x).im ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hi hi]
    simp only [Real.inner_apply, ← sq]
  have hnorm : ‖d.formEmbed r‖ ^ 2 + ‖d.formEmbed i‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    have hfr : MemLp (fun x => (f x).re) 2 volume := Complex.reCLM.comp_memLp' hf
    have hfi : MemLp (fun x => (f x).im) 2 volume := Complex.imCLM.comp_memLp' hf
    rw [hrnorm, hinorm, ← integral_add hfr.integrable_sq hfi.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_im (f x)).symm)
  change Ecut + d.shift * _ ≤ E + d.shift * _ + B / 2 * _
  rw [← hqcut, ← hq, ← hnorm]
  linarith [d.norm_sq_le_of_cut hχ hsr, d.norm_sq_le_of_cut hχ hji]

end MolecularGround.Fractional
