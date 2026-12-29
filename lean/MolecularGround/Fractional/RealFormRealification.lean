module

public import MolecularGround.Fractional.ComplexCutoffParts
public import MolecularGround.Fractional.GroundTransfer

/-!
# Realification of finite form trials

Apply the real matrix construction directly in the shifted form completion.
Neither an unshifted potential integral nor a finite kinetic trace is needed.
-/

open MeasureTheory UniformSpace
open scoped InnerProductSpace

public section

namespace MolecularGround.Fractional.DensityMatrix

variable {N : ℝ} (Y : DensityMatrix ℂ N) {v : R3 → ℝ} {E : ℝ}

/-- The weighted real and imaginary components in the form completion. -/
private lemma part_form_vectors (hw : InClosableClass ℝ v) (hE : Y.HasEnergy v E) :
    let d := formDataOfInC2 v hw
    ∃ p : ℕ ⊕ ℕ → Completion d.Test,
      (∀ j, d.formEmbed (p j) =ᵐ[volume] Y.part j) ∧
      HasSum (fun j => ‖p j‖ ^ 2) (E + d.shift * N) := by
  obtain ⟨e, he, hs⟩ := hE
  let d := formDataOfInC2 v hw
  have hparts (i : ℕ) : ∃ r s : Completion d.Test,
      d.formEmbed r =ᵐ[volume] Y.part (.inl i) ∧ d.formEmbed s =ᵐ[volume] Y.part (.inr i) ∧
      ‖r‖ ^ 2 + ‖s‖ ^ 2 = Y.occupation i * e i + d.shift * Y.occupation i := by
    by_cases hi : Y.occupation i = 0
    · refine ⟨0, 0, ?_, ?_, by simp [hi]⟩
      · rw [map_zero, Y.part_eq_zero (j := .inl i) hi]
        exact Lp.coeFn_zero _ _ _
      · rw [map_zero, Y.part_eq_zero (j := .inr i) hi]
        exact Lp.coeFn_zero _ _ _
    obtain ⟨r, s, hr, hs', hv⟩ :=
      closedForm_real_imaginary_vectors hw (Y.memLp i hi) (he i hi)
    refine ⟨√(Y.occupation i) • r, √(Y.occupation i) • s, ?_, ?_, ?_⟩
    · rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans
        (hr.mono fun x hx => congrArg (fun a => √(Y.occupation i) • a) hx)
    · rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans
        (hs'.mono fun x hx => congrArg (fun a => √(Y.occupation i) • a) hx)
    · rw [Y.integral_norm_sq_orbital hi, mul_one] at hv
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Y.occupation_nonneg i)]
      rw [← mul_add, hv, mul_add, mul_comm _ d.shift]
  choose r s hr hs' hv using hparts
  refine ⟨Sum.elim r s, Sum.rec hr hs', ?_⟩
  have hsum : HasSum (fun i => ‖r i‖ ^ 2 + ‖s i‖ ^ 2) (E + d.shift * N) :=
    (hs.add (Y.trace.mul_left d.shift)).congr_fun hv
  have h1 : Summable fun i => ‖r i‖ ^ 2 := hsum.summable.of_nonneg_of_le
    (fun _ => sq_nonneg _) fun _ => le_add_of_nonneg_right (sq_nonneg _)
  have h2 : Summable fun i => ‖s i‖ ^ 2 := hsum.summable.of_nonneg_of_le
    (fun _ => sq_nonneg _) fun _ => le_add_of_nonneg_left (sq_nonneg _)
  rw [hsum.unique (h1.hasSum.add h2.hasSum)]
  exact h1.hasSum.sum h2.hasSum

/-- Replace a complex finite-energy trial by a real matrix at the same
trace and form energy. Its density is preserved whenever prescribed. -/
theorem exists_real_energy (hw : InClosableClass ℝ v) (hE : Y.HasEnergy v E) :
    ∃ X : DensityMatrix ℝ N, X.HasEnergy v E ∧ ∀ ρ, Y.HasDensity ρ → X.HasDensity ρ := by
  let d := formDataOfInC2 v hw
  obtain ⟨p, hp, hpsum⟩ := Y.part_form_vectors hw hE
  change ∀ j, d.formEmbed (p j) =ᵐ[volume] Y.part j at hp
  change HasSum (fun j => ‖p j‖ ^ 2) (E + d.shift * N) at hpsum
  have himp : ∀ j (f : Lp ℝ 2 (volume : Measure R3)),
      ⟪d.formEmbed (p j), f⟫_ℝ = ∫ x, Y.part j x * f x := fun j f => by
    rw [inner_eq_integral_of_ae (hp j) .rfl]
    simp only [Real.inner_apply]
  have hno : ∀ f : Lp ℝ 2 (volume : Measure R3), ‖f‖ ^ 2 = ∫ x, f x ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae .rfl .rfl]
    simp only [Real.inner_apply, ← sq]
  have hN : ∑' j, ‖d.formEmbed (p j)‖ ^ 2 = N := by
    rw [← Y.hasSum_integral_part_sq.tsum_eq]
    refine tsum_congr fun j => (hno _).trans (integral_congr_ae ?_)
    filter_upwards [hp j] with x hx
    rw [hx]
  obtain ⟨η, e, he, hsum, hd⟩ := exists_densityMatrix_of_vectors d.formEmbed
    d.formEmbed_injective hpsum.summable
    (m := 0) (α := Fin.elim0) (β := Fin.elim0) (by simpa using hN) fun f => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, himp, hno f]
      exact ⟨tsum_nonneg fun _ => sq_nonneg _, Y.tsum_integral_part_mul_sq_le (Lp.memLp f)⟩
  have hnorm : HasSum (fun i => η.occupation i * ‖e i‖ ^ 2) (E + d.shift * N) := by
    have h := hasSum_norm_sq_map hpsum.summable hsum (.id ℝ (Completion d.Test))
    rw [← hpsum.tsum_eq]
    simp [norm_smul, mul_pow, Real.sq_sqrt (η.occupation_nonneg _)] at h
    exact h
  refine ⟨η, ⟨fun i => ‖e i‖ ^ 2 - d.shift, fun i hi => ?_, ?_⟩, fun ρ hρ => ?_⟩
  · have h := d.closureValue_of_domain (η.memLp i hi) (y := e i)
      (Lp.ext ((he i hi).trans (η.memLp i hi).coeFn_toLp.symm))
    rw [← integral_norm_sq_eq_norm_toLp, η.integral_norm_sq_orbital hi, mul_one] at h
    exact h
  · have h := hnorm.sub (η.trace.mul_left d.shift)
    rw [add_sub_cancel_right] at h
    exact h.congr_fun fun i => by ring
  · simpa using hd ρ (by
      filter_upwards [Y.hasDensity_part hρ, ae_all_iff.2 hp] with x hρx hpx
      simpa only [hpx] using hρx)

variable {X : DensityMatrix ℝ N}

theorem HasDensity.toComplex {ρ : R3 → ℝ} (h : X.HasDensity ρ) :
    X.toComplex.HasDensity ρ := by
  filter_upwards [h] with x hx
  exact hx.congr_fun fun i => by simp only [DensityMatrix.toComplex, Complex.norm_real]

/-- Real ground filling is minimal against all complex finite-form trials. -/
theorem IsGround.toComplex (h : X.IsGround v) (hw : InClosableClass ℝ v) :
    X.toComplex.IsGround v := by
  obtain ⟨E, hE, hmin⟩ := h
  refine ⟨E, hE.toComplex, fun Z F hF => ?_⟩
  obtain ⟨η, hη, -⟩ := Z.exists_real_energy hw hF
  exact hmin η F hη

end MolecularGround.Fractional.DensityMatrix
