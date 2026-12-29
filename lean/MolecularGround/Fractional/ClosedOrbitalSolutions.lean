module

public import MolecularGround.Fractional.ComplexCutoffParts
public import MolecularGround.Fractional.InverseStatements
public import MolecularGround.Proofs.OrbitalEquationsGiveGround

/-!
# From the local orbital equation to the complex closed-form equation

Polarize in the completed real form space and subtract the shift. The
imaginary part of a complex test contributes equally to the two values.
-/

open MeasureTheory UniformSpace
open scoped InnerProductSpace

public section

namespace MolecularGround.Fractional

variable {v φ : R3 → ℝ} {dφ : Fin 3 → R3 → ℝ} {ε : ℝ}

private theorem real_polarization (h : IsOrbitalSolution v φ dφ ε)
    (hv : InClosableClass ℝ v) {a : R3 → ℝ} (ha : IsTest a) :
    ∃ P M : ℝ, HasClosedFormValue v (φ + a) P ∧ HasClosedFormValue v (φ - a) M ∧
      P - M = 4 * ε * ∫ x, a x * φ x := by
  let d := formDataOfInC2 v hv
  let t : d.Test := ⟨a, ha⟩
  have hf := h.hasH1Gradient.memLp
  obtain ⟨y, hy, -⟩ := d.domain_of_closureValue hf (h.hasClosedFormValue hv)
  have ht : d.formEmbed (t : Completion d.Test) = ha.memLp.toLp a := d.formEmbed_coe t
  have hp := d.closureValue_of_domain (hf.add ha.memLp) (y := y + t) (by
    rw [map_add, hy, ht, hf.toLp_add ha.memLp])
  have hm := d.closureValue_of_domain (hf.sub ha.memLp) (y := y - t) (by
    rw [map_sub, hy, ht, hf.toLp_sub ha.memLp])
  refine ⟨_, _, hp, hm, ?_⟩
  have ha' := IsLocalH1.of_contDiff ha.smooth (Ω := Set.univ)
  have he := d.inner_test h.isLocalH1 (hy ▸ hf.coeFn_toLp) t
  have hi := (integral_formDensity hv.locallyIntegrable (-d.shift) ha' ha.compact
    h.isLocalH1).2
  have hq := he.trans hi
  rw [h.equation _ _ ha' ha.compact] at hq
  have hl : ⟪hf.toLp φ, ha.memLp.toLp a⟫_ℝ = ∫ x, a x * φ x := by
    rw [inner_eq_integral_of_ae hf.coeFn_toLp ha.memLp.coeFn_toLp]
    simp only [Real.inner_apply, mul_comm (a _)]
  rw [hf.toLp_add ha.memLp, hf.toLp_sub ha.memLp, norm_add_sq_real, norm_sub_sq_real,
    norm_add_sq_real, norm_sub_sq_real, hq, hl]
  ring

private theorem test_neg_pair (hv : InClosableClass ℝ v) {a : R3 → ℝ} (ha : IsTest a) :
    ∃ E, HasClosedFormValue v a E ∧ HasClosedFormValue v (-a) E := by
  let d := formDataOfInC2 v hv
  let t : d.Test := ⟨a, ha⟩
  have ht : d.formEmbed (t : Completion d.Test) = ha.memLp.toLp a := d.formEmbed_coe t
  refine ⟨_, d.closureValue_of_domain ha.memLp ht, ?_⟩
  have hm := d.closureValue_of_domain ha.memLp.neg (y := -(t : Completion d.Test)) (by
    rw [map_neg, ht, ha.memLp.toLp_neg])
  rw [ha.memLp.toLp_neg, norm_neg, norm_neg] at hm
  exact hm

/-- A normalized real solution is a closed-form eigenvector for arbitrary
complex core tests. -/
theorem isFormEigenvector_of_orbitalSolution (h : IsOrbitalSolution v φ dφ ε)
    (hv : InClosableClass ℝ v) (hn : (∫ x, φ x ^ 2) = 1) :
    IsFormEigenvector v (fun x => (φ x : ℂ)) ε := by
  have hφ := h.hasH1Gradient.memLp
  have hC : MemLp (fun x => (φ x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hφ
  have hval := h.hasClosedFormValue hv
  rw [hn, mul_one] at hval
  refine ⟨hval.ofReal hφ, fun f hf => ?_⟩
  obtain ⟨P, M, hp, hm, he⟩ := real_polarization h hv (hf.clm Complex.reCLM)
  obtain ⟨I, hi, hn'⟩ := test_neg_pair hv (hf.clm Complex.imCLM)
  refine ⟨P + I, M + I, closedFormValue_of_real_imaginary hv.locallyIntegrable
    (hC.add hf.memLp) ?_ ?_, closedFormValue_of_real_imaginary hv.locallyIntegrable
    (hC.sub hf.memLp) ?_ ?_, ?_⟩
  · simpa [Complex.reCLM_apply, Pi.add_def] using hp
  · simpa using hi
  · simpa [Complex.reCLM_apply, Pi.sub_def] using hm
  · simpa [Pi.neg_def] using hn'
  · simpa [RCLike.inner_apply, Complex.mul_re] using he

end MolecularGround.Fractional
