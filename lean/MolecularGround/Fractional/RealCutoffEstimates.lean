module

public import MolecularGround.Fractional.FormClipping

/-!
# Localizing a countable family in a real form domain

Occupations may be absorbed into the vectors. The family need not be orthogonal.
Subtract the common compact potential sum only after proving summability of the
nonnegative shifted form values.
-/

open MeasureTheory UniformSpace
open scoped ENNReal

public section

namespace MolecularGround.Fractional

variable {ι : Type} [Countable ι] {f : ι → R3 → ℝ} {ρ : R3 → ℝ}

/-- The potential sum of a cut real family depends only on its total density. -/
lemma hasSum_real_cutPotential {v χ : R3 → ℝ}
    (hf : ∀ i, MemLp (f i) 2 volume) (hc : Continuous ρ)
    (hρ : ∀ᵐ x, HasSum (fun i => f i x ^ 2) (ρ x))
    (hv : LocallyIntegrable v volume) (hχ : IsTest χ) :
    HasSum (fun i => ∫ x, v x * (χ x * f i x) ^ 2)
      (∫ x, v x * (χ x ^ 2 * ρ x)) := by
  have hs : ∀ᵐ x, HasSum (fun i => v x * (χ x * f i x) ^ 2)
      (v x * (χ x ^ 2 * ρ x)) := hρ.mono fun x hx => by
    simpa only [mul_pow] using (hx.mul_left (χ x ^ 2)).mul_left (v x)
  have hI : Integrable fun x => v x * (χ x ^ 2 * ρ x) :=
    (hv.integrable_smul_left_of_hasCompactSupport ((hχ.smooth.continuous.pow 2).mul hc)
      (HasCompactSupport.intro hχ.compact.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])).congr (ae_of_all _ fun x => mul_comm _ _)
  refine hasSum_integral_of_dominated_convergence (fun i x => ‖v x * (χ x * f i x) ^ 2‖)
    (fun i => ?_) (fun i => ae_of_all _ fun x => le_rfl)
    (hs.mono fun x hx => hx.summable.norm) (hI.norm.congr ?_) hs
  · exact hv.aestronglyMeasurable.mul ((hχ.smooth.continuous.aestronglyMeasurable.mul
      (hf i).aestronglyMeasurable).pow 2)
  · filter_upwards [hρ] with x hx
    simp only [mul_pow, norm_mul, Real.norm_of_nonneg (sq_nonneg _), tsum_mul_left,
      hx.tsum_eq, Real.norm_of_nonneg (hx.nonneg fun i => sq_nonneg _)]

omit [Countable ι] in
private lemma locally_bounded_of_sq_sum (hf : ∀ i, MemLp (f i) 2 volume) (hc : Continuous ρ)
    (hρ : ∀ᵐ x, HasSum (fun i => f i x ^ 2) (ρ x)) (i : ι) :
    LocallyMemLp Set.univ (f i) ∞ := by
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound (hf i).aestronglyMeasurable.restrict √C
    ((ae_restrict_iff' hK.measurableSet).2 ?_)
  filter_upwards [hρ] with x hx hxK
  exact Real.abs_le_sqrt ((le_hasSum hx i fun j _ => sq_nonneg _).trans
    ((le_abs_self _).trans (hC x hxK)))

/-- The cut family has finite kinetic energy. Its sum plus the shifted potential
term is bounded by the original shifted form sum and the localization error. -/
theorem exists_real_cut_kinetic (d : RealFormData)
    {θ : R3 → ℝ} {B N S : ℝ} {y : ι → Completion d.Test}
    (h : IsCosCutoff θ B) (hc : Continuous ρ)
    (hρ : ∀ᵐ x, HasSum (fun i => f i x ^ 2) (ρ x))
    (hy : ∀ i, d.formEmbed (y i) =ᵐ[volume] f i)
    (hN : HasSum (fun i => ∫ x, f i x ^ 2) N) (hS : HasSum (fun i => ‖y i‖ ^ 2) S) :
    ∃ (g : ι → Fin 3 → R3 → ℝ) (U : ℝ),
      (∀ i, HasH1Gradient (fun x => Real.cos (θ x) * f i x) (g i)) ∧
      HasSum (fun i => 1 / 2 * ∫ x, ∑ a, g i a x ^ 2) U ∧
      U + (∫ x, (d.v x + d.shift) * (Real.cos (θ x) ^ 2 * ρ x)) ≤ S + B / 2 * N := by
  have hf : ∀ i, MemLp (f i) 2 volume := fun i => (Lp.memLp _).ae_eq (hy i)
  have hb := locally_bounded_of_sq_sum hf hc hρ
  choose g hg using fun i => hasH1Gradient_cut_of_form d h (hy i) (hb i)
  have hl := fun i => IsLocalH1.of_hasH1Gradient (hg i) (LocallyMemLp.of_memLp
    ((hb i).memLp_smul h.isTest.smooth.continuous h.isTest.compact (Set.subset_univ _))
      (Ω := Set.univ))
  choose z hz _ using fun i => d.domain_of_closureValue (hg i).memLp
    ((hl i).hasClosedFormValue d.locallyIntegrable h.hasCompactSupport)
  have hle : ∀ i, ‖z i‖ ^ 2 ≤ ‖y i‖ ^ 2 + B / 2 * ∫ x, f i x ^ 2 := fun i => by
    have hz' : d.formEmbed (z i) =ᵐ[volume] fun x => Real.cos (θ x) * d.formEmbed (y i) x := by
      rw [hz i]
      exact (hg i).memLp.coeFn_toLp.trans ((hy i).symm.mono fun x hx => by simp only [hx])
    have h1 := d.norm_sq_le_of_cut h hz'
    rw [show d.formEmbed (y i) = (hf i).toLp _ from Lp.ext
      ((hy i).trans (hf i).coeFn_toLp.symm), ← integral_norm_sq_eq_norm_toLp] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have ht := hS.add (hN.mul_left (B / 2))
  have hs := ht.summable.of_nonneg_of_le (fun i => sq_nonneg ‖z i‖) hle
  have hv := d.locallyIntegrable.add (locallyIntegrable_const d.shift)
  have hp := hasSum_real_cutPotential hf hc hρ hv h.isTest
  refine ⟨g, _, hg, (hs.hasSum.sub hp).congr_fun fun i => ?_, ?_⟩
  · have eq := (integral_formDensity hv 0 (hl i) h.hasCompactSupport (hl i)).2
    rw [← real_inner_self_eq_norm_sq,
      d.inner_of_compact (hl i) (hl i) h.hasCompactSupport h.hasCompactSupport (hz i) (hz i)]
    simp only [formDensity, Pi.add_apply, sub_neg_eq_add, zero_mul, sub_zero, ← sq] at eq ⊢
    rw [eq, add_sub_cancel_right]
  · simp only [Pi.add_apply, sub_add_cancel]
    exact hasSum_le hle hs.hasSum ht

end MolecularGround.Fractional
