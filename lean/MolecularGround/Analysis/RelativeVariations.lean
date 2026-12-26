module

public import MolecularGround.Analysis.Products
public import MolecularGround.Statements.Potential

/-!
# Variations of a density

The variations of a density form a vector space that contains the constants. The chain rule and the
products of variations are in `VariationProducts`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace MolecularGround

variable {ρ u u' : R3 → ℝ} {g g' : Fin 3 → R3 → ℝ}

namespace IsRelativeVariation

lemma locallyIntegrable_self (h : IsRelativeVariation ρ u g) : LocallyIntegrable u volume :=
  h.bounded.locallyIntegrable (by simp)

lemma add (hρ : ∀ x, 0 ≤ ρ x) (h : IsRelativeVariation ρ u g) (h' : IsRelativeVariation ρ u' g')
    (hρm : AEStronglyMeasurable ρ volume) :
    IsRelativeVariation ρ (fun x => u x + u' x) fun a x => g a x + g' a x where
  bounded := h.bounded.add h'.bounded
  locallyIntegrable := fun a => (h.locallyIntegrable a).add (h'.locallyIntegrable a)
  weak := fun η hη a => by
    have hη' := hη.partialDeriv a
    have i1 := fun {v : R3 → ℝ} (hv : LocallyIntegrable v volume) =>
      hv.integrable_smul_left_of_hasCompactSupport hη'.smooth.continuous hη'.compact
    have i2 := fun {v : R3 → ℝ} (hv : LocallyIntegrable v volume) =>
      hv.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.compact
    simp only [smul_add]
    rw [integral_add (i1 h.locallyIntegrable_self) (i1 h'.locallyIntegrable_self), h.weak η hη a,
      h'.weak η hη a, integral_add (i2 (h.locallyIntegrable a)) (i2 (h'.locallyIntegrable a)),
      neg_add]
  integrable := fun a => by
    refine (((h.integrable a).const_mul 2).add ((h'.integrable a).const_mul 2)).mono'
      (hρm.mul (((h.locallyIntegrable a).aestronglyMeasurable.add
        (h'.locallyIntegrable a).aestronglyMeasurable).pow 2)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ x) (sq_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (hρ x) (sq_nonneg (g a x - g' a x))]

lemma const_mul (h : IsRelativeVariation ρ u g) (c : ℝ) :
    IsRelativeVariation ρ (fun x => c * u x) fun a x => c * g a x where
  bounded := h.bounded.const_mul c
  locallyIntegrable := fun a => (h.locallyIntegrable a).smul c
  weak := fun η hη a => by
    simp only [smul_eq_mul, mul_left_comm _ c, integral_const_mul]
    simpa only [smul_eq_mul, mul_neg] using congrArg (c * ·) (h.weak η hη a)
  integrable := fun a => by
    simpa only [mul_pow, mul_left_comm _ (c ^ 2)] using (h.integrable a).const_mul (c ^ 2)

/-- A variation is bounded by its norm. -/
lemma abs_le (h : IsRelativeVariation ρ u g) : ∀ᵐ x, |u x| ≤ (eLpNorm u ∞ volume).toReal := by
  have h1 := ae_le_eLpNormEssSup (f := u) (μ := (volume : Measure R3))
  filter_upwards [h1] with x hx
  rw [← eLpNorm_exponent_top h.locallyIntegrable_self.aestronglyMeasurable] at hx
  simpa using ENNReal.toReal_mono h.bounded.ne hx

/-- Constants are variations. -/
lemma const (ρ : R3 → ℝ) (c : ℝ) : IsRelativeVariation ρ (fun _ => c) fun _ _ => 0 where
  bounded := memLp_top_const c
  locallyIntegrable := fun a => locallyIntegrable_const 0
  weak := fun η hη a => by
    have h1 := (hasWeakGradient_of_contDiff (contDiff_const (c := c) (E := R3) (𝕜 := ℝ))) η hη a
    simpa [partialDeriv] using h1
  integrable := fun a => by simp

end IsRelativeVariation

end MolecularGround
