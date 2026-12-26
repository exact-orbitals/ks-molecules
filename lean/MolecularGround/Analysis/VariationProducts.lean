module

public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Analysis.RelativeVariations

/-!
# Products and quotients of variations

Let `s = √ρ` be in `H¹`, continuous and positive. The functions `a` in `H¹` with `|a| ≤ C s` and the
variations of `ρ` are the same up to the factor `s`: `a / s` is a variation
(`HasH1Gradient.isRelativeVariation_div`), and the product of a variation with such a function `a`
is again such a function (`IsRelativeVariation.hasH1Gradient_mul`). Hence `a b / ρ` is a variation
for two such functions (`exists_isRelativeVariation_mul_div`). A smooth function of a variation is a
variation (`IsRelativeVariation.comp`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

public section

namespace MolecularGround

variable {ρ u a b s : R3 → ℝ} {g ga gb ds : Fin 3 → R3 → ℝ}

/-- A bounded function times a function in `L²`. -/
private lemma memLp_mul_of_ae_le {u v : R3 → ℝ} {C : ℝ} (hu : AEStronglyMeasurable u volume)
    (hC : ∀ᵐ x, |u x| ≤ C) (hv : MemLp v 2 volume) : MemLp (fun x => u x * v x) 2 volume :=
  hv.of_le_mul (hu.mul hv.aestronglyMeasurable) (hC.mono fun x hx => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- A variation is locally in `H¹`. -/
lemma IsRelativeVariation.isLocalH1 (h : IsRelativeVariation ρ u g) (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) : IsLocalH1 Set.univ u g := by
  refine ⟨.of_memLp h.bounded, fun i => ?_, fun η hη _ i => h.weak η hη i⟩
  have hs : ∀ x, √(ρ x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hρ0 x)).ne'
  have h1 : MemLp (fun x => √(ρ x) * g i x) 2 volume := by
    refine (memLp_two_iff_integrable_sq (hρ.sqrt.aestronglyMeasurable.mul
      (h.locallyIntegrable i).aestronglyMeasurable)).2 ((h.integrable i).congr ?_)
    exact ae_of_all _ fun x => by simp only [Pi.mul_apply, mul_pow, Real.sq_sqrt (hρ0 x).le]
  have h2 := (LocallyMemLp.of_continuousOn (p := ∞)
    (hρ.sqrt.inv₀ hs).continuousOn).mul (r := 2) (.of_memLp (Ω := Set.univ) h1)
  simpa only [Pi.inv_apply, inv_mul_cancel_left₀ (hs _)] using h2

/-- **The chain rule for variations.** -/
lemma IsRelativeVariation.comp (h : IsRelativeVariation ρ u g) (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {C : ℝ} (hC : ∀ t, |Φ t| ≤ C)
    (hC' : ∀ t, |deriv Φ t| ≤ C) :
    IsRelativeVariation ρ (fun x => Φ (u x)) fun i x => deriv Φ (u x) * g i x := by
  have hum := h.locallyIntegrable_self.aestronglyMeasurable
  have hm := (hΦ.continuous_deriv (by simp)).comp_aestronglyMeasurable hum
  refine ⟨memLp_top_of_bound (hΦ.continuous.comp_aestronglyMeasurable hum) C
    (ae_of_all _ fun x => hC _), fun i => ?_, fun η hη i =>
    ((h.isLocalH1 hρ hρ0).comp isOpen_univ hΦ hC hC').weak η hη (Set.subset_univ _) i, fun i => ?_⟩
  · exact locallyIntegrable_iff.2 fun K hK =>
      ((locallyIntegrable_iff.1 (h.locallyIntegrable i)) K hK).bdd_mul hm.restrict
        (ae_of_all _ fun x => hC' _)
  · refine ((h.integrable i).bdd_mul (hm.pow 2) (c := C ^ 2) (ae_of_all _ fun x => ?_)).congr
      (ae_of_all _ fun x => ?_)
    · rw [Pi.pow_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC' _) 2
    · simp only [Pi.pow_apply]
      ring

/-- The product of a variation and a function in `H¹` that is bounded by a multiple of `√ρ`. -/
theorem IsRelativeVariation.hasH1Gradient_mul (h : IsRelativeVariation ρ u g) (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) (ha : HasH1Gradient a ga) {C : ℝ} (hC : ∀ᵐ x, a x ^ 2 ≤ C * ρ x) :
    HasH1Gradient (fun x => u x * a x) fun i x => u x * ga i x + g i x * a x := by
  have hum := h.locallyIntegrable_self.aestronglyMeasurable
  have hgm := fun i => (h.locallyIntegrable i).aestronglyMeasurable
  have hu := h.isLocalH1 hρ hρ0
  refine ⟨memLp_mul_of_ae_le hum h.abs_le ha.memLp, fun i =>
    (memLp_mul_of_ae_le hum h.abs_le (ha.memLp_gradient i)).add ?_, fun η hη i =>
    hu.weak.bilin isOpen_univ (ContinuousLinearMap.mul ℝ ℝ) hu.memLp_two hu.gradient
      (fun η hη _ i => ha.weak η hη i) (.of_memLp ha.memLp)
      (fun i => .of_memLp (ha.memLp_gradient i)) η hη (Set.subset_univ _) i⟩
  refine (memLp_two_iff_integrable_sq ((hgm i).mul ha.memLp.aestronglyMeasurable)).2 ?_
  refine ((h.integrable i).const_mul C).mono'
    (((hgm i).mul ha.memLp.aestronglyMeasurable).pow 2) (hC.mono fun x hx => ?_)
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (g i x))]

/-- Finite sums of variations. -/
lemma IsRelativeVariation.sum {κ : Type*} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 < ρ x) (t : Finset κ)
    {u : κ → R3 → ℝ} {g : κ → Fin 3 → R3 → ℝ} (h : ∀ k ∈ t, IsRelativeVariation ρ (u k) (g k)) :
    IsRelativeVariation ρ (fun x => ∑ k ∈ t, u k x) fun i x => ∑ k ∈ t, g k i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsRelativeVariation.const ρ 0
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k t)).add (fun x => (hρ0 x).le)
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hρ.aestronglyMeasurable

section Root

variable (hs : HasH1Gradient s ds) (hc : Continuous s) (h0 : ∀ x, 0 < s x)
  (hsρ : ∀ x, s x ^ 2 = ρ x)

include hs hc h0 hsρ

/-- A function in `H¹` that is bounded by a multiple of `√ρ`, divided by `√ρ`. -/
theorem HasH1Gradient.isRelativeVariation_div (ha : HasH1Gradient a ga) {C : ℝ}
    (hC : ∀ᵐ x, a x ^ 2 ≤ C * ρ x) :
    IsRelativeVariation ρ (fun x => (s x)⁻¹ * a x)
      fun i x => (s x)⁻¹ * ga i x + -(s x ^ 2)⁻¹ * ds i x * a x := by
  have hc1 : Continuous fun x => (s x)⁻¹ := hc.inv₀ fun x => (h0 x).ne'
  have hc2 : Continuous fun x => -(s x ^ 2)⁻¹ :=
    ((hc.pow 2).inv₀ fun x => (pow_pos (h0 x) 2).ne').neg
  have hm : AEStronglyMeasurable (fun x => (s x)⁻¹ * a x) volume :=
    hc1.aestronglyMeasurable.mul ha.memLp.aestronglyMeasurable
  have hb : ∀ᵐ x, |(s x)⁻¹ * a x| ≤ √C := hC.mono fun x hx => by
    refine Real.abs_le_sqrt ?_
    rw [mul_pow, inv_pow, hsρ, inv_mul_le_iff₀ (by rw [← hsρ]; exact pow_pos (h0 x) 2), mul_comm]
    exact hx
  have hi := (IsLocalH1.of_hasH1Gradient hs (.of_continuousOn hc.continuousOn)).inv isOpen_univ
    fun K _ hK => by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨x, -, hx⟩ := hK.exists_isMinOn hne hc.continuousOn
        exact ⟨s x, h0 x, ae_of_all _ fun y hy => hx hy⟩
  refine ⟨memLp_top_of_bound hm _ hb, fun i => .add ?_ ?_,
    fun η hη i => hi.weak.bilin isOpen_univ (ContinuousLinearMap.mul ℝ ℝ) hi.memLp_two hi.gradient
      (fun η hη _ i => ha.weak η hη i) (.of_memLp ha.memLp)
      (fun i => .of_memLp (ha.memLp_gradient i)) η hη (Set.subset_univ _) i, fun i => ?_⟩
  · exact ((ha.memLp_gradient i).locallyIntegrable one_le_two).continuous_mul hc1
  · have h1 : Integrable fun x => ds i x * a x := (hs.memLp_gradient i).integrable_mul ha.memLp
    simpa only [mul_assoc] using h1.locallyIntegrable.continuous_mul hc2
  · have h1 : MemLp (fun x => ga i x - (s x)⁻¹ * a x * ds i x) 2 volume :=
      (ha.memLp_gradient i).sub (memLp_mul_of_ae_le hm hb (hs.memLp_gradient i))
    refine h1.integrable_sq.congr (ae_of_all _ fun x => ?_)
    simp only [← hsρ]
    field_simp [(h0 x).ne']
    ring

/-- The product of two functions in `H¹` that are bounded by multiples of `√ρ`, divided by `ρ`. -/
theorem exists_isRelativeVariation_mul_div (ha : HasH1Gradient a ga) (hb : HasH1Gradient b gb)
    {C : ℝ} (hCa : ∀ᵐ x, a x ^ 2 ≤ C * ρ x) (hCb : ∀ᵐ x, b x ^ 2 ≤ C * ρ x) :
    ∃ g, IsRelativeVariation ρ (fun x => a x * b x / ρ x) g := by
  have hρ : Continuous ρ := (hc.pow 2).congr hsρ
  have hρ0 : ∀ x, 0 < ρ x := fun x => by rw [← hsρ]; exact pow_pos (h0 x) 2
  have h1 := hs.isRelativeVariation_div hc h0 hsρ ha hCa
  have h2 := h1.hasH1Gradient_mul hρ hρ0 hb hCb
  have h3 := hs.isRelativeVariation_div hc h0 hsρ h2 (C := C * C) (by
    filter_upwards [hCa, hCb] with x hx hx'
    have h4 : ((s x)⁻¹ * a x) ^ 2 ≤ C := by
      rw [mul_pow, inv_pow, hsρ, inv_mul_le_iff₀ (hρ0 x), mul_comm]
      exact hx
    rw [mul_pow, mul_assoc]
    exact mul_le_mul h4 hx' (sq_nonneg _) ((sq_nonneg _).trans h4))
  refine ⟨_, by
    convert h3 using 2 with x
    rw [← hsρ]
    field_simp [(h0 x).ne']⟩

end Root

end MolecularGround
