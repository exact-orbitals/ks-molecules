module

public import MolecularGround.Analysis.LocalDerivatives
public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.Waves

/-!
# Smoothness of solutions

A function with derivatives of all orders on an open set `Ω` agrees almost everywhere on `Ω` with a
smooth function (`HasDerivativesOn.exists_contDiffOn`), because the integrals of its cutoffs against
waves decay faster than every power. So `|∇u|²` and `⟨Du, u⟩` are smooth for the solutions of
`Δu = c·∇u - |∇u|² u + 2 ⟨Du, u⟩ u - 2 D u` (`IsLocalH1.exists_contDiffOn`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Real

@[expose] public section

namespace MolecularGround

variable {Ω : Set R3}

/-- Derivatives in `L²` up to the order `m` give the decay `|κ|⁻ᵐ` of the integrals against waves.
-/
lemma HasDerivatives.exists_wave_le : ∀ {m : ℕ} {G : R3 → ℝ},
    HasDerivatives (IsHardyBounded ∅) m G → ∀ χ : R3 → ℝ, IsTest χ →
    ∃ C, ∀ κ θ, size κ ^ m * |∫ y, wave κ θ y * (χ y * G y)| ≤ C
  | 0, G, h, χ, hχ => by
    have i1 : Integrable fun y => χ y * G y := hχ.memLp.integrable_mul h.1
    refine ⟨∫ y, ‖χ y * G y‖, fun κ θ => ?_⟩
    rw [pow_zero, one_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i1.norm (ae_of_all _ fun y => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le κ θ y)
  | m + 1, G, h, χ, hχ => by
    have h1 := h.of_succ
    obtain ⟨-, g, hg, hk⟩ := h
    choose C hC using fun c => (hk c).exists_wave_le χ hχ
    choose C' hC' using fun c => h1.exists_wave_le (partialDeriv c χ) (hχ.partialDeriv c)
    refine ⟨∑ c, (C c + C' c), fun κ θ => ?_⟩
    have key : ∀ c, κ c * ∫ y, wave κ θ y * (χ y * G y) =
        -(∫ y, wave κ (θ - π / 2) y * (χ y * g c y)) -
          ∫ y, wave κ (θ - π / 2) y * (partialDeriv c χ y * G y) := fun c => by
      have hw := contDiff_wave κ (θ - π / 2)
      have h2 : IsTest fun y => wave κ (θ - π / 2) y * χ y :=
        ⟨hw.mul hχ.smooth, hχ.compact.mul_left⟩
      have h3 := hg.weak _ h2 c
      have h4 : ∀ y, partialDeriv c (fun y => wave κ (θ - π / 2) y * χ y) y =
          wave κ (θ - π / 2) y * partialDeriv c χ y + κ c * wave κ θ y * χ y := fun y => by
        rw [partialDeriv_mul (hw.differentiable (by simp) y)
          (hχ.smooth.differentiable (by simp) y), partialDeriv_wave, sub_add_cancel]
      have i1 : ∀ θ {η : R3 → ℝ}, IsTest η → Integrable fun y => wave κ θ y * (η y * G y) :=
        fun θ η hη => (hη.memLp.integrable_mul hg.memLp).bdd_mul (c := 1)
          (contDiff_wave κ θ).continuous.aestronglyMeasurable (ae_of_all _ (abs_wave_le κ θ))
      have i2 := (i1 θ hχ).const_mul (κ c)
      have i3 := i1 (θ - π / 2) (hχ.partialDeriv c)
      have e1 : ∫ y, partialDeriv c (fun y => wave κ (θ - π / 2) y * χ y) y • G y =
          (∫ y, wave κ (θ - π / 2) y * (partialDeriv c χ y * G y)) +
            κ c * ∫ y, wave κ θ y * (χ y * G y) := by
        rw [← integral_const_mul, ← integral_add i3 i2]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [h4, smul_eq_mul]
        ring
      rw [e1] at h3
      simp only [smul_eq_mul, mul_assoc] at h3
      linarith
    calc _ = ∑ c, size κ ^ m * |κ c * ∫ y, wave κ θ y * (χ y * G y)| := by
          simp only [abs_mul]
          rw [← Finset.mul_sum, ← Finset.sum_mul, pow_succ, mul_assoc]
          rfl
      _ ≤ _ := Finset.sum_le_sum fun c _ => by
          rw [key c]
          have h2 := mul_le_mul_of_nonneg_left (abs_sub
            (-(∫ y, wave κ (θ - π / 2) y * (χ y * g c y)))
            (∫ y, wave κ (θ - π / 2) y * (partialDeriv c χ y * G y))) (pow_nonneg (size_nonneg κ) m)
          rw [abs_neg, mul_add] at h2
          exact h2.trans (add_le_add (hC c κ _) (hC' c κ _))

/-- **Smoothness.** A function with derivatives of all orders on `Ω` agrees almost everywhere on `Ω`
with a smooth function. -/
theorem HasDerivativesOn.exists_contDiffOn (hΩ : IsOpen Ω) {f : R3 → ℝ}
    (h : ∀ k, HasDerivativesOn Ω ∅ k f) : ∃ f', ContDiffOn ℝ ∞ f' Ω ∧ ∀ᵐ x, x ∈ Ω → f x = f' x := by
  refine exists_contDiffOn_of_local fun x hx => ?_
  obtain ⟨ζ, hζ, hs, hζ1, V, hV, hxV, hV1⟩ := exists_cutoff_eq_one hΩ isCompact_singleton
    (Set.singleton_subset_iff.2 hx)
  obtain ⟨-, g, hg, hk⟩ := h 2 ζ hζ hs
  obtain ⟨G, K, hG, hGK⟩ := hg.exists_lipschitz fun i =>
    (exists_norm_le_of_memLp_top (hk i).1).imp fun _ hC => hC.2
  refine ⟨V, hV, hxV rfl, fun y => ζ y * G y, contDiff_of_waves
    (hζ.smooth.continuous.mul hGK.continuous) hζ.compact.mul_right fun m => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (h m ζ hζ hs).exists_wave_le ζ hζ
    refine ⟨C, fun κ θ => (le_of_eq ?_).trans (hC κ θ)⟩
    congr 2
    exact integral_congr_ae (hG.mono fun y hy => by simp only [hy])
  · filter_upwards [hG] with y hy hyV
    rw [hy, hV1 y hyV, one_mul, one_smul]

/-- **Smooth densities.** Let `u` be locally bounded with a locally bounded gradient and second
derivatives in `L²`, and let `Δu = c·∇u - |∇u|² u + 2 ⟨Du, u⟩ u - 2 D u` on `Ω` with smooth
coefficients `c`. Then `|∇u|²` and `⟨Du, u⟩` are smooth on `Ω`. -/
theorem IsLocalH1.exists_contDiffOn {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hΩ : IsOpen Ω) {u : R3 → F} {du : Fin 3 → R3 → F}
    {ddu : Fin 3 → Fin 3 → R3 → F} (hu : IsLocalH1 Ω u du) (hdu : ∀ a, IsLocalH1 Ω (du a) (ddu a))
    (D : F →L[ℝ] F) {c : Fin 3 → R3 → ℝ} (hc : ∀ a, ContDiffOn ℝ ∞ (c a) Ω)
    (h : ∀ᵐ x, x ∈ Ω → ∑ a, ddu a a x = ∑ a, c a x • du a x - (∑ a, ‖du a x‖ ^ 2) • u x +
      (2 * ⟪D (u x), u x⟫_ℝ) • u x - (2 : ℝ) • D (u x)) :
    (∃ f, ContDiffOn ℝ ∞ f Ω ∧ ∀ᵐ x, x ∈ Ω → ∑ a, ‖du a x‖ ^ 2 = f x) ∧
      ∃ f, ContDiffOn ℝ ∞ f Ω ∧ ∀ᵐ x, x ∈ Ω → ⟪D (u x), u x⟫_ℝ = f x := by
  have hD : LocallyMemLp Ω (fun x => D (u x)) ∞ := (hu.clm D).bounded
  have hsq : ∀ {S k}, (∀ a, HasDerivativesOn Ω S k (du a)) →
      HasDerivativesOn Ω S k fun x => ∑ a, ‖du a x‖ ^ 2 := fun h1 => by
    have h2 := fun a => (h1 a).bilin hΩ (innerSL ℝ) (hdu a).bounded (h1 a)
    simp only [Fin.sum_univ_three, ← real_inner_self_eq_norm_sq]
    exact ((h2 0).add (h2 1)).add (h2 2)
  have hDu : ∀ {S k}, HasDerivativesOn Ω S k u →
      HasDerivativesOn Ω S k fun x => ⟪D (u x), u x⟫_ℝ := fun h1 =>
    (h1.clm hΩ D).bilin hΩ (innerSL ℝ) hD h1
  have hu' : ∀ {S k}, (∀ a, HasDerivativesOn Ω S k (du a)) → HasDerivativesOn Ω S k u :=
    fun h1 => (HasDerivativesOn.succ hu h1).of_succ
  -- a bounded function times a real one
  have hsm : ∀ {S k} {a : R3 → ℝ} {f : R3 → F}, LocallyMemLp Ω f ∞ → HasDerivativesOn Ω S k f →
      HasDerivativesOn Ω S k a → HasDerivativesOn Ω S k fun x => a x • f x := fun hf h1 h2 =>
    h1.bilin hΩ (ContinuousLinearMap.lsmul ℝ ℝ).flip hf h2
  have h1 := hu.hasDerivativesOn hdu h fun S k h1 => by
    have h2 := fun a => hsm (hdu a).bounded (h1 a) (.of_contDiffOn hΩ (hc a))
    have h3 := (hsm hu.bounded (hu' h1) (hsq h1)).clm hΩ (-.id ℝ F)
    have h4 := (hsm hu.bounded (hu' h1) (hDu (hu' h1))).clm hΩ ((2 : ℝ) • .id ℝ F)
    have h5 := (hu' h1).clm hΩ (-(2 : ℝ) • D)
    convert ((((h2 0).add (h2 1)).add (h2 2)).add h3).add (h4.add h5) using 2 with x
    simp only [Fin.sum_univ_three, neg_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  exact ⟨HasDerivativesOn.exists_contDiffOn hΩ fun k => hsq (h1 k),
    HasDerivativesOn.exists_contDiffOn hΩ fun k => hDu (hu' (h1 k))⟩

end MolecularGround
