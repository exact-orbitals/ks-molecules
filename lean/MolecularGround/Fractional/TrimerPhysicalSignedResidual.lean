module

public import MolecularGround.Fractional.TrimerPhysicalUpNorm

/-! The exact same-ion signed residual in the physical projection
normalization. The normalizing weight can be the multicenter site sum. -/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A bounded tagged mass in a positive continuous local weight gives
the pointwise same-ion projected residual. This uses the actual complex
projection and its real exterior representative. -/
theorem physicalProjected_residual_of_weight {D C R M : ℝ} (hD : 0 < D)
    {g : EquilateralTrimer D} (e : Division 3 1 2) {neutral : State g.molecule 3}
    {ion : State g.molecule 2} (hn : neutral.IsGround) (hi : ion.IsGround) (hC : 0 ≤ C)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3)) (hR : ∀ x ∈ Ω, R ≤ ‖x‖)
    {b S : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hbEq : ∀ᵐ x, x ∈ Ω → b x = (projectedUpGround e neutral ion (oneConfig x)).re)
    (hS : ContinuousOn S Ω) (hSP : ∀ x ∈ Ω, 0 < S x)
    (hSource : ∀ W : Config 1 → ℝ, ∀ᵐ X : Config 1, R ≤ ‖pos X 0‖ →
      ‖normalizedProjectedUpSource e neutral ion W X‖ ≤
        C * D / ‖pos X 0‖ ^ 2 *
          ∑ σ : Spins 2, Real.sqrt (∫ y, ‖normalizedUpGroundFiber e neutral W σ X y‖ ^ 2))
    (hNorm : ∀ᵐ x, x ∈ Ω →
      (∑ σ : Spins 2, Real.sqrt (∫ y,
        ‖normalizedUpGroundFiber e neutral (S ∘ oneConfig.symm) σ (oneConfig x) y‖ ^ 2)) ≤ M) :
    ∀ x ∈ Ω, |Δ b x - 2 * (ion.energy - neutral.energy - 1 / ‖x‖) * b x| ≤
      C * D * M * S x / ‖x‖ ^ 2 := by
  let W : Config 1 → ℝ := S ∘ oneConfig.symm
  let V := fun x : R3 => ion.energy - neutral.energy - 1 / ‖x‖
  let F := fun x : R3 => Δ b x - 2 * V x * b x
  let Q := fun x : R3 => C * D * M * S x / ‖x‖ ^ 2
  have hLap := physicalProjectedLaplacian_ae e hn hi hΩ hb hbEq
  have hRaw := oneConfig.measurePreserving.quasiMeasurePreserving.ae (hSource W)
  have hFae : ∀ᵐ x, x ∈ Ω → |F x| ≤ Q x := by
    filter_upwards [hLap, hbEq, hRaw, hNorm] with x hl he hs hm hx
    have hW : W (oneConfig x) = S x := congrArg S (oneConfig.symm_apply_apply x)
    have hSE : (normalizedProjectedUpSource e neutral ion W (oneConfig x)).re = F x / S x := by
      unfold normalizedProjectedUpSource
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re, hW, pos_oneConfig]
      rw [← hl hx, ← he hx]
      dsimp [F, V]
      ring
    have hu := hs (by simpa only [pos_oneConfig] using hR x hx)
    rw [pos_oneConfig] at hu
    have hm' : (∑ σ : Spins 2, Real.sqrt
        (∫ y, ‖normalizedUpGroundFiber e neutral W σ (oneConfig x) y‖ ^ 2)) ≤ M := hm hx
    have hU : |F x / S x| ≤ (C * D / ‖x‖ ^ 2) * M := by
      rw [← hSE]
      exact (Complex.abs_re_le_norm _).trans (hu.trans (mul_le_mul_of_nonneg_left hm' (by positivity)))
    rw [abs_div, abs_of_pos (hSP x hx)] at hU
    exact ((div_le_iff₀ (hSP x hx)).1 hU).trans_eq (by dsimp [Q]; ring)
  have hNorm0 (x : R3) (hx : x ∈ Ω) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hΩ₀ hx)
  have hΔ : ContinuousOn (Δ b) Ω := by
    have h := continuousOn_gaugeDrift (A := fun _ => 1) hΩ contDiffOn_const hb
      (fun _ _ => one_ne_zero)
    have hc (i : Fin 3) (x : R3) : partialDeriv i (fun _ : R3 => (1 : ℝ)) x = 0 := by
      unfold partialDeriv
      simp
    refine h.congr fun x _ => ?_
    simp only [gaugeDrift, hc, zero_div, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
  have hVc : ContinuousOn V Ω :=
    continuousOn_const.sub (continuousOn_const.div continuous_norm.continuousOn hNorm0)
  have hFc : ContinuousOn F Ω := hΔ.sub ((continuousOn_const.mul hVc).mul hb.continuousOn)
  have hQc : ContinuousOn Q Ω :=
    (continuousOn_const.mul hS).div (continuous_norm.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hNorm0 x hx))
  have he : EqOn (fun x => max (|F x|) (Q x)) Q Ω := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ (hFc.abs.sup hQc) hQc
    exact (ae_restrict_iff' hΩ.measurableSet).2 (hFae.mono fun x hx hxΩ => max_eq_right (hx hxΩ))
  exact fun x hx => (le_max_left _ _).trans_eq (he hx)

/-- For the actual zero-slot up tag, the physical norm comparison with
the multicenter sum yields the projected residual used at the finite
matching sphere and throughout its exterior. -/
theorem physicalProjected_residual_of_densityComparison {D C R M : ℝ} (hD : 0 < D)
    {g : EquilateralTrimer D} {neutral : State g.molecule 3}
    {ion : State g.molecule 2} (hn : neutral.IsGround) (hi : ion.IsGround) (hC : 0 ≤ C)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3)) (hR : ∀ x ∈ Ω, R ≤ ‖x‖)
    {b S ρ : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hbEq : ∀ᵐ x, x ∈ Ω → b x = (projectedUpGround (oneLeaves (0 : Fin 3)) neutral ion (oneConfig x)).re)
    (hS : ContinuousOn S Ω) (hSP : ∀ x ∈ Ω, 0 < S x)
    (hSource : ∀ W : Config 1 → ℝ, ∀ᵐ X : Config 1, R ≤ ‖pos X 0‖ →
      ‖normalizedProjectedUpSource (oneLeaves (0 : Fin 3)) neutral ion W X‖ ≤
        C * D / ‖pos X 0‖ ^ 2 *
          ∑ σ : Spins 2, Real.sqrt
            (∫ y, ‖normalizedUpGroundFiber (oneLeaves (0 : Fin 3)) neutral W σ X y‖ ^ 2))
    (hρ : ρ =ᵐ[volume] densityOf neutral.spinor)
    (hNorm : ∀ᵐ x, x ∈ Ω → Real.sqrt (ρ x) ≤ M * S x) :
    ∀ x ∈ Ω, |Δ b x - 2 * (ion.energy - neutral.energy - 1 / ‖x‖) * b x| ≤
      C * D * (4 * M) * S x / ‖x‖ ^ 2 := by
  refine physicalProjected_residual_of_weight hD (oneLeaves (0 : Fin 3)) hn hi hC hΩ hΩ₀ hR
    hb hbEq hS hSP hSource ?_
  filter_upwards [physical_up_mass_sum_le neutral hρ (S ∘ oneConfig.symm), hNorm] with x hMass hx hxΩ
  have h := hMass (by simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hSP x hxΩ)
  refine h.trans ?_
  rw [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hSP x hxΩ)).2 (hx hxΩ)) (by norm_num)

/-- In the equilateral geometry the exact same-ion source estimate
supplies the signed comparison residual. The spatial reference keeps
its separate, explicit residual bound. -/
theorem equilateralProjected_residual_difference :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧
      ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ {neutral : State g.molecule 3} {ion : State g.molecule 2},
      neutral.IsGround → ion.IsGround →
      ∀ {Ω : Set R3}, IsOpen Ω → Ω ⊆ ({0}ᶜ : Set R3) →
      (∀ x ∈ Ω, 24 * D + 1548 ≤ ‖x‖) →
      ∀ {b b₀ S ρ : R3 → ℝ}, ContDiffOn ℝ ∞ b Ω →
        (∀ᵐ x, x ∈ Ω → b x = (projectedUpGround (oneLeaves (0 : Fin 3))
          neutral ion (oneConfig x)).re) →
        ContinuousOn S Ω → (∀ x ∈ Ω, 0 < S x) →
        ρ =ᵐ[volume] densityOf neutral.spinor →
      ∀ {M A : ℝ}, (∀ᵐ x, x ∈ Ω → Real.sqrt (ρ x) ≤ M * S x) →
        (∀ x ∈ Ω, |Δ b₀ x - 2 * (ion.energy - neutral.energy - 1 / ‖x‖) * b₀ x| ≤
          2 * (A * D * S x / ‖x‖ ^ 2)) →
      ∀ x ∈ Ω, |(Δ b x - 2 * (ion.energy - neutral.energy - 1 / ‖x‖) * b x) -
        (Δ b₀ x - 2 * (ion.energy - neutral.energy - 1 / ‖x‖) * b₀ x)| ≤
          2 * ((2 * C * M + A) * D * S x / ‖x‖ ^ 2) := by
  obtain ⟨D₀, C, hD₀, hC, hSource⟩ := equilateralIon_uniformNormalizedSource
  refine ⟨D₀, C, hD₀, hC,
    fun D hD g hNuc {neutral ion} hn hi {Ω} hΩ hΩ₀ hR {b b₀ S ρ} hb hbEq hS hSP hρ {M A} hM hA x hx => ?_⟩
  have hDpos : 0 < D := zero_lt_one.trans_le (hD₀.trans hD)
  have hB := physicalProjected_residual_of_densityComparison hDpos hn hi hC hΩ hΩ₀ hR hb hbEq hS hSP
    (hSource D hD g hNuc (oneLeaves (0 : Fin 3)) neutral ion hi) hρ hM x hx
  exact (abs_sub _ _).trans ((add_le_add hB (hA x hx)).trans_eq (by ring))

end MolecularGround.Fractional.ReciprocalCrossing
