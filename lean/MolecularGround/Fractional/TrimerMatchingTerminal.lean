module

public import MolecularGround.Fractional.TrimerSignedMatchingEndpointMargin
public import MolecularGround.Fractional.TrimerProjectedPhysicalAnnuli
public import MolecularGround.Fractional.TrimerCrossingRootClearance
public import MolecularGround.Fractional.TrimerPhysicalTerminalStrip

/-! The matching-sphere input and the remaining physical odd bounds
now meet directly at the logarithmic terminal test. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- For the actual selected physical pair, vanishing signed matching
and the two odd-carrier bounds imply the potential obstruction. -/
theorem eventually_matchingTerminal_inner_not_inInfinitesimalClass {a₀ : ℝ} (ha₀ : 0 < a₀)
    {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ D : ℝ in atTop, 0 ≤ δ D) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 8 ∧
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      ∀ a ∈ Icc a₀ 1,
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let R := D * Real.sqrt D
      let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
      let b₀ := fun x : R3 => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p ‖x - g.position i‖
      (∀ x, ‖x‖ = R → |b x + b₀ x| ≤ δ D * S x) →
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1}
      let B := fun x : R3 => -b x / carrierWeight κ p ‖x‖
      ∀ {H v : R3 → ℝ}, ContDiffOn ℝ ∞ H Ω → (∀ x ∈ Ω, 0 < H x) →
      (∀ x ∈ Ω, Δ H x = 2 * v x * H x) →
      ∀ {R₀ C₀ k₀ : ℝ}, 0 ≤ C₀ → 0 < k₀ →
      (∀ r ≥ R₀, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        let x := crossingChart D (chartPoint r t ζ)
        B x = 0 → H x ≤ C₀ * (carrierWeight κ p r / r ^ 2)) →
      (∀ r ≥ R₀, ∀ ζ ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ t ∈ Icc μ (1 - μ),
        let x := crossingChart D (chartPoint r t ζ)
        k₀ * carrierWeight κ p r * |B x| ≤ H x) →
      ¬ InInfinitesimalClass v := by
  obtain ⟨K,M,C,τ,d,U,hK,hM,hC,hτ,hd,hU,hCross⟩ := eventually_signedMatchingCrossing ha₀
  obtain ⟨ν,hν,hMargin⟩ := eventually_signedMatchingEndpointMargin ha₀ hδ hδ0
  let μ := min (ν / (2 * (U + 1))) (1 / 8)
  have hμ : 0 < μ := lt_min (div_pos hν (by positivity)) (by norm_num)
  have hμ1 : μ ≤ 1 / 8 := min_le_right _ _
  let η := min 1 (τ / (244 * M + 4 * C + 2))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hεlim := tendsto_signedMatching_error K hδ
  refine ⟨μ,hμ,hμ1,?_⟩
  filter_upwards [hCross,hMargin,eventually_physicalProjected_annuli,hδ0,
    hεlim.eventually (Iio_mem_nhds hη),eventually_ge_atTop (11 : ℝ)]
    with D hCross hMargin hAnn hδD hεD hD
  intro g hg P b ρ hb hbe hρc hρ a ha κ p R S b₀ hTrace Ω B H v hH hHP hEq
    R₀ C₀ k₀ hC₀ hk₀ hUpper hLower
  let ε := max (δ D) (max (32 * (K + 2) * D / (R - D)) (1 / D))
  have hε₁ : ε ≤ 1 := (show ε < η from hεD).le.trans (min_le_left _ _)
  have hε' : ε * (244 * M + 4 * C + 2) ≤ τ := by
    exact (le_div_iff₀ (by positivity : 0 < 244 * M + 4 * C + 2)).1
      ((show ε < η from hεD).le.trans (min_le_right _ _))
  have hCross' := hCross g hg P hb hbe hρc hρ a ha (δ D) hδD hε₁ hε' hTrace
  have hMargin' := hMargin g hg P hb hbe hρc hρ a ha hTrace
  obtain ⟨hB,G,hG,hOuter⟩ := hAnn g hg P hb hbe hρc hρ
  let R₁ := max (2 * D ^ 2) R₀
  have hR₁ : 0 ≤ R₁ := le_trans (by positivity : 0 ≤ 2 * D ^ 2) (le_max_left _ _)
  have hSlice (r : ℝ) (hr : R₁ ≤ r) (ζ : ℝ) (hζ : ζ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
      let b := fun t => B (crossingChart D (chartPoint r t ζ))
      ContinuousOn b (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ b (interior (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv b t ∧ deriv b t ≤ U) ∧
      ∃ root ∈ Icc (2 * μ) (1 - 2 * μ), b root = 0 := by
    intro b
    have hr₂ : 2 * D ^ 2 ≤ r := (le_max_left _ _).trans hr
    obtain ⟨hbC,hbD,⟨root,hroot,hzero⟩,hSlope⟩ := hCross' r hr₂ ζ hζ
    obtain ⟨hL,hR⟩ := hMargin' r hr₂ ζ hζ
    have hRoot : root ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hroot
    have hClear := crossingRoot_clearance hU hν hbC hbD
      (fun t ht => (hSlope t ht).2) hL hR hRoot hzero
    have hμ₂ : 2 * μ ≤ ν / (U + 1) := by
      have H := min_le_left (ν / (2 * (U + 1))) (1 / 8)
      have he : ν / (2 * (U + 1)) * 2 = ν / (U + 1) := by
        field_simp [ne_of_gt (by positivity : 0 < U + 1)]
      dsimp [μ]
      linarith
    refine ⟨hbC,hbD,hSlope,root,⟨?_,?_⟩,hzero⟩
    · linarith only [hμ₂,hClear.1]
    · linarith only [hμ₂,hClear.2]
  exact physicalTerminalStrip_inner_not_inInfinitesimalClass hD hR₁ hμ hμ1 hd hU hG hC₀ hk₀
    hOuter hSlice (fun r hr => hUpper r ((le_max_right _ _).trans hr))
    (fun r hr => hLower r ((le_max_right _ _).trans hr)) hH hHP hEq (hB.mono inter_subset_left)

/-- A stronger lower bound throughout the chart implies the inner-strip version. -/
theorem eventually_matchingTerminal_not_inInfinitesimalClass {a₀ : ℝ} (ha₀ : 0 < a₀)
    {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ D : ℝ in atTop, 0 ≤ δ D) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      ∀ a ∈ Icc a₀ 1,
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let R := D * Real.sqrt D
      let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
      let b₀ := fun x : R3 => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p ‖x - g.position i‖
      (∀ x, ‖x‖ = R → |b x + b₀ x| ≤ δ D * S x) →
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1}
      let B := fun x : R3 => -b x / carrierWeight κ p ‖x‖
      ∀ {H v : R3 → ℝ}, ContDiffOn ℝ ∞ H Ω → (∀ x ∈ Ω, 0 < H x) →
      (∀ x ∈ Ω, Δ H x = 2 * v x * H x) →
      ∀ {R₀ C₀ k₀ : ℝ}, 0 ≤ C₀ → 0 < k₀ →
      (∀ r ≥ R₀, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        let x := crossingChart D (chartPoint r t ζ)
        B x = 0 → H x ≤ C₀ * (carrierWeight κ p r / r ^ 2)) →
      (∀ r ≥ R₀, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
        let x := crossingChart D (chartPoint r t ζ)
        k₀ * carrierWeight κ p r * |B x| ≤ H x) →
      ¬ InInfinitesimalClass v := by
  obtain ⟨μ,hμ,hμ1,hInner⟩ := eventually_matchingTerminal_inner_not_inInfinitesimalClass ha₀ hδ hδ0
  filter_upwards [hInner] with D hD
  intro g hg P b ρ hb hbe hρc hρ a ha κ p R S b₀ hTrace Ω B H v hH hHP hEq
    R₀ C₀ k₀ hC₀ hk₀ hUpper hLower
  refine hD g hg P hb hbe hρc hρ a ha hTrace hH hHP hEq hC₀ hk₀ hUpper ?_
  intro r hr ζ hζ t ht
  exact hLower r hr ζ ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
    t ⟨by linarith [ht.1],by linarith [ht.2]⟩

end MolecularGround.Fractional.ReciprocalCrossing
