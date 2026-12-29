module

public import MolecularGround.Fractional.TrimerSignedMatchingCrossing

/-! The vanishing matching error preserves fixed strict side margins. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

private theorem evenChartPoint_farCap {D r ξ ζ : ℝ}
    (hD : 3 ≤ D) (hr : 2 * D ^ 2 ≤ r)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    crossingChart D (chartPoint r ξ ζ) ∈
      signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) := by
  obtain ⟨hSrc,_,_,_,hCap,_⟩ := signedEvenRectangle_chart hD hr hξ hζ
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := by nlinarith
  have hn : ‖crossingChart D (chartPoint r ξ ζ)‖ = r := norm_crossingChart hD0 hSrc
  change D ^ 2 / 2 < ‖crossingChart D (chartPoint r ξ ζ)‖ ∧
    D * ‖exteriorDirection D (crossingChart D (chartPoint r ξ ζ)) - _‖ < 6
  refine ⟨by rw [hn]; nlinarith,?_⟩
  unfold exteriorDirection
  rw [hn,max_eq_right (by nlinarith : D ^ 2 ≤ r),
    chartPoint_radial_unitAngular,smul_smul,inv_mul_cancel₀ hr0.ne',one_smul]
  exact hCap.trans_lt (by norm_num)

/-- A positive common amplitude and a vanishing matching error give
fixed strict side margins on every far physical slice. -/
theorem eventually_signedMatchingEndpointMargin {a₀ : ℝ} (ha₀ : 0 < a₀)
    {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ᶠ D : ℝ in atTop, 0 ≤ δ D) :
    ∃ μ : ℝ, 0 < μ ∧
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
      ∀ r ≥ 2 * D ^ 2, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      let B := fun t =>
        -b (crossingChart D (chartPoint r t ζ)) / carrierWeight κ p ‖crossingChart D (chartPoint r t ζ)‖
      B 0 ≤ -μ ∧ μ ≤ B 1 := by
  obtain ⟨K,M,C,hK,hM,hC,hBarrier⟩ := eventually_signedPhysicalBarrierTransfer
  obtain ⟨D₀,τ,d,U,hD₀,hτ,hd,hU,hRef⟩ := exists_signedEvenReference_farSlopes ha₀
  let μ := τ / 2
  let η := min 1 (μ / (M + 1))
  have hμ : 0 < μ := half_pos hτ
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hε := tendsto_signedMatching_error K hδ
  refine ⟨μ,hμ,?_⟩
  filter_upwards [hBarrier,eventually_ge_atTop D₀,hδ0,hε.eventually (Iio_mem_nhds hη)]
    with D hBarrier hD hδD hεD
  intro g hg P b ρ hb hbe hρc hρ a ha κ p R S b₀ hTrace r hr ζ hζ B
  let ε := max (δ D) (max (32 * (K + 2) * D / (R - D)) (1 / D))
  have hε₁ : ε ≤ 1 := (show ε < η from hεD).le.trans (min_le_left _ _)
  have hεM : ε * M ≤ μ := by
    have H := (show ε < η from hεD).le.trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < M + 1)).1 H
    have h0 : 0 ≤ ε := hδD.trans (le_max_left _ _)
    nlinarith
  let c : Fin 3 → ℝ := fun i => -(a * evenSiteCoefficient i)
  have hc (i : Fin 3) : |c i| ≤ 1 := by
    dsimp only [c]
    rw [abs_neg,abs_mul,abs_of_pos (ha₀.trans_le ha.1)]
    have hi : |evenSiteCoefficient i| ≤ 1 := by fin_cases i <;> norm_num [evenSiteCoefficient]
    exact (mul_le_of_le_one_right (ha₀.trans_le ha.1).le hi).trans ha.2
  let bNeg := fun x : R3 => ∑ i, c i * radialSiteWeight κ p ‖x - g.position i‖
  have hbNeg (x : R3) : bNeg x = -b₀ x := by simp only [bNeg,b₀,c,neg_mul,Finset.sum_neg_distrib]
  have hTrace' (x : R3) (hx : ‖x‖ = R) : |b x - bNeg x| ≤ δ D * S x := by
    rw [hbNeg,sub_neg_eq_add]
    exact hTrace x hx
  obtain ⟨hκ,_,_,hAmp,_⟩ := hBarrier g hg P hb hbe hρc hρ c hc (δ D) hδD hε₁ hTrace'
  obtain ⟨_,_,hL,hR,_⟩ := hRef D hD κ hκ r hr ζ hζ a ha
  let Q := fun t => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
    (referenceDistance D r ζ (EquilateralTrimer.centeredVertices D i) t) / carrierWeight κ p r
  have hL' : Q 0 < -τ := hL
  have hR' : τ < Q 1 := hR
  have hD3 := hD₀.trans hD
  have hDp : 0 < D := by linarith
  have hErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |B t - Q t| ≤ μ := by
    let x := crossingChart D (chartPoint r t ζ)
    have hx := evenChartPoint_farCap hD3 hr ht hζ
    have hsrc := (signedEvenRectangle_chart hD3 hr ht hζ).1
    have hn : ‖x‖ = r := norm_crossingChart hDp hsrc
    have hQ : Q t = b₀ x / carrierWeight κ p ‖x‖ := by
      simp only [Q,b₀,hg,referenceDistance,← Finset.sum_div,hn,x]
    have he : B t - Q t = -((b x - bNeg x) / carrierWeight κ p ‖x‖) := by
      rw [hQ,hbNeg]
      dsimp only [B,x]
      ring
    rw [he,abs_neg]
    exact (hAmp x hx).trans hεM
  have hμτ : τ = 2 * μ := by dsimp [μ]; ring
  exact ⟨by linarith only [hμτ,hL',(abs_le.mp (hErr 0 (by norm_num))).2],
    by linarith only [hμτ,hR',(abs_le.mp (hErr 1 (by norm_num))).1]⟩

end MolecularGround.Fractional.ReciprocalCrossing
