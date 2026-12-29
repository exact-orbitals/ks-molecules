module

public import MolecularGround.Fractional.TrimerSignedPhysicalBarrierTransfer
public import MolecularGround.Fractional.TrimerSignedEvenPhysicalSlices

/-! Matching-sphere signed approximation implies the terminal
transverse root and slope fields for the same physical pair. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The physical projected scalar has a controlled crossing at each far
radius and latitude, conditional on the matching-sphere error. -/
theorem eventually_signedMatchingCrossing {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ K M C τ d U : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ C ∧ 0 < τ ∧ 0 < d ∧ 0 ≤ U ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      ∀ a ∈ Icc a₀ 1, ∀ δ ≥ 0,
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let R := D * Real.sqrt D
      let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
      let b₀ := fun x : R3 => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p ‖x - g.position i‖
      let ε := max δ (max (32 * (K + 2) * D / (R - D)) (1 / D))
      ε ≤ 1 → ε * (244 * M + 4 * C + 2) ≤ τ →
      (∀ x, ‖x‖ = R → |b x + b₀ x| ≤ δ * S x) →
      ∀ r ≥ 2 * D ^ 2, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      let B := fun t =>
        -b (crossingChart D (chartPoint r t ζ)) / carrierWeight κ p ‖crossingChart D (chartPoint r t ζ)‖
      ContinuousOn B (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ B (interior (Icc (0 : ℝ) 1)) ∧
      (∃ root ∈ Ioo (0 : ℝ) 1, B root = 0) ∧
      ∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv B t ∧ deriv B t ≤ U := by
  obtain ⟨K,M,C,hK,hM,hC,hBarrier⟩ := eventually_signedPhysicalBarrierTransfer
  obtain ⟨D₀,τ,d,U,hD₀,hτ,hd,hU,hSlices⟩ := exists_signedEvenPhysical_root_and_slopes ha₀
  refine ⟨K,M,C,τ,d,U,hK,hM,hC,hτ,hd,hU,?_⟩
  filter_upwards [hBarrier,eventually_ge_atTop D₀] with D hBarrier hD
  intro g hg P b ρ hb hbe hρc hρ a ha δ hδ κ p R S b₀ ε hε₁ hSmall hTrace r hr ζ hζ B
  let c : Fin 3 → ℝ := fun i => -(a * evenSiteCoefficient i)
  have hc (i : Fin 3) : |c i| ≤ 1 := by
    dsimp only [c]
    rw [abs_neg,abs_mul,abs_of_pos (ha₀.trans_le ha.1)]
    have hi : |evenSiteCoefficient i| ≤ 1 := by fin_cases i <;> norm_num [evenSiteCoefficient]
    exact (mul_le_of_le_one_right (ha₀.trans_le ha.1).le hi).trans ha.2
  let bNeg := fun x : R3 => ∑ i, c i * radialSiteWeight κ p ‖x - g.position i‖
  have hbNeg (x : R3) : bNeg x = -b₀ x := by
    simp only [bNeg,b₀,c,neg_mul,Finset.sum_neg_distrib]
  have hTrace' (x : R3) (hx : ‖x‖ = R) : |b x - bNeg x| ≤ δ * S x := by
    rw [hbNeg,sub_neg_eq_add]
    exact hTrace x hx
  obtain ⟨hκ,hε,hE,hAmp,hSrc⟩ :=
    hBarrier g hg P hb hbe hρc hρ c hc δ hδ hε₁ hTrace'
  let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)
  let w := fun x : R3 => carrierWeight κ p ‖x‖
  let E₀ := fun x : R3 => (b x - bNeg x) / w x
  let E := fun x : R3 => -E₀ x
  have hD0 : 0 < D := by linarith
  have hΩ : IsOpen Ω := signedExteriorCap_isOpen hD0.ne' _
  have hSrcNeg (x : R3) (hx : x ∈ Ω) : |scaledCarrierGauge D κ p E x| ≤ ε * C := by
    have hh : ContDiffAt ℝ 2 E₀ x :=
      (hE.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
    have he : E = fun y => (-1 : ℝ) * E₀ y := by funext y; simp [E]
    rw [he,scaledCarrierGauge_const_mul D κ p (-1) hh,neg_one_mul,abs_neg]
    exact hSrc x hx
  have hfinal := hSlices D hD κ hκ r hr ζ hζ a ha hε hM hC hSmall
    (E := E) hE.neg (fun x hx => by dsimp only [E]; rw [abs_neg]; exact hAmp x hx)
    hSrcNeg
  let B' := fun t =>
    (∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
      ‖crossingChart D (chartPoint r t ζ) - EquilateralTrimer.centeredVertices D i‖) /
      w (crossingChart D (chartPoint r t ζ)) + E (crossingChart D (chartPoint r t ζ))
  have he : B' = B := by
    funext t
    dsimp only [B',B,E,E₀]
    rw [← hg,show (∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
      ‖crossingChart D (chartPoint r t ζ) - g.position i‖) =
        b₀ (crossingChart D (chartPoint r t ζ)) from rfl,hbNeg]
    dsimp only [w]
    ring
  change ContinuousOn B' (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ B' (interior (Icc (0 : ℝ) 1)) ∧
    (∃ root ∈ Ioo (0 : ℝ) 1, B' root = 0) ∧
    ∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv B' t ∧ deriv B' t ≤ U at hfinal
  simpa only [he] using hfinal

/-- The supersolution's added relative error tends to zero at the
matching scale D^(3/2). -/
theorem tendsto_signedMatching_error (K : ℝ) {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun D : ℝ => max (δ D)
      (max (32 * (K + 2) * D / (D * Real.sqrt D - D)) (1 / D))) atTop (𝓝 0) := by
  have hs : Tendsto (fun D : ℝ => Real.sqrt D - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) Real.tendsto_sqrt_atTop
  have h : Tendsto (fun D : ℝ => 32 * (K + 2) / (Real.sqrt D - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have he : (fun D : ℝ => 32 * (K + 2) / (Real.sqrt D - 1)) =ᶠ[atTop]
      fun D => 32 * (K + 2) * D / (D * Real.sqrt D - D) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with D hD
    have hD0 : 0 < D := by linarith
    have hR : 2 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hD0.le).2 (by linarith)
    have hs' : 0 < Real.sqrt D - 1 := by linarith
    rw [show D * Real.sqrt D - D = D * (Real.sqrt D - 1) by ring]
    field_simp [hD0.ne',hs'.ne']
  have hInv : Tendsto (fun D : ℝ => 1 / D) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun D : ℝ => D⁻¹) atTop (𝓝 0))
  simpa only [max_self] using hδ.max ((h.congr' he).max hInv)

end MolecularGround.Fractional.ReciprocalCrossing
