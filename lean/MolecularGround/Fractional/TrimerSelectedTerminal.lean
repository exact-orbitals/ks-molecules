module

public import MolecularGround.Fractional.TrimerPhysicalMatchingSphere
public import MolecularGround.Fractional.TrimerMatchingTerminal

/-! The selected true physical pair supplies its own vanishing signed
matching error to the terminal logarithmic comparison. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The phase-selected mirror pair gives the terminal test with the odd lower
bound required only on the fixed inner angular rectangle. -/
theorem eventually_selectedMirrorTerminal_inner_not_inInfinitesimalClass :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 8 ∧
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∃ (P : PhysicalPair g) (b : R3 → ℝ),
      P.IonMirror ∧ Continuous b ∧ b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) ∧
      ∀ {ρ : R3 → ℝ}, Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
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
  obtain ⟨δ,hδ,hδ0,hMatching⟩ := eventually_physicalMirrorMatchingSphere
  have ha₀ : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  obtain ⟨μ,hμ,hμ1,hTerminal⟩ := eventually_matchingTerminal_inner_not_inInfinitesimalClass
    ha₀ hδ (Filter.Eventually.of_forall hδ0)
  refine ⟨μ,hμ,hμ1,?_⟩
  filter_upwards [hMatching,hTerminal,eventually_ge_atTop (1 : ℝ)] with D hMatching hTerminal hD
  intro g hg
  have hSize (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    have hSq := (centeredVertex_geometry D i).2
    exact (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hD)).1 (by nlinarith [sq_nonneg D])
  obtain ⟨P,b,a,hm,hb,hbe,ha,hTrace⟩ := hMatching g hSize
  refine ⟨P,b,hm,hb,hbe,?_⟩
  intro ρ hρc hρ
  apply hTerminal g hg P hb hbe hρc hρ a ha
  intro x hx
  have H := hTrace x hx
  rwa [siteSum_eq_shifted,show (∑ i, shiftedSite g P.neutralRate x i) =
    ∑ i, radialSiteWeight P.neutralRate (P.neutralRate⁻¹ - 1) ‖x - g.position i‖ by
      simp only [shiftedSite,dist_eq_norm_sub]] at H

/-- The phase-selected actual physical pair admits the signed terminal
test. The two remaining hypotheses are precisely the odd-carrier bounds
on that same projected crossing. -/
theorem eventually_selectedMirrorTerminal_not_inInfinitesimalClass :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∃ (P : PhysicalPair g) (b : R3 → ℝ),
      P.IonMirror ∧ Continuous b ∧ b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) ∧
      ∀ {ρ : R3 → ℝ}, Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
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
  obtain ⟨δ,hδ,hδ0,hMatching⟩ := eventually_physicalMirrorMatchingSphere
  have ha₀ : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  have hTerminal := eventually_matchingTerminal_not_inInfinitesimalClass ha₀ hδ (Filter.Eventually.of_forall hδ0)
  filter_upwards [hMatching,hTerminal,eventually_ge_atTop (1 : ℝ)] with D hMatching hTerminal hD
  intro g hg
  have hSize (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    have hSq := (centeredVertex_geometry D i).2
    exact (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hD)).1 (by nlinarith [sq_nonneg D])
  obtain ⟨P,b,a,hm,hb,hbe,ha,hTrace⟩ := hMatching g hSize
  refine ⟨P,b,hm,hb,hbe,?_⟩
  intro ρ hρc hρ
  apply hTerminal g hg P hb hbe hρc hρ a ha
  intro x hx
  have H := hTrace x hx
  rwa [siteSum_eq_shifted,show (∑ i, shiftedSite g P.neutralRate x i) =
    ∑ i, radialSiteWeight P.neutralRate (P.neutralRate⁻¹ - 1) ‖x - g.position i‖ by
      simp only [shiftedSite,dist_eq_norm_sub]] at H

theorem eventually_selectedTerminal_not_inInfinitesimalClass :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∃ (P : PhysicalPair g) (b : R3 → ℝ),
      Continuous b ∧ b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) ∧
      ∀ {ρ : R3 → ℝ}, Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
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
  filter_upwards [eventually_selectedMirrorTerminal_not_inInfinitesimalClass] with D h g hg
  obtain ⟨P,b,_,hRest⟩ := h g hg
  exact ⟨P,b,hRest⟩

end MolecularGround.Fractional.ReciprocalCrossing
