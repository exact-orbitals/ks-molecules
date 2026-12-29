module

public import MolecularGround.Fractional.TrimerNeutralExteriorWeak
public import MolecularGround.Fractional.TrimerNeutralExteriorComparison
public import MolecularGround.Fractional.TrimerNeutralNormDecay

/-! Finite-sphere comparison for actual neutral trimer ground densities. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The same physical ground states and ionization constant are used in the
normalized comparison on every exterior sphere beyond the form threshold. -/
theorem eventually_neutralNorm_physicalCompare :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ k, ‖g.position k‖ ≤ D) →
      ∀ (s : State g.molecule 3) (ion : State g.molecule 2), s.IsGround → ion.IsGround →
      ∃ ρ : R3 → ℝ, (ρ =ᵐ[volume] densityOf s.spinor) ∧ Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧
        ∀ R : ℝ, max (2 * D) (4 / δ) ≤ R →
        (∀ x, R < ‖x‖ → 0 < neutralExteriorPotential s ion C D x) →
        ∀ b : R3 → ℝ, ContinuousOn b {x | R ≤ ‖x‖} → ContDiffOn ℝ ∞ b {x | R < ‖x‖} →
        (∀ x, R ≤ ‖x‖ → 0 ≤ b x) →
        (∀ x, R < ‖x‖ → Δ b x ≤ 2 * neutralExteriorPotential s ion C D x * b x) →
        (∀ x, ‖x‖ = R → Real.sqrt (ρ x) ≤ b x) →
        ∀ x, R ≤ ‖x‖ → Real.sqrt (ρ x) ≤ b x := by
  obtain ⟨C, δ, hC, hδ, hN⟩ := eventually_neutralNormWeakLower
  refine ⟨C, δ, hC, hδ, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hN] with D hD hN g hg s ion hs hi
  obtain ⟨ρ, hρ, hc, hp, _, hw⟩ := hN g hg s ion hs hi
  obtain ⟨ρ', hρ', hc', _, hf, _⟩ := neutralSmoothDensityData hs
  have he : ρ = ρ' := Measure.eq_of_ae_eq (hρ.trans hρ'.symm) hc hc'
  rw [← he] at hf
  refine ⟨ρ, hρ, hc, hp, ?_⟩
  intro R hR hV₀ b hb hbS hb₀ hbΔ hbSphere
  let Ω : Set R3 := {x | R < ‖x‖}
  have hR' : 2 * D ≤ R := (le_max_left _ _).trans hR
  have hOff : Ω ⊆ (range g.molecule.position)ᶜ := by
    intro x hx ⟨a, ha⟩
    have hn := hg a
    change ‖g.molecule.position a‖ ≤ D at hn
    rw [ha] at hn
    have hx' : R < ‖x‖ := hx
    linarith only [hD, hn, hx', hR']
  have hrad : ContinuousOn (fun x : R3 => ‖x‖) Ω := continuous_norm.continuousOn
  have hpos (x : R3) (hx : x ∈ Ω) : 0 < ‖x‖ := by
    have hx' : R < ‖x‖ := hx
    linarith only [hD, hx', hR']
  have hV : ContinuousOn (neutralExteriorPotential s ion C D) Ω :=
    (continuousOn_const.sub (continuousOn_const.div hrad fun x hx => (hpos x hx).ne')).sub
      (continuousOn_const.div (hrad.pow 2) fun x hx => pow_ne_zero _ (hpos x hx).ne')
  have hRoot : ContDiffOn ℝ ∞ (fun x => Real.sqrt (ρ x))
      (Ω ∩ {x | 0 < Real.sqrt (ρ x)}) :=
    (hf.mono ((inter_subset_left (s := Ω)).trans hOff)).sqrt
      (fun x hx => (Real.sqrt_pos.mp hx.2).ne')
  exact neutralNorm_exterior_compare (Real.continuous_sqrt.comp hc) hRoot
    (neutralNorm_decay hs hρ hc) hV hV₀
    (fun η hη hηΩ hη₀ => hw η hη (hηΩ.trans fun _ hx => lt_of_le_of_lt hR hx) hη₀)
    hb hbS hb₀ hbΔ hbSphere

end MolecularGround.Fractional.ReciprocalCrossing
