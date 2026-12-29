module

public import MolecularGround.Fractional.TrimerOddZeroUpper
public import MolecularGround.Fractional.TrimerIonFarDecay
public import MolecularGround.Fractional.TrimerSignedMatchingEndpointMargin
import all MolecularGround.Fractional.TrimerSignedMatchingEndpointMargin

/-! Same-state neutral and ionic tail comparison at a signed terminal zero. -/

open Filter MeasureTheory Set Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem eventually_oddCarrier_upper_of_neutralQ :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (P : PhysicalPair g) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ∀ {F : R3 → TaggedSpace 2}, Continuous F → F =ᵐ[volume] taggedFiber P.neutral →
      ∀ {b : R3 → ℝ}, Continuous b →
        b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
          P.neutral P.ion (oneConfig x)).re) →
      ∀ {ρ H : R3 → ℝ}, Continuous ρ → ρ =ᵐ[volume] P.density t →
      ∀ {Ω : Set R3}, IsOpen Ω → ContinuousOn H Ω →
      ∀ {A Cn Rn : ℝ}, 0 ≤ A → 0 ≤ Cn →
        (∀ᵐ x, x ∈ Ω → H x ≤ A * √(ρ x)) →
        (∀ x, Rn ≤ ‖x‖ →
          ‖ionicTaggedQ P.ion (F x)‖ ≤ Cn * (carrierWeight P.neutralRate
            (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2)) →
        ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ x ∈ Ω, R ≤ ‖x‖ → b x = 0 →
          H x ≤ C * (carrierWeight P.neutralRate
            (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) := by
  filter_upwards [eventually_ionRoot_neutralCarrier_invSq] with D hi g hg P t ht
    F hF hFe b hb hbe ρ H hρc hρ Ω hΩ hH A Cn Rn hA hCn hEnv hQ
  obtain ⟨ρn,hρn,hρnc,_,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨ρi,hρi,hρic,hρi0,_⟩ := ionNormWeakLower g P.ion P.hi.1
  obtain ⟨Ci,Ri,hCi,hRi,hI⟩ := hi g hg P hρic hρi
  have hd {n : ℕ} (s : State g.molecule (n+1)) :
      densityOf s.spinor = contactSectorVectorDensity s := by
    unfold densityOf contactSectorVectorDensity
    congr 1
    funext j x
    exact s.length_sq x
  have hρm : ρ =ᵐ[volume] fun x => (1-t)*ρn x + t*ρi x := by
    filter_upwards [hρ,hρn,hρi] with x hx hn hi
    rw [hx,hn,hi,hd,hd,PhysicalPair.density]
  have hEnv' : ∀ᵐ x, x ∈ Ω → H x ≤ A * √((1-t)*ρn x + t*ρi x) := by
    filter_upwards [hEnv,hρm] with x hx he
    intro hmem
    rw [← he]
    exact hx hmem
  refine ⟨A*(Cn+Ci),max Rn Ri,by positivity,hRi.trans_le (le_max_right _ _),?_⟩
  intro x hx hr hz
  exact oddCarrier_upper_at_tagged_zero P ht hF hFe hb hbe hρnc hρn hρi0
    hΩ hH hρic hA hEnv' x hx hz (hQ x ((le_max_left _ _).trans hr))
    (hI x ((le_max_right _ _).trans hr))


theorem terminalOddUpper_from_radial {D : ℝ} (hD : 3 ≤ D)
    {κ p R C : ℝ} {b H : R3 → ℝ}
    (h : ∀ x ∈ signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∩
        {x | 0 < x 1}, R ≤ ‖x‖ → b x = 0 →
        H x ≤ C * (carrierWeight κ p ‖x‖ / ‖x‖^2)) :
    ∀ r ≥ max R (2*D^2), ∀ ζ ∈ Icc (1/2 : ℝ) (3/2), ∀ t ∈ Icc (0 : ℝ) 1,
      let x := crossingChart D (chartPoint r t ζ)
      (-b x / carrierWeight κ p ‖x‖) = 0 → H x ≤ C*(carrierWeight κ p r/r^2) := by
  intro r hr ζ hζ t ht x hB
  have hD0 : 0 < D := by linarith
  have hr2 : 2*D^2 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by nlinarith
  have hsrc := (signedEvenRectangle_chart hD hr2 ht hζ).1
  have hx : ‖x‖ = r := norm_crossingChart hD0 hsrc
  have hy : 0 < x 1 := by
    change 0 < crossingChart D (chartPoint r t ζ) 1
    rw [crossingChart_second]
    have hz : 0 < ζ := by linarith [hζ.1]
    exact div_pos (mul_pos hr0 (by simpa [chartPoint] using hz)) hD0
  have hzero : b x = 0 := by
    rw [div_eq_zero_iff] at hB
    exact neg_eq_zero.mp (hB.resolve_right (exp_pos _).ne')
  have hrad : R ≤ ‖x‖ := hx ▸ (le_max_left _ _).trans hr
  have hu := h x ⟨evenChartPoint_farCap hD hr2 ht hζ,hy⟩ hrad hzero
  rwa [hx] at hu

end MolecularGround.Fractional.ReciprocalCrossing
