module

public import MolecularGround.Fractional.TrimerActualTaggedSpectator
public import MolecularGround.Fractional.TrimerOrthogonalDirectional
public import MolecularGround.Fractional.TrimerIonicQSource
public import MolecularGround.Fractional.TrimerIonGroundSimplicity
public import MolecularGround.Fractional.TrimerOrthogonalIonicForm
public import MolecularGround.Fractional.TrimerOrthogonalChannelBarrier
public import MolecularGround.Fractional.TrimerTaggedCarrierBound

/-! The physical orthogonal ionic channel of the neutral trimer has
two extra inverse powers at every fixed sufficiently separated geometry. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

set_option maxHeartbeats 750000 in
/-- At each fixed sufficiently large equilateral separation, the same
physical neutral vector in the actual ionic complement is O(w/r²).
The constants and the initial sphere can depend on the fixed molecule. -/
theorem eventually_physicalTaggedQ_decay :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ P : PhysicalPair g,
      ∃ F : R3 → TaggedSpace 2, Continuous F ∧ F =ᵐ[volume] taggedFiber P.neutral ∧
        ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ x, R ≤ ‖x‖ →
          ‖ionicTaggedQ P.ion (F x)‖ ≤ C *
            (carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) := by
  obtain ⟨gap⟩ := exists_ionProductGap
  obtain ⟨A,hA,hSrc⟩ := eventually_ionicTaggedQ_source
  filter_upwards [PhysicalPair.eventually_fixedScalarIonGap gap,hSrc,
    eventually_rates (ε := 1) (by norm_num),eventually_neutralTagged_fixedCarrier,
    eventually_ge_atTop (1:ℝ)] with D hGap hSrc hRates hCarrier hD
  intro g hg P
  obtain ⟨δ,hδ,hGap⟩ := hGap g P
  have hCharge : totalCharge g.molecule = 3 := by
    unfold totalCharge
    simp only [EquilateralTrimer.molecule,Finset.sum_const,nsmul_eq_mul,mul_one]
    change ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3
    have h : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    exact_mod_cast h
  obtain ⟨Ri,hRi,hForm⟩ := eventually_orthogonalIonicForm
    (Eion := P.ion.energy) hCharge hδ
  obtain ⟨F,l,G,hFc,hF,hF₂,hEq⟩ := neutralTaggedSpectatorEquation P.hn.1
  obtain ⟨M,Rm,hM,hRm,hNorm⟩ := hCarrier g hg P F hFc hF
  obtain ⟨-,hRate,-⟩ := hRates g P
  let κ := P.neutralRate
  let p := κ⁻¹-1
  let Q := ionicTaggedQ P.ion
  let u := fun x => Q (F x)
  let lQ := fun x => Q (l x)
  let R := max (max Ri Rm) (24*D+1548)
  have hR₁ : Ri ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂ : Rm ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR₃ : 24*D+1548 ≤ R := le_max_right _ _
  have hEqU : HasH2Laplacian u (fun i x => Q (G i x)) lQ :=
    hF₂.clm (Q.restrictScalars ℝ)
  have hUc : Continuous u := Q.continuous.comp hFc
  have hc (x : R3) : ‖u x‖ ≤ ‖F x‖ := by
    change ‖(ionicTaggedSpan P.ion)ᗮ.starProjection (F x)‖ ≤ _
    exact Submodule.norm_starProjection_apply_le _ _
  obtain ⟨ρ,hρ,hρc,-,-,-,-⟩ := neutralSmoothDensityData P.hn.1
  have hFn := physicalTaggedNorm_eq_of_continuous P.neutral hρ hρc hF hFc
  have hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → ‖u x‖ < ε := by
    intro ε hε
    obtain ⟨S,hS⟩ := neutralNorm_decay P.hn.1 hρ hρc ε hε
    refine ⟨S,fun x hx => (hc x).trans_lt ?_⟩
    rw [← congrFun hFn x]
    exact hS x hx
  let C := A*D*M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLower : ∀ᵐ x, R < ‖x‖ →
      2*((κ^2/2+δ/2)*‖u x‖^2 -
        (C*(carrierWeight κ p ‖x‖/‖x‖^2))*‖u x‖) ≤ ⟪u x,lQ x⟫_ℝ := by
    filter_upwards [hEq,physicalTaggedQ_component_orthogonal_ae P hF] with x hx hOrth
    intro hxR
    obtain ⟨profile,hprofile⟩ := hx
    let X := oneAt x
    have hX : ‖pos X 0‖ = ‖x‖ := rfl
    obtain ⟨B,hB,hS⟩ := hSrc g hg P X (hX.symm ▸ hR₃.trans hxR.le) (F x)
    let q := profile.sub (TaggedSpectatorProfile.projected P.ion P.hi.1 (F x))
    have hU : ionicTaggedQ P.ion (F x) =
        F x - ionicTaggedProject P.ion (F x) :=
      Submodule.starProjection_orthogonal_val _
    have hI : ∀ σ, ⟪P.ionMode,(q.isH2 σ).hasH1Gradient.memLp.toLp (q.wave σ)⟫_ℂ = 0 := by
      intro σ
      rw [q.toLp_eq_taggedScalar,← hU]
      exact hOrth σ
    have hFfloor (σ : Spins 3) :
        (κ^2/2+δ/2)*(∫ y, ‖q.wave σ y‖^2) ≤
          energyForm g.molecule (q.wave σ) (q.grad σ) +
            (∫ y, g.molecule.tagEnergy X y * ‖q.wave σ y‖^2) -
              P.neutral.energy * (∫ y, ‖q.wave σ y‖^2) := by
      change κ^2/2 = P.ion.energy - P.neutral.energy at hRate
      rw [hRate]
      exact hForm X (hX.symm ▸ hR₁.trans hxR.le) (q.isH2 σ).hasH1Gradient
        (hGap (q.isH2 σ).hasH1Gradient (hI σ))
    have hSB : ‖Q B‖ ≤ C * (carrierWeight κ p ‖x‖ / ‖x‖^2) := by
      rw [hX] at hS
      exact hS.trans ((mul_le_mul_of_nonneg_left (hNorm x (hR₂.trans hxR.le))
        (by positivity)).trans_eq (by dsimp [C,κ,p]; ring))
    have hB' : B =ᵐ[volume] fun y => (g.molecule.tagEnergy X y+1/‖x‖) •
        ionicTaggedProject P.ion (F x) y := by simpa only [hX] using hB
    exact ionicTaggedQ_directional_lower P.hi.1 profile X hprofile hB' hSB hFfloor
  obtain ⟨R',C',-,hR',hC',hTail⟩ := orthogonalChannel_decay hδ hC hEqU hUc hDecay hLower
  exact ⟨F,hFc,hF,R',C',hR',hC',hTail⟩


/-- At a zero of the exact signed ground-ion projection, the same
physical spin-summed density has the fourth-power suppression. -/
theorem eventually_physicalDensity_at_ionicZero :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (P : PhysicalPair g) (ρ b : R3 → ℝ),
        Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor → Continuous b →
        b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
          P.neutral P.ion (oneConfig x)).re) →
        ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ x, R ≤ ‖x‖ → b x = 0 →
          ρ x ≤ (C * (carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2))^2 := by
  filter_upwards [eventually_physicalTaggedQ_decay] with D h g hg P ρ b hρc hρ hbc hb
  obtain ⟨F,hFc,hF,R,C,hR,hC,hTail⟩ := h g hg P
  refine ⟨R,C,hR,hC,fun x hx h0 => ?_⟩
  have h := hTail x hx
  rw [physicalTagged_Q_at_zero P hFc hF hbc hb h0,← congrFun
    (physicalTaggedNorm_eq_of_continuous P.neutral hρ hρc hF hFc) x] at h
  refine le_trans ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
  · rw [Real.sq_sqrt hρ0]
  · exact hρ0.le.trans (sq_nonneg _)

end MolecularGround.Fractional.ReciprocalCrossing
