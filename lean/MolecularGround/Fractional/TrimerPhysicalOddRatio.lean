module

public import MolecularGround.Fractional.TrimerOddCarrierEnvelope
public import MolecularGround.Fractional.TrimerClassicalOddCarrier
public import MolecularGround.Fractional.TrimerPhysicalLocalEquations

/-! The smooth positive reciprocal carrier is obtained from the
selected odd projection of the common physical inverse. -/

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The strict bridge gap forces a positive odd carrier in the same gauge
as the inverse. Its amplitude ratio is bounded and a gauge supersolution
on the entire positive half-space off the nuclei. -/
theorem exists_classical_odd_ratio_of_bridge {N T : ℝ} {ρ v : R3 → ℝ}
    {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ} {d : ℕ → Fin 3 → R3 → ℝ}
    (h : SolvesLocalPotentialEquations ρ v X T d F ε) (hinv : HasClosedInverse ρ X T v)
    (hρ : PositiveRegularDensity N ρ) (hLip : LocallyLipschitz ρ)
    (hSmooth : ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l)
    (hlb : IsLocallyBounded (fun x => l x + 4 * g.molecule.potential x * ρ x))
    (hN : 2 < N) (hN' : N < 4) (hρeven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hv : v ∘ g.reflect =ᵐ[volume] v)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hBridge : BridgeEnergySeparation g ρ ds) :
    let Ω := g.positiveMirrorHalf ∩ (range g.molecule.position)ᶜ
    ∃ (w v' : R3 → ℝ) (C : ℝ), 0 < C ∧ v' =ᵐ[volume] v ∧
      IsRegularPotential g.molecule v' ∧ ContDiffOn ℝ ∞ w Ω ∧
      (∀ x ∈ Ω, Δ w x = 2 * v' x * w x) ∧
      ContDiffOn ℝ ∞ (fun x => w x / √(ρ x)) Ω ∧
      (∀ x ∈ Ω, 0 < w x / √(ρ x) ∧ w x / √(ρ x) ≤ C) ∧
      ∀ᵐ x, x ∈ Ω → ReciprocalCrossing.gaugeDrift (fun y => √(ρ y)) (fun y => w y / √(ρ y)) x ≤ 0 := by
  let Ω := g.positiveMirrorHalf ∩ (range g.molecule.position)ᶜ
  change ∃ _ _ _, _
  have hΩ : IsOpen Ω := g.isOpen_positiveMirrorHalf.inter (finite_range g.molecule.position).isClosed.isOpen_compl
  obtain ⟨v', hv', _, _, hReg⟩ := h.regular_closedInverse hinv hρ hLip hSmooth hl hlb
  obtain ⟨H, dH, C, hC, hH, hb, hWeak, hCap, hLocal⟩ :=
    g.positive_dirichlet_generator_of_bridge h hρ hN hN' hρeven hv hvb hs hBridge
  have hvL := h.locallyIntegrable.congr hv'.symm
  have hL : LocallyIntegrable (fun x => 2 * (v' x * H x)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    change Integrable (fun x => 2 * (v' x * H x)) (volume.restrict K)
    refine (((hvL.integrableOn_isCompact hK).smul_of_top_right
      (hb K (subset_univ K) hK)).const_mul 2).congr (ae_of_all _ fun x => ?_)
    change 2 * (H x * v' x) = 2 * (v' x * H x)
    ring
  have hWeak' : HasWeakLaplacianIn Ω H (fun x => 2 * (v' x * H x)) := by
    intro η hη hηΩ
    refine (hWeak η hη (hηΩ.trans inter_subset_left)).trans (integral_congr_ae ?_)
    filter_upwards [hv'] with x hx
    change η x • (2 * (v x * H x)) = η x • (2 * (v' x * H x))
    rw [show v' x = v x from hx]
  obtain ⟨w, hw, hwe, hwEq⟩ := ReciprocalCrossing.exists_classical_real_zeroMode hΩ
    hH.memLp (hReg.smooth.mono inter_subset_right) hL hWeak'
  have hPos := ReciprocalCrossing.smooth_zeroMode_pos_of_local_lower hΩ hw.continuousOn hwe
    (fun x hx => hLocal x hx.1)
  have hCapW : ∀ x ∈ Ω, w x ≤ C * √(ρ x) := by
    have hCont : ContinuousOn (fun x => C * √(ρ x)) Ω :=
      (continuous_const.mul (Real.continuous_sqrt.comp hρ.continuous)).continuousOn
    have hEq : EqOn (fun x => max (w x) (C * √(ρ x))) (fun x => C * √(ρ x)) Ω := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ
        (hw.continuousOn.sup hCont) hCont
      apply (ae_restrict_iff' hΩ.measurableSet).2
      filter_upwards [hwe, hCap] with x hx hc hxΩ
      exact max_eq_right (by rw [← hx hxΩ]; exact hc)
    exact fun x hx => (le_max_left _ _).trans_eq (hEq hx)
  obtain ⟨hRatio, hRatioPos, hDrift⟩ :=
    ReciprocalCrossing.odd_ratio_supersolution_of_inverse h hρ hSmooth hl hlb hΩ
      inter_subset_right hv' hw hPos hwEq
  refine ⟨w, v', C, hC, hv', hReg, hw, hwEq, hRatio, fun x hx => ⟨hRatioPos x hx, ?_⟩, hDrift⟩
  exact (div_le_iff₀ (Real.sqrt_pos.2 (hρ.positive x))).2 (hCapW x hx)

/-- On the physical interval `3 - t`, the quantitative bridge gap
alone supplies the odd carrier once an infinitesimally form-bounded
representing potential is assumed. The gap is taken for the continuous
physical density. -/
theorem exists_classical_odd_ratio_of_physical_ground {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {Γ : FockEnsemble} {ρ w : R3 → ℝ}
    (ground : Γ.IsGround g.molecule (3 - t)) (density : Γ.HasDensity ρ)
    (hρc : Continuous ρ) (heven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hw : InInfinitesimalClass w) (hrep : Represents (3 - t) w ρ)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hBridge : BridgeEnergySeparation g ρ ds) :
    let Ω := g.positiveMirrorHalf ∩ (range g.molecule.position)ᶜ
    ∃ (H v' : R3 → ℝ) (C : ℝ), 0 < C ∧ IsRegularPotential g.molecule v' ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ x ∈ Ω, Δ H x = 2 * v' x * H x) ∧
      ContDiffOn ℝ ∞ (fun x => H x / √(ρ x)) Ω ∧
      (∀ x ∈ Ω, 0 < H x / √(ρ x) ∧ H x / √(ρ x) ≤ C) ∧
      ∀ᵐ x, x ∈ Ω → ReciprocalCrossing.gaugeDrift (fun y => √(ρ y)) (fun y => H y / √(ρ y)) x ≤ 0 := by
  obtain ⟨r, v, X, T, d, F, ε, hre, hr, hEq, hinv, _, _, hveven, hvUpper⟩ :=
    g.exists_even_real_zeroGauge_physical_inverse ht ht' ground density heven hw hrep
  have hrρ : r = ρ := (hr.continuous.ae_eq_iff_eq volume hρc).mp hre
  subst r
  have hN : 0 < 3 - t := by linarith
  have hCharge : totalCharge g.molecule = 3 := by
    change (∑ _i : Fin 3, (1 : ℝ)) = 3
    norm_num
  have hZ : 3 - t ≤ totalCharge g.molecule := by rw [hCharge]; linarith
  have hformal := zeroGivesFormalSolution_iff_actualTwoStay.mpr
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero
        (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
  obtain ⟨r, hre, hρ, hLip, hSmooth, l, hl, hlb⟩ :=
    FockEnsemble.exists_regularPhysicalDensity_representative hN hZ
      noZeroInSmallCases_of_variationalEnergy
      (descent_of_noCompleteEscape noCompleteEscape_verified) hformal
      noFormalSolution_verified ground density
  have hrρ : r = ρ := (hρ.continuous.ae_eq_iff_eq volume hρc).mp hre
  subst r
  obtain ⟨H, v', C, hC, _, hReg, hH, hHE, hRatio, hBounds, hDrift⟩ :=
    g.exists_classical_odd_ratio_of_bridge hEq hinv hr hLip hSmooth hl hlb
      (by linarith) (by linarith) heven hveven hvUpper hs hBridge
  exact ⟨H, v', C, hC, hReg, hH, hHE, hRatio, hBounds, hDrift⟩

end MolecularGround.Fractional.EquilateralTrimer
