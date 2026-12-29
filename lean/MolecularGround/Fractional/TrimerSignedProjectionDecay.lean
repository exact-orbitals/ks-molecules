module

public import MolecularGround.Fractional.TrimerPhysicalUpNorm
public import MolecularGround.Fractional.TrimerNeutralNormDecay
public import MolecularGround.Fractional.TrimerNearestBarrier
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual signed projection and its finite multicenter reference
decay, so exterior comparison needs no outer boundary condition. -/

open Bornology Filter MeasureTheory Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The actual same-ion signed projection has a continuous real
representative. -/
theorem projectedUpGround_exists_continuousReal {mol : Molecule} (e : Division 3 1 2)
    {neutral : State mol 3} {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround) :
    ∃ b : R3 → ℝ, Continuous b ∧
      b =ᵐ[volume] fun x => (projectedUpGround e neutral ion (oneConfig x)).re := by
  obtain ⟨u, hu, he⟩ := ((projectedUpGround_hasH2 e hn hi).reindex_oneConfig).exists_continuous_representative
  exact ⟨fun x => (u x).re, Complex.continuous_re.comp hu, he.mono fun _ hx => congrArg Complex.re hx⟩

/-- The signed projection is pointwise bounded by the actual physical
root density. This bound uses the same ion and neutral as the residual. -/
theorem physicalProjected_abs_le_root {mol : Molecule} {neutral : State mol 3}
    {ion : State mol 2} (hi : ion.IsNormalized)
    {b ρ : R3 → ℝ} (hb : Continuous b) (hρc : Continuous ρ)
    (hbEq : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      neutral ion (oneConfig x)).re)
    (hρ : ρ =ᵐ[volume] densityOf neutral.spinor) :
    ∀ x, |b x| ≤ 4 * Real.sqrt (ρ x) := by
  let e := oneLeaves (0 : Fin 3)
  have hAmp := oneConfig.measurePreserving.quasiMeasurePreserving.ae
    (projectedUpGround_amplitude_le e neutral hi (fun _ => 1))
  have hm := physical_up_mass_sum_le neutral hρ (fun _ => 1)
  have hAe : ∀ᵐ x, |b x| ≤ 4 * Real.sqrt (ρ x) := by
    filter_upwards [hbEq, hAmp, hm] with x hbe ha hmass
    rw [hbe]
    have hm' := hmass (by norm_num)
    simp only [div_one] at ha hm'
    exact ha.trans hm'
  have he : (fun x => max (|b x|) (4 * Real.sqrt (ρ x))) = fun x => 4 * Real.sqrt (ρ x) := by
    refine Measure.eq_of_ae_eq (hAe.mono fun _ h => max_eq_right h) ?_ ?_
    · exact hb.abs.sup (continuous_const.mul (Real.continuous_sqrt.comp hρc))
    · exact continuous_const.mul (Real.continuous_sqrt.comp hρc)
  exact fun x => (le_max_left _ _).trans_eq (congrFun he x)

/-- The signed projection tends to zero in absolute value on the exterior. -/
theorem physicalProjected_decay {mol : Molecule} {neutral : State mol 3} {ion : State mol 2}
    (hn : neutral.IsGround) (hi : ion.IsNormalized)
    {b ρ : R3 → ℝ} (hb : Continuous b) (hρc : Continuous ρ)
    (hbEq : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      neutral ion (oneConfig x)).re)
    (hρ : ρ =ᵐ[volume] densityOf neutral.spinor) :
    ∀ ε > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ → |b x| < ε := by
  intro ε hε
  obtain ⟨L, hL⟩ := neutralNorm_decay hn hρ hρc (ε / 4) (by linarith)
  refine ⟨L, fun x hx => (physicalProjected_abs_le_root hi hb hρc hbEq hρ x).trans_lt ?_⟩
  linarith [hL x hx]

/-- A finite reference-site combination decays for every positive
exponential rate, regardless of the power correction. -/
theorem signedSiteReference_decay {ι : Type*} [Fintype ι]
    {κ p : ℝ} (hκ : 0 < κ) (site : ι → R3) (c : ι → ℝ) :
    ∀ ε > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ →
      |∑ i, c i * radialSiteWeight κ p ‖x - site i‖| < ε := by
  have hT (i : ι) :
      Tendsto (fun x : R3 => c i * radialSiteWeight κ p ‖x - site i‖) (cobounded R3) (𝓝 0) := by
    have hd : Tendsto (fun x : R3 => ‖x - site i‖) (cobounded R3) atTop := by
      refine tendsto_atTop.2 fun L => ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (L + ‖site i‖)] with x hx
      have h := norm_le_insert' x (site i)
      linarith
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p κ hκ).comp hd
    have he : (fun x : R3 => radialSiteWeight κ p ‖x - site i‖) =
        fun x => ‖x - site i‖ ^ p * Real.exp (-κ * ‖x - site i‖) := by
      funext x
      unfold radialSiteWeight
      rw [mul_comm]
    rw [show (fun x : R3 => c i * radialSiteWeight κ p ‖x - site i‖) = fun x =>
      c i * (‖x - site i‖ ^ p * Real.exp (-κ * ‖x - site i‖)) from
        funext fun x => congrArg (fun z : ℝ => c i * z) (congrFun he x)]
    simpa only [mul_zero] using (tendsto_const_nhds.mul h :
      Tendsto (fun x : R3 => c i * (‖x - site i‖ ^ p * Real.exp (-κ * ‖x - site i‖)))
        (cobounded R3) (𝓝 (c i * 0)))
  have hSum : Tendsto (fun x : R3 => ∑ i, c i * radialSiteWeight κ p ‖x - site i‖)
      (cobounded R3) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hT i)
  intro ε hε
  have hE := hSum.eventually (Ioo_mem_nhds (by linarith : -ε < 0) hε)
  obtain ⟨L, _, hL⟩ := Filter.hasBasis_cobounded_norm.mem_iff.1 hE
  exact ⟨L, fun x hx => abs_lt.mpr (hL hx)⟩

/-- Decay of the difference used in the finite-sphere signed comparison
follows from the two actual carriers. -/
theorem physicalSignedDifference_decay {mol : Molecule} {neutral : State mol 3}
    {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsNormalized)
    {b ρ : R3 → ℝ} (hb : Continuous b) (hρc : Continuous ρ)
    (hbEq : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      neutral ion (oneConfig x)).re)
    (hρ : ρ =ᵐ[volume] densityOf neutral.spinor)
    {ι : Type*} [Fintype ι] {κ p : ℝ} (hκ : 0 < κ) (site : ι → R3) (c : ι → ℝ) :
    ∀ ε > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ →
      |b x - ∑ i, c i * radialSiteWeight κ p ‖x - site i‖| < ε := by
  intro ε hε
  obtain ⟨L, hL⟩ := physicalProjected_decay hn hi hb hρc hbEq hρ (ε / 2) (by linarith)
  obtain ⟨L', hL'⟩ := signedSiteReference_decay (p := p) hκ site c (ε / 2) (by linarith)
  refine ⟨max L L', fun x hx => (abs_sub _ _).trans_lt ?_⟩
  linarith [hL x ((le_max_left _ _).trans hx), hL' x ((le_max_right _ _).trans hx)]

end MolecularGround.Fractional.ReciprocalCrossing
