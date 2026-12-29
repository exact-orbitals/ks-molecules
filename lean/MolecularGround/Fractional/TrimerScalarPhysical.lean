module

public import MolecularGround.Fractional.TrimerNeutralLocalWeak
public import MolecularGround.Fractional.TrimerScalarWeak
public import MolecularGround.Fractional.TrimerNeutralNormDecay
public import MolecularGround.Fractional.TrimerNeutralExteriorWeak
public import MolecularGround.Fractional.TrimerLocalizedTrialGraph

/-! Physical comparison in the full nearest-site exterior. -/

open MeasureTheory Filter Set Topology Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem siteSum_le_taggedCorrection {D κ : ℝ} {g : EquilateralTrimer D}
    (hD : 1 < D) {x : R3} (hd : D^2 ≤ siteDistance g x) :
    siteSum g κ x ≤ taggedCorrection g κ x := by
  rw [siteSum_eq_shifted,taggedCorrection]
  apply Finset.sum_le_sum
  intro i _
  have hr : D^2 ≤ dist x (g.position i) := by rw [dist_eq_norm_sub];exact hd.trans (siteDistance_le g x i)
  have hr' : 0 < dist x (g.position i) := (by positivity : 0 < D^2).trans_le hr
  have hlog := log_pos hD
  have hl : log D ≤ dist x (g.position i) := by
    nlinarith [log_le_sub_one_of_pos (by linarith : 0 < D)]
  apply le_mul_of_one_le_left (radialSiteWeight_pos hr').le
  have h1 := one_div_le_one_div_of_le hlog hl
  have h2 : 1 ≤ 1/D^2 * dist x (g.position i) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
  unfold nearestCorrection
  rw [show (2:ℝ)/log D = 1/log D + 1/log D by ring]
  linarith [show 0 < 1/log D by positivity]

theorem eventually_far_norm_floor :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) (ρ : R3 → ℝ),
      ρ =ᵐ[volume] densityOf P.neutral.spinor → Continuous ρ →
      ∀ x, D^4/2 < siteDistance g x → 0 < √(ρ x) →
        ContDiffAt ℝ 2 (fun y => √(ρ y)) x ∧
        2*(P.neutralRate^2/2-1/siteDistance g x-(E*D)/siteDistance g x^2)*√(ρ x) ≤
          Δ (fun y => √(ρ y)) x := by
  obtain ⟨C,δ,hC,hδ,h⟩ := eventually_neutralNormWeakLower
  refine ⟨2+4*(6+2*C),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 8,eventually_ge_atTop (4/δ),
    eventually_rates (ε := 1) (by norm_num)] with D h hD hD' hk g hg P ρ hρ hc
  obtain ⟨ρ',hρ',hc',_,_,hw⟩ := h g hg P.neutral P.ion P.hn.1 P.hi.1
  obtain ⟨ρ'',hρ'',hc'',_,hs,_⟩ := neutralSmoothDensityData P.hn.1
  rw [← Measure.eq_of_ae_eq (hρ.trans hρ'.symm) hc hc'] at hw
  rw [← Measure.eq_of_ae_eq (hρ.trans hρ''.symm) hc hc''] at hs
  let Ω := {x : R3 | max (2*D) (4/δ) < ‖x‖}
  have hD₀ : 0 < D := by linarith
  have hΩ (x : R3) (hx : x ∈ Ω) : 2*D < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hpos (x : R3) (hx : x ∈ Ω) : 0 < siteDistance g x := by
    linarith [(siteDistance_radius g hg x).2,hΩ x hx]
  have hn (x : R3) (hx : x ∈ Ω) : 0 < ‖x‖ := by linarith [hΩ x hx]
  have hr : ContinuousOn (fun y : R3 => ‖y‖) Ω := continuous_norm.continuousOn
  have hv : ContinuousOn (neutralExteriorPotential P.neutral P.ion C D) Ω :=
    (continuousOn_const.sub (continuousOn_const.div hr fun y hy => (hn y hy).ne')).sub
      (continuousOn_const.div (hr.pow 2) fun y hy => pow_ne_zero _ (hn y hy).ne')
  intro x hx hx'
  have hd := (siteDistance_radius g hg x).1
  have h4 := pow_le_pow_right₀ (show 1 ≤ D by linarith) (by decide : 2 ≤ (4:ℕ))
  have hxΩ : x ∈ Ω := by
    change max (2*D) (4/δ) < ‖x‖
    apply max_lt <;> nlinarith
  obtain ⟨hu,hΔ⟩ := weak_to_positive_laplacian g
    (isOpen_lt continuous_const continuous_norm) hc hs hpos hv hw x hxΩ hx'
  refine ⟨hu,le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (show (0:ℝ) ≤ 2 by norm_num)) hx'.le) hΔ⟩
  rw [(hk g P).2.1]
  exact far_floor_compare (by positivity) hD₀ (by linarith [hΩ x hxΩ]) (hpos x hxΩ) hd

theorem eventually_neutralNorm_siteSum :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) (ρ : R3 → ℝ),
      ρ =ᵐ[volume] densityOf P.neutral.spinor → Continuous ρ →
      ∀ x, log D + 1/2 ≤ siteDistance g x →
        √(ρ x) ≤ K * siteSum g P.neutralRate x := by
  obtain ⟨K,hK,hb⟩ := eventually_normBoundary AtomicTrial.localizedTrialApproximation
  obtain ⟨E,hE,hF⟩ := eventually_far_norm_floor
  obtain ⟨C,δ,hC,hδ,h⟩ := eventually_neutralNormWeakLocalLower
  refine ⟨12*K,by positivity,?_⟩
  filter_upwards [hb,hF,h,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/δ)),
    eventually_rates (ε := 1) (by norm_num),eventually_scalarEnvelope
      (by positivity : 0 ≤ 2*C) hE] with D hb hF h hlog hk henv g hg P ρ hρ hc
  have hd : densityOf P.neutral.spinor = contactSectorVectorDensity P.neutral := by
    unfold densityOf contactSectorVectorDensity
    congr 1
    funext j x
    exact P.neutral.length_sq x
  refine henv g (hk g P).1 hK (continuous_sqrt.comp hc)
    (neutralNorm_decay P.hn.1 hρ hc) ?_ (hF g hg P ρ hρ hc)
    (hb g hg P ρ (by rwa [← hd]) hc)
  obtain ⟨ρ',hρ',hc',_,_,hw⟩ := h g P.neutral P.ion P.hn.1 P.hi.1
  obtain ⟨ρ'',hρ'',hc'',_,hs,_⟩ := neutralSmoothDensityData P.hn.1
  rw [← Measure.eq_of_ae_eq (hρ.trans hρ'.symm) hc hc'] at hw
  rw [← Measure.eq_of_ae_eq (hρ.trans hρ''.symm) hc hc''] at hs
  let Ω := {x | 4/δ < siteDistance g x ∧ siteDistance g x < D^4}
  have hr := siteDistance_continuous g
  have ho : IsOpen Ω := (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
  have hp (x : R3) (hx : x ∈ Ω) : 0 < siteDistance g x :=
    (show 0 < 4/δ by positivity).trans hx.1
  have hv : ContinuousOn (neutralLocalPotential g P.neutral P.ion C) Ω :=
    (continuousOn_const.sub (continuousOn_const.div hr.continuousOn fun y hy => (hp y hy).ne')).sub
      (continuousOn_const.div (hr.continuousOn.pow 2) fun y hy => pow_ne_zero _ (hp y hy).ne')
  intro x hx hx' hu
  rw [(hk g P).2.1]
  exact weak_to_positive_laplacian g ho hc hs hp hv hw x ⟨by linarith,hx'⟩ hu

end MolecularGround.Fractional.ReciprocalCrossing
