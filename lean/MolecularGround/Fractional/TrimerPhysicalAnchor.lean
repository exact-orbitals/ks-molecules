module

public import MolecularGround.Fractional.TrimerLocalizedTrialGraph
public import MolecularGround.Fractional.TrimerCylinderLower

/-! Uniform control of the weighted frame discrepancy at a physical site. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

theorem eventually_neutral_site_bound (R : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ i, ‖g.position i‖ ≤ D) →
      ∀ P : PhysicalPair g, ∀ᵐ x, ∀ i, x ∈ siteBall g R i →
        contactSectorVectorDensity P.neutral x ≤ 25 := by
  obtain ⟨B,hB,h⟩ := AtomicTrial.localizedTrialApproximation
  filter_upwards [h,eventually_ge_atTop (B+1),tendsto_log_atTop.eventually (eventually_ge_atTop R)]
    with D hd hD hl g hg P
  obtain ⟨r,K,T,v,hR,hv,hu,he⟩ := hd g hg P
  have hp : 0 < D := by linarith
  have hb : B/D^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  filter_upwards [he,tagged_trial_error T g v hv P,taggedFiber_norm P.neutral] with x hx ht hn i hi
  have hs := ht.trans_le (hx ⟨i,by change dist x (g.position i) ≤ R at hi;linarith⟩)
  have hh : ‖taggedFiber P.neutral x - T.localizedFiber g v hv x‖ ≤ B/D^2 :=
    le_of_sq_le_sq hs (by positivity)
  have h₀ (y : R3) : T.u y ^2 ≤ 4 := by
    have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg y))
    have h₂ : exp (-‖y‖)/√π ≤ 1 := (div_le_one (sqrt_pos.mpr pi_pos)).mpr
      (h₁.trans (one_le_sqrt.mpr (by linarith [pi_gt_three])))
    have h₃ : 0 ≤ exp (-‖y‖)/√π := by positivity
    obtain ⟨h₄,h₅⟩ := abs_le.mp (hu y)
    nlinarith
  have h₁ : ‖T.localizedFiber g v hv x‖ ^ 2 ≤ 12 := by
    rw [T.localizedFiber_norm g v hv hR,Fin.sum_univ_three]
    exact (add_le_add (add_le_add (h₀ _) (h₀ _)) (h₀ _)).trans (by norm_num)
  rw [← hn]
  have : ‖T.localizedFiber g v hv x‖ ≤ 4 := by nlinarith
  nlinarith [norm_sub_norm_le (taggedFiber P.neutral x) (T.localizedFiber g v hv x),
    norm_nonneg (taggedFiber P.neutral x)]

theorem physical_site_approx {D R t : ℝ} (g : EquilateralTrimer D) (P : PhysicalPair g)
    (ht : 0 ≤ t) (ht' : t ≤ 1/200000)
    (hN : ∀ᵐ x, ∀ i, x ∈ siteBall g R i → contactSectorVectorDensity P.neutral x ≤ 25)
    {W : R3 → OrbitalFactorSpace} (hw : LocallyMemLp univ W 2) (hu : ∀ᵐ x, ‖W x‖ = 1)
    {v : Fin 3 → OrbitalFactorSpace} (hv : ∀ i, ‖v i‖ = 1) (he : v 1 = v 2)
    (hs : ∀ i, (∫ x in siteBall g R i, ‖W x - v i‖^2) ≤ 1/10^12) :
    SiteApprox g R (P.density t) W v := by
  have hpair (i : Fin 3) :
      IntegrableOn (fun x => P.density t x * ‖W x - v i‖) (siteBall g R i) ∧
      (∫ x in siteBall g R i, P.density t x * ‖W x - v i‖) ≤ 1/10000 := by
    let A := siteBall g R i
    let N := contactSectorVectorDensity P.neutral
    let I := contactSectorVectorDensity P.ion
    have hi : Integrable N := contactSectorVectorDensity_integrable _
    have hj : Integrable I := contactSectorVectorDensity_integrable _
    have hA : IsCompact A := isCompact_closedBall _ _
    have : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ];exact hA.measure_lt_top⟩
    have hW := hw _ (subset_univ _) hA
    have hsq : IntegrableOn (fun x => ‖W x - v i‖^2) A :=
      (hW.sub (memLp_const (v i))).integrable_norm_pow two_ne_zero
    have hdom : ∀ᵐ x ∂volume.restrict A, P.density t x * ‖W x - v i‖ ≤
        1/10^6 * N x + 25*10^6 * ‖W x - v i‖^2 + 2*t*I x := by
      filter_upwards [ae_restrict_of_ae hu,ae_restrict_of_ae hN,ae_restrict_mem hA.measurableSet]
        with x hx hn ha
      have hn' : N x ≤ 25 := hn i ha
      have h₀ : 0 ≤ N x := contactSectorVectorDensity_nonneg _ _
      have h₁ : 0 ≤ I x := contactSectorVectorDensity_nonneg _ _
      have h₂ : ‖W x - v i‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hx,hv];norm_num)
      have h₃ : ‖W x - v i‖ ≤ 1/10^6 + 10^6 * ‖W x - v i‖^2 := by
        nlinarith [sq_nonneg (1000000*‖W x-v i‖-1)]
      change ((1-t)*N x + t*I x)*_ ≤ _
      linarith only [mul_le_mul_of_nonneg_left h₃ h₀,
        mul_le_mul_of_nonneg_right hn' (sq_nonneg ‖W x-v i‖),
        mul_nonneg (mul_nonneg ht h₀) (norm_nonneg (W x-v i)),
        mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht h₁)]
    have hU := ((hi.integrableOn.const_mul (1/10^6)).add
      (hsq.const_mul (25*10^6))).add (hj.integrableOn.const_mul (2*t))
    have hL : IntegrableOn (fun x => P.density t x * ‖W x-v i‖) A :=
      hU.mono_nonneg (((P.integrable t).integrableOn (s := A)).aestronglyMeasurable.mul
        (hW.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
        (ae_of_all _ fun x => mul_nonneg (P.nonneg ht (by linarith) x) (norm_nonneg _)) hdom
    refine ⟨hL,(integral_mono_ae hL hU hdom).trans ?_⟩
    rw [integral_add' ((hi.integrableOn.const_mul _).add (hsq.const_mul _)) (hj.integrableOn.const_mul _),
      integral_add' (hi.integrableOn.const_mul _) (hsq.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul]
    have hn := setIntegral_le_integral (s := A) hi (ae_of_all _ (contactSectorVectorDensity_nonneg _))
    have hi' := setIntegral_le_integral (s := A) hj (ae_of_all _ (contactSectorVectorDensity_nonneg _))
    unfold N at hn
    unfold I at hi'
    rw [integral_contactSectorVectorDensity _ P.hn.1.1] at hn
    rw [integral_contactSectorVectorDensity _ P.hi.1.1] at hi'
    norm_num at hn hi'
    unfold A N I at *
    linarith only [hn,hs i,mul_le_mul_of_nonneg_left hi' ht,ht']
  exact ⟨hv,he,fun i => (hpair i).1,fun i => (hpair i).2⟩

end MolecularGround.Fractional.Trimer
