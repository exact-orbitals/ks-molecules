module

public import MolecularGround.Analysis.ContinuumWeightedCoerciveAssembly

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The mass part of the contour norm is integrable for the weighted
H¹ state; the inner contribution costs arbitrarily small Hardy kinetic
energy plus localized mass. -/
theorem continuumWeightedMass_inner_bound
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (μ : ℝ→ℝ) (Eabs L ε : ℝ) (hE : 0≤Eabs) (hε : 0<ε) (v w : H)
    (h0 : J none w =ᵐ[volume] fun x => (Real.exp (μ ‖x‖):ℂ)*J none v x) :
    Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
    (∫ x in ball (0:R3) L, continuumWeightedMassDensity J μ Eabs v x) ≤
      4*ε*(∑ i : Fin 3,‖J (some i) w‖^2)+(1/(4*ε)+Eabs)*‖continuumBallMultiplier L (J none w)‖^2 := by
  let f : R3→ℂ := fun x => J none w x
  let a : R3→ℂ := fun x => ‖x‖⁻¹ • f x
  have hh := (hG w).hardy isRelative_id (0:R3)
  have ha : MemLp a 2 volume := by simpa [a,f,ContinuousLinearMap.id_apply,id] using hh.1
  have hf := (hG w).memLp
  have hA := ha.integrable_norm_pow two_ne_zero
  have hF := hf.integrable_norm_pow two_ne_zero
  have hIF : Integrable (fun x => ‖a x‖*‖f x‖) := by
    have hp := integrable_inner_of_memLp ha hf
    apply hp.norm.congr
    filter_upwards [] with x
    change ‖inner ℝ (a x) (f x)‖=‖a x‖*‖f x‖
    unfold a
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)),abs_of_nonneg (by positivity)]
    ring
  let Q : R3→ℝ := fun x => ‖a x‖*‖f x‖+Eabs*‖f x‖^2
  have hQI : Integrable Q := hIF.add (hF.const_mul _)
  have hEq : Q =ᵐ[volume] continuumWeightedMassDensity J μ Eabs v := by
    filter_upwards [h0] with x hx
    unfold Q continuumWeightedMassDensity a f
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),hx,div_eq_mul_inv]
    ring
  refine ⟨hQI.congr hEq,?_⟩
  have hYoung (x : R3) : Q x≤ε*‖a x‖^2+(1/(4*ε)+Eabs)*‖f x‖^2 := by
    unfold Q
    have hs := sq_nonneg (2*ε*‖a x‖-‖f x‖)
    apply le_of_mul_le_mul_left _ (show 0<4*ε by positivity)
    have he : 4*ε*(ε*‖a x‖^2+(1/(4*ε)+Eabs)*‖f x‖^2)=
      4*ε^2*‖a x‖^2+(1+4*ε*Eabs)*‖f x‖^2 := by field_simp
    rw [he]
    nlinarith
  have hI := integral_mono_ae hQI.integrableOn ((hA.const_mul ε).add (hF.const_mul (1/(4*ε)+Eabs))).integrableOn
    (μ:=volume.restrict (ball (0:R3) L)) (ae_of_all _ hYoung)
  have hIA : (∫ x in ball (0:R3) L,‖a x‖^2)≤∫ x,‖a x‖^2 :=
    setIntegral_le_integral hA (ae_of_all _ fun x => sq_nonneg _)
  have hHardy : (∫ x,‖a x‖^2)≤4*(∑ i : Fin 3,‖J (some i) w‖^2) := by
    have hs : (∫ x,‖a x‖^2)≤4*(∑ i : Fin 3,∫ x,‖J (some i) w x‖^2) := by
      simpa [a,f,ContinuousLinearMap.id_apply,id] using hh.2
    have he (i : Fin 3) : (∫ x,‖J (some i) w x‖^2)=‖J (some i) w‖^2 := by
      rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _)]
    simpa only [he] using hs
  have hA' := mul_le_mul_of_nonneg_left (hIA.trans hHardy) hε.le
  have hSplit : (∫ x in ball (0:R3) L, ε*‖a x‖^2+(1/(4*ε)+Eabs)*‖f x‖^2)=
      ε*(∫ x in ball (0:R3) L,‖a x‖^2)+(1/(4*ε)+Eabs)*(∫ x in ball (0:R3) L,‖f x‖^2) := by
    rw [integral_add ((hA.const_mul ε).integrableOn) ((hF.const_mul (1/(4*ε)+Eabs)).integrableOn),integral_const_mul,integral_const_mul]
  change (∫ x in ball (0:R3) L,Q x)≤∫ x in ball (0:R3) L, ε*‖a x‖^2+(1/(4*ε)+Eabs)*‖f x‖^2 at hI
  rw [hSplit] at hI
  have hQeq : (∫ x in ball (0:R3) L,Q x)=∫ x in ball (0:R3) L,continuumWeightedMassDensity J μ Eabs v x :=
    integral_congr_ae (hEq.filter_mono (ae_mono Measure.restrict_le_self))
  rw [hQeq] at hI
  have hFeq : (∫ x in ball (0:R3) L,‖f x‖^2)=‖continuumBallMultiplier L (J none w)‖^2 :=
    (continuumBallMultiplier_normSq L (J none w)).symm
  rw [hFeq] at hI
  linarith

end MolecularGround

