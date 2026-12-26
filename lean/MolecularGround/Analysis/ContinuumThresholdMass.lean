module

public import MolecularGround.Analysis.ContinuumThresholdDirectStep

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Weighted inverse-radius mass is controlled by the exact X norm. -/
theorem continuumThresholdWeightedMass_le_X
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ → ℝ) (Eabs : ℝ) (hE : 0≤Eabs)
    (hm : ContDiff ℝ ∞ μ) (v : H)
    (hKI : Integrable (continuumWeightedKineticDensity J μ v))
    (hMI : Integrable (continuumWeightedMassDensity J μ Eabs v)) :
    let hF := continuumWeightedSourceLeft_memLp J μ Eabs hE hm v hMI
    ‖hF.toLp _‖≤continuumWeightedXNorm J μ Eabs v := by
  intro hF
  have hSq := continuumWeightedSourceLeft_norm_bound J μ Eabs hE v hF hMI
  have hK : 0≤∫ x,continuumWeightedKineticDensity J μ v x := by
    apply integral_nonneg_of_ae
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    exact continuumWeightedKineticDensity_nonneg J μ v x (by simpa using hx)
  unfold continuumWeightedXNorm
  exact Real.le_sqrt_of_sq_le (hSq.trans (le_add_of_nonneg_left hK))

/-- On a fixed ball, the inverse-radius mass controls the local ordinary
L² norm, with the exact factor sqrt radius. -/
theorem continuumThresholdBallMass_le (f : R3 → ℂ) (L : ℝ) (hL : 0≤L)
    (hf : MemLp f 2 (volume.restrict (ball 0 L)))
    (hInv : MemLp (continuumInverseRadiusMass f) 2 volume) :
    Real.sqrt (∫ x in ball (0:R3) L,‖f x‖^2)≤Real.sqrt L*‖hInv.toLp _‖ := by
  have hInvI := hInv.integrable_norm_pow two_ne_zero
  have hSq : (∫ x in ball (0:R3) L,‖f x‖^2)≤L*‖hInv.toLp _‖^2 := by
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hInv,←integral_const_mul]
    rw [←integral_indicator measurableSet_ball]
    have hI : IntegrableOn (fun x=>‖f x‖^2) (ball (0:R3) L) := hf.integrable_norm_pow two_ne_zero
    apply integral_mono_ae (hI.integrable_indicator measurableSet_ball) (hInvI.const_mul L)
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    have hx' : x≠0 := by simpa using hx
    have hr := norm_pos_iff.2 hx'
    by_cases hB : x∈ball (0:R3) L
    · simp only [Set.indicator_of_mem hB]
      have hR : ‖x‖≤L := (by simpa [mem_ball,dist_zero_right] using hB : ‖x‖<L).le
      unfold continuumInverseRadiusMass
      rw [Real.norm_of_nonneg (by positivity : 0≤(Real.sqrt ‖x‖)⁻¹*‖f x‖),mul_pow,inv_pow,Real.sq_sqrt hr.le]
      rw [show L*(‖x‖⁻¹*‖f x‖^2)=L*‖f x‖^2/‖x‖ by ring]
      have hh := mul_le_mul_of_nonneg_right hR (sq_nonneg ‖f x‖)
      apply (le_div_iff₀ hr).2
      nlinarith only [hh]
    · simp [Set.indicator_of_notMem hB]
      positivity
  have hR : 0≤∫ x in ball (0:R3) L,‖f x‖^2 := integral_nonneg fun _=>sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt hR,mul_pow,Real.sq_sqrt hL]
  exact hSq

/-- Dropping a nonnegative stretched weight decreases the inverse-radius
mass norm. The weighted L² field is a Lp representative. -/
theorem continuumThresholdUnweightedInverse_norm (f : R3 → ℂ) (μ : ℝ → ℝ) (hμ : Continuous μ)
    (hμp : ∀ r,0≤μ r)
    (hf : MemLp (fun x => (Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖) 2 volume) :
    ∃ h : MemLp (continuumInverseRadiusMass f) 2 volume,‖h.toLp _‖≤‖hf.toLp _‖ := by
  let a : R3 → ℝ := fun x=>Real.exp (-μ ‖x‖)
  have ha : Continuous a := by unfold a;fun_prop
  have hB : ∀ x,|a x|≤1 := by
    intro x
    unfold a
    rw [abs_of_nonneg (Real.exp_nonneg _),←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith [hμp ‖x‖])
  have hp := memLp_smul_of_bounded ha.aestronglyMeasurable hB hf
  have he : (fun x=>a x • ((Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖))=ᵐ[volume] continuumInverseRadiusMass f := by
    filter_upwards [] with x
    unfold a continuumInverseRadiusMass
    rw [smul_eq_mul,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  let h : MemLp (continuumInverseRadiusMass f) 2 volume := (memLp_congr_ae he).1 hp
  refine ⟨h,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  apply ENNReal.toReal_mono hf.eLpNorm_ne_top
  apply eLpNorm_mono_ae h.aestronglyMeasurable
  filter_upwards [] with x
  unfold continuumInverseRadiusMass
  have h0 : 0≤(Real.sqrt ‖x‖)⁻¹*‖f x‖ := by positivity
  have h1 : 1≤Real.exp (μ ‖x‖) := by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (hμp _)
  rw [Real.norm_of_nonneg h0,Real.norm_of_nonneg (by positivity : 0≤(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖f x‖)]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (show 0≤(Real.sqrt ‖x‖)⁻¹ by positivity)) (norm_nonneg (f x))]

/-- A source supported in the fixed ball has weighted source norm bounded
by sqrt L times its ordinary L² norm, for the weight flat there. -/
theorem continuumThresholdCompactSource_norm (g : R3 → ℂ) (μ : ℝ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : MemLp g 2 volume) (hμ : Continuous μ)
    (h0 : ∀ x∉ball (0:R3) L,g x=0) (hflat : ∀ r<L,μ r=0) :
    ∃ hs : MemLp (continuumWeightedSourceRight μ g) 2 volume,‖hs.toLp _‖≤Real.sqrt L*‖hg.toLp _‖ := by
  have hm : AEStronglyMeasurable (continuumWeightedSourceRight μ g) volume :=
    ((Real.continuous_sqrt.comp continuous_norm).aestronglyMeasurable.mul ((Real.continuous_exp.comp (hμ.comp continuous_norm)).aestronglyMeasurable)).mul hg.norm.aestronglyMeasurable
  have hb : ∀ᵐ x,‖continuumWeightedSourceRight μ g x‖≤Real.sqrt L*‖g x‖ := by
    filter_upwards [] with x
    unfold continuumWeightedSourceRight
    by_cases hB : x∈ball (0:R3) L
    · have hx' : ‖x‖<L := by simpa [mem_ball,dist_zero_right] using hB
      rw [hflat _ hx',Real.exp_zero,mul_one,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx'.le) (norm_nonneg _)
    · simp [h0 x hB]
  let hs := hg.of_le_mul (c:=Real.sqrt L) hm hb
  refine ⟨hs,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hb
  have htop : ENNReal.ofReal (Real.sqrt L)*eLpNorm g 2 volume≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top
  have hh := ENNReal.toReal_mono htop (h (2:ENNReal))
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hh

end MolecularGround
