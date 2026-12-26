module

public import MolecularGround.Analysis.ContinuumWeightedSourceEstimate
public import MolecularGround.Analysis.ContinuumWeightedCoerciveAssembly

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def continuumWeightedSourceLeft (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (v : H) (x : R3) : ℝ :=
  (Real.sqrt ‖x‖)⁻¹ * Real.exp (μ ‖x‖)*‖J none v x‖

def continuumWeightedSourceRight (μ : ℝ→ℝ) (s : R3→ℂ) (x : R3) : ℝ :=
  Real.sqrt ‖x‖*Real.exp (μ ‖x‖)*‖s x‖

theorem continuumWeightedSourceLeft_memLp
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (Eabs : ℝ) (hE : 0≤Eabs) (hm : ContDiff ℝ ∞ μ) (v : H)
    (hM : Integrable (continuumWeightedMassDensity J μ Eabs v)) :
    MemLp (continuumWeightedSourceLeft J μ v) 2 volume := by
  have hJ : AEMeasurable (fun x => J none v x) volume := (Lp.memLp (J none v)).aestronglyMeasurable.aemeasurable
  have hμ : Measurable μ := hm.continuous.measurable
  have hmeas : AEStronglyMeasurable (continuumWeightedSourceLeft J μ v) volume := by
    apply AEMeasurable.aestronglyMeasurable
    unfold continuumWeightedSourceLeft
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  apply hM.mono' (hmeas.norm.pow 2)
  filter_upwards [] with x
  have hV : 0≤Real.exp (μ ‖x‖)*‖J none v x‖ := by positivity
  unfold continuumWeightedSourceLeft continuumWeightedMassDensity
  dsimp only
  change ‖‖(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖J none v x‖‖^2‖≤_
  rw [Real.norm_of_nonneg (by positivity : 0≤(Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖J none v x‖),
    Real.norm_of_nonneg (by positivity : 0≤((Real.sqrt ‖x‖)⁻¹*Real.exp (μ ‖x‖)*‖J none v x‖)^2),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),mul_pow,mul_pow,inv_pow,Real.sq_sqrt (norm_nonneg x)]
  have hp : 0≤Eabs*(Real.exp (μ ‖x‖)*‖J none v x‖)^2 := by positivity
  linarith only [hp,show (‖x‖)⁻¹*(Real.exp (μ ‖x‖))^2*‖J none v x‖^2=
    (Real.exp (μ ‖x‖)*‖J none v x‖)^2/‖x‖ by ring]

/-- The contour source integral with the constructed weighted
Sobolev test satisfies the two weighted-L² pairing estimate. -/
theorem continuumContourWeightedSource_bound
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ θ τ β : ℝ→ℝ) (s : R3→ℂ) (T Eabs : ℝ)
    (hT : 0≤T) (hτ : ∀ r, |τ r|≤T)
    (hE : 0≤Eabs) (hm : ContDiff ℝ ∞ μ) (v u : H)
    (hM : Integrable (continuumWeightedMassDensity J μ Eabs v))
    (hS : MemLp (continuumWeightedSourceRight μ s) 2 volume)
    (htest : ∀ᵐ x, star (J none u x) =
      Complex.exp (((θ ‖x‖-β ‖x‖:ℝ):ℂ)*Complex.I)*(Real.exp (μ ‖x‖):ℂ)^2*star (J none v x)) :
    let hF := continuumWeightedSourceLeft_memLp J μ Eabs hE hm v hM
    ‖∫ x,star (J none u x)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*s x‖≤
      (1+T)*(‖hF.toLp _‖*‖hS.toLp _‖) := by
  intro hF
  apply continuumWeightedSource_bound _ _ _ hF hS (1+T) (by positivity)
  filter_upwards [htest,isRelative_id.ae_ne (0:R3)] with x hx hx0
  have hxne : x≠0 := by simpa using hx0
  have hr : 0<‖x‖ := norm_pos_iff.2 hxne
  have hq := (continuumContourQP_norm (θ ‖x‖) (τ ‖x‖)).2
  have hq' : ‖continuumContourQP (θ ‖x‖) (τ ‖x‖)‖≤1+T := hq.trans (by linarith [hτ ‖x‖])
  have he := Complex.norm_exp_ofReal_mul_I (θ ‖x‖-β ‖x‖)
  rw [hx,norm_mul,norm_mul,norm_mul,norm_mul,he,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _),norm_star]
  unfold continuumWeightedSourceLeft continuumWeightedSourceRight
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq' (show 0≤Real.exp (μ ‖x‖)^2*‖J none v x‖ by positivity)) (norm_nonneg (s x))
  have hR : (Real.sqrt ‖x‖)⁻¹ * Real.exp (μ ‖x‖)*‖J none v x‖ *
      (Real.sqrt ‖x‖*Real.exp (μ ‖x‖)*‖s x‖)=
      Real.exp (μ ‖x‖)^2*‖J none v x‖*‖s x‖ := by field_simp [Real.sqrt_ne_zero'.2 hr]
  rw [hR]
  nlinarith only [hprod]

end MolecularGround

