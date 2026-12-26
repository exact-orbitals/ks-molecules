module

public import MolecularGround.Analysis.FlatPointwiseEnergy

/-!
# The integrated lower bound

The bound at every point gives a lower bound for the weighted norm of `(-½Δ + ½D²) g`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
 [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- The integral of the lower bound at every point, for functions with values in a Hilbert space. -/
theorem flat_integrate_coercive {D B sigma R : ℝ} (hD : 0 < D)
    (hB : 0 ≤ B) (hs : 0 ≤ sigma) (hR : 0 < R)
    {η : E → ℝ} {F w : E → ℝ} (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    (hF_eq : ∀ x, R ≤ ‖x‖ → F x = flatExponent D B sigma R η x)
    (hpoint : ∀ (x : E), R ≤ ‖x‖ → ∀ (v : E → H) (g : ι → E → H),
        (D^2/20)*(flatB B (sigma*R) R ‖x‖/‖x‖^2)*‖v x‖^2 ≤
        ‖drift F v g x‖^2+freeGradientTerm F w g x+freeScalarTerm D F w x*‖v x‖^2)
    {v l : E → H} {dv : ι → E → H} (hv : HasH2Laplacian v dv l) (hc : HasCompactSupport v)
    (hvs : ∀ x, v x ≠ 0 → R ≤ ‖x‖) :
    ENNReal.ofReal (D^2/20) * (eLpNorm (fun x =>
        (flatMassWeight B sigma R ‖x‖*Real.exp (flatExponent D B sigma R η x)) • v x) 2 volume)^2 ≤
      (eLpNorm (fun x => Real.exp (flatExponent D B sigma R η x) •
        ((-(1/2:ℝ)) • l x+(D^2/2) • v x)) 2 volume)^2 := by
  let a := fun x => Real.exp (F x)
  let u := fun x => a x • v x
  let du := fun i x => a x • dv i x + partialDeriv i a x • v x
  let lu := fun x => a x • l x + (2:ℝ) • ∑ i,partialDeriv i a x • dv i x + Δ a x • v x
  have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.comp hF
  have hu : HasH2Laplacian u du lu := hv.smul hc ha
  have huc : HasCompactSupport u := HasCompactSupport.intro hc.isCompact fun x hx => by simp [u,image_eq_zero_of_notMem_tsupport hx]
  let s : Set E := {x | R ≤ ‖x‖}
  have hsclosed : IsClosed s := isClosed_le continuous_const continuous_norm
  have h0v : ∀ x ∉ s, v x = 0 := fun x hx => by by_contra hh; exact hx (hvs x hh)
  have h0u : ∀ x ∉ s, u x = 0 := fun x hx => by simp [u,h0v x hx]
  have hder := flat_ae_derivative_support hu hsclosed h0u
  have hderv := flat_ae_derivative_support hv hsclosed h0v
  let m := fun x : E => flatMassWeight B sigma R ‖x‖
  let z := fun x : E => m x • u x
  let f := fun x : E => freeSymmetric D F u lu x + drift F u du x
  have heqf : ∀ x, f x = a x • ((-(1/2:ℝ)) • l x+(D^2/2) • v x) :=
    fun x => flat_conjugation hF v l dv x
  have hmMeas : Measurable m := by unfold m flatMassWeight; fun_prop
  let C := √(B+sigma*R/4)/R
  have hC : 0 ≤ C := by positivity
  have hz : MemLp z 2 volume := by
    refine (hu.hasH1Gradient.memLp.norm.const_mul C).mono' (hmMeas.aestronglyMeasurable.smul hu.hasH1Gradient.memLp.aestronglyMeasurable) ?_
    filter_upwards [] with x
    by_cases hx : x ∈ s
    · have hx' : R ≤ ‖x‖ := hx
      have hr : 0 < ‖x‖ := hR.trans_le hx'
      have ht := flatTau_le_one hR hx'
      have hh : B+sigma*R*flatTau R ‖x‖/4 ≤ B+sigma*R/4 := by nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ sigma*R by positivity)]
      have hm : 0 ≤ m x := by unfold m flatMassWeight; positivity
      have hmC : m x ≤ C := by
        change √(B+sigma*R*flatTau R ‖x‖/4)/‖x‖ ≤ _
        calc _ ≤ √(B+sigma*R/4)/‖x‖ := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hh) hr.le
          _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hR hx'
      simp only [z,norm_smul,Real.norm_of_nonneg hm]
      exact mul_le_mul_of_nonneg_right hmC (norm_nonneg _)
    · simp [z,h0u x hx]
  obtain ⟨K,hK,uₙ,_,h0,h1,h2⟩ := hu.hasH1Gradient.exists_smoothing_compact huc
  let φ := fun x => (D^2-∑ j,partialDeriv j F x^2)/2
  have hφ : Continuous φ := (continuous_const.sub (continuous_finsetSum _ fun j _ => (contDiff_partialDeriv hF j).continuous.pow 2)).div_const 2
  have hSM : MemLp (freeSymmetric D F u lu) 2 volume :=
    (hu.memLp_laplacian.const_smul (-(1/2:ℝ))).add (h0.smul_continuous hK hφ).memLp_limit
  have hAM : MemLp (drift F u du) 2 volume := (h0.drift hK hF h1).memLp_limit
  have hf : MemLp f 2 volume := hSM.add hAM
  have hA := hAM.integrable_norm_pow two_ne_zero
  have hG : Integrable (freeGradientTerm F w du) := by
    unfold freeGradientTerm
    apply Integrable.sub
    · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (h1 i).integrable_mul_inner hK (contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous (h1 j).memLp_limit
    · simp only [Finset.mul_sum]
      apply integrable_finsetSum
      intro i _
      simpa only [real_inner_self_eq_norm_sq] using (h1 i).integrable_mul_inner hK hw.continuous (h1 i).memLp_limit
  have hScont : Continuous (freeScalarTerm D F w) := by
    have hF1 := fun i => (contDiff_partialDeriv hF i).continuous
    have hF2 := fun i j => (contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous
    have hq : Continuous (fun x : E => ∑ i : ι,∑ j : ι,partialDeriv i (partialDeriv j F) x*partialDeriv i F x*partialDeriv j F x) := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ((hF2 i j).mul (hF1 i)).mul (hF1 j)
    have hl := (contDiff_laplacian (contDiff_laplacian hF)).continuous
    have hΔw := (contDiff_laplacian hw).continuous
    have hp : Continuous (fun x : E => ∑ i : ι,partialDeriv i F x^2) := continuous_finsetSum _ fun i _ => (hF1 i).pow 2
    exact (((hq.sub (continuous_const.mul hl)).add (hw.continuous.mul (hp.sub continuous_const))).add (continuous_const.mul hΔw)).sub (hw.continuous.pow 2)
  have hS : Integrable (fun x => freeScalarTerm D F w x*‖u x‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK hScont h0.memLp_limit
  have hZI := hz.integrable_norm_pow two_ne_zero
  have hp : ∀ᵐ x, (D^2/20)*‖z x‖^2 ≤ ‖drift F u du x‖^2+freeGradientTerm F w du x+freeScalarTerm D F w x*‖u x‖^2 := by
    filter_upwards [hder] with x hdx
    by_cases hx : x ∈ s
    · have hr : 0 < ‖x‖ := hR.trans_le hx
      have hb : 0 ≤ flatB B (sigma*R) R ‖x‖ := by unfold flatB flatTau; positivity
      have he : ‖z x‖^2 = (flatB B (sigma*R) R ‖x‖/‖x‖^2)*‖u x‖^2 := by
        unfold z m flatMassWeight flatB flatTau
        unfold flatB flatTau at hb
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hb]
      rw [he]
      convert hpoint x hx u du using 1 <;> ring
    · obtain ⟨hdx1,hdx2⟩ := hdx hx
      simp [drift,freeGradientTerm,z,h0u x hx,hdx1]
  have hI := integral_mono_ae (hZI.const_mul (D^2/20)) ((hA.add hG).add hS) hp
  rw [integral_const_mul] at hI
  change _ ≤ ∫ x, (((fun y => ‖drift F u du y‖^2)+freeGradientTerm F w du)+(fun y => freeScalarTerm D F w y*‖u y‖^2)) x at hI
  simp only [Pi.add_apply] at hI
  have hSum : (∫ x, ‖drift F u du x‖^2+freeGradientTerm F w du x+freeScalarTerm D F w x*‖u x‖^2) =
      (∫ x,‖drift F u du x‖^2)+(∫ x,freeGradientTerm F w du x)+(∫ x,freeScalarTerm D F w x*‖u x‖^2) := by
    have hh := integral_add (hA.add hG) hS
    simp only [Pi.add_apply] at hh
    rw [integral_add hA hG] at hh
    exact hh
  rw [hSum] at hI
  have hcomm := freeCarleman_lower hF hw hu huc (D := D)
  have hFinal := hI.trans hcomm
  have hz_eq : z =ᶠ[ae volume] (fun x => (flatMassWeight B sigma R ‖x‖*Real.exp (flatExponent D B sigma R η x)) • v x) := by
    filter_upwards [] with x
    by_cases hx : x ∈ s
    · simp [z,m,u,a,hF_eq x hx,smul_smul]
    · simp [z,u,h0v x hx]
  have hf_eq : f =ᶠ[ae volume] (fun x => Real.exp (flatExponent D B sigma R η x) • ((-(1/2:ℝ)) • l x+(D^2/2) • v x)) := by
    filter_upwards [hderv] with x hdx
    rw [heqf]
    by_cases hx : x ∈ s
    · simp [a,hF_eq x hx]
    · simp [h0v x hx,(hdx hx).2]
  rw [← eLpNorm_congr_ae hz_eq,← eLpNorm_congr_ae hf_eq]
  rw [hz.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [show (2:ℝ)⁻¹=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ D^2/20)]
  exact ENNReal.ofReal_le_ofReal hFinal

end MolecularGround




