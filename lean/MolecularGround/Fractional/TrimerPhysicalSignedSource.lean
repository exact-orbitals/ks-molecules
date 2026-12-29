module

public import MolecularGround.Analysis.OneElectronWeightedConfig
public import MolecularGround.Fractional.TrimerCarrierLaplacian
public import MolecularGround.Fractional.TrimerPointwiseOddRatio
public import MolecularGround.Fractional.TrimerUniformIonSource

/-! The exact physical signed projected equation and its pointwise
normalized exterior source bound. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem continuousOn_laplacian {Ω : Set R3} (hΩ : IsOpen Ω)
    {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) : ContinuousOn (Δ f) Ω := by
  have h : ContinuousOn (iteratedFDeriv ℝ 2 f) Ω :=
    (hf.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hΩ.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen 2 hΩ).symm
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => R3) ℝ =>
      L ![e i, e i]) := (ContinuousMultilinearMap.apply ℝ _ _ ![e i, e i]).continuous
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  exact continuousOn_finsetSum _ fun i _ => (he i).comp_continuousOn h

private theorem projected_scalar_laplacian_ae {Ω : Set R3} (hΩ : IsOpen Ω)
    {f l : R3 → ℝ} {g : Fin 3 → R3 → ℝ} (h : HasH2Laplacian f g l)
    {b : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω) (hbe : ∀ᵐ x, x ∈ Ω → b x = f x) :
    ∀ᵐ x, x ∈ Ω → Δ b x = l x := by
  have hL := h.memLp_laplacian.locallyIntegrable one_le_two
  have hBL : LocallyIntegrableOn (Δ b) Ω volume := (continuousOn_laplacian hΩ hb).locallyIntegrableOn hΩ.measurableSet
  have he := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => Δ b x - l x) (hBL.sub (hL.locallyIntegrableOn _)) fun η hηs hηc hs => by
      have hη : IsTest η := ⟨hηs, hηc⟩
      obtain ⟨χ, hχ, hχΩ, _, V, hV, hηV, hχ1⟩ := exists_cutoff_eq_one hΩ hηc.isCompact hs
      let w := fun x => χ x * b x
      have hw : IsTest w := by
        refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hχ.compact.mul_right⟩
        by_cases hx : x ∈ Ω
        · exact hχ.smooth.contDiffAt.mul (hb.contDiffAt (hΩ.mem_nhds hx))
        · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hx (hχΩ h))] with y hy
          simp [w, image_eq_zero_of_notMem_tsupport hy]
      have h1 : (∫ x, Δ η x • w x) = ∫ x, Δ η x • f x := by
        apply integral_congr_ae
        filter_upwards [hbe] with x hx
        by_cases hxs : x ∈ tsupport η
        · change Δ η x • (χ x * b x) = Δ η x • f x
          rw [hχ1 x (hηV hxs), one_mul, hx (hs hxs)]
        · rw [laplacian_eq_zero_of_notMem_tsupport hxs, zero_smul, zero_smul]
      have h2 : (fun x => η x • (Δ b x - l x)) =
          fun x => η x • Δ w x - η x • l x := by
        funext x
        by_cases hxs : x ∈ tsupport η
        · have he : w =ᶠ[𝓝 x] b := Filter.Eventually.mono (hV.mem_nhds (hηV hxs) : V ∈ 𝓝 x)
            fun y hy => by simp [w, hχ1 y hy]
          rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds.symm, smul_sub]
        · simp [image_eq_zero_of_notMem_tsupport hxs]
      rw [h2, integral_sub (L2Limit.integrable_smul hη.memLp hw.laplacian.memLp)
        (L2Limit.integrable_smul hη.memLp h.memLp_laplacian), sub_eq_zero,
        ← hw.hasH2Laplacian_of_compact.weak η hη, h1, h.weak η hη]
  exact he.mono fun x hx hxΩ => sub_eq_zero.mp (hx hxΩ)

/-- The Laplacian of any smooth exterior representative is the real part
of the exact spin-summed projected source, for the same ion and neutral. -/
theorem physicalProjectedLaplacian_ae {mol : Molecule} (e : Division 3 1 2)
    {neutral : State mol 3} {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround)
    {Ω : Set R3} (hΩ : IsOpen Ω) {b : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hbe : ∀ᵐ x, x ∈ Ω → b x = (projectedUpGround e neutral ion (oneConfig x)).re) :
    ∀ᵐ x, x ∈ Ω → Δ b x = (projectedUpGroundSource e neutral ion (oneConfig x)).re :=
  projected_scalar_laplacian_ae hΩ ((projectedUpGround_hasH2 e hn hi).reindex_oneConfig.clm
    Complex.reCLM) hb hbe

/-- The physical normalized monopole source is the right side of the
classical signed gauge equation wherever the actual projection has a
smooth local representative. -/
theorem physicalProjected_gauge_ae {mol : Molecule} (e : Division 3 1 2)
    {neutral : State mol 3} {ion : State mol 2} (hn : neutral.IsGround) (hi : ion.IsGround)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3))
    {κ : ℝ} (hκ : 0 < κ) (hI : κ ^ 2 / 2 = ion.energy - neutral.energy)
    {b : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hbe : ∀ᵐ x, x ∈ Ω → b x = (projectedUpGround e neutral ion (oneConfig x)).re) :
    let p := κ⁻¹ - 1
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    let W := fun X : Config 1 => carrierWeight κ p ‖pos X 0‖
    let B := fun y => b y / w y
    ∀ᵐ x, x ∈ Ω → gaugeDrift w B x =
      (normalizedProjectedUpSource e neutral ion W (oneConfig x)).re -
        (p * (p + 1) / ‖x‖ ^ 2) * B x := by
  let p := κ⁻¹ - 1
  let w := fun y : R3 => carrierWeight κ p ‖y‖
  let W := fun X : Config 1 => carrierWeight κ p ‖pos X 0‖
  let B := fun y => b y / w y
  have hL := physicalProjectedLaplacian_ae e hn hi hΩ hb hbe
  filter_upwards [hbe, hL] with x hx hbL hxΩ
  have hEq := hbL hxΩ
  have hBe := hx hxΩ
  let residual := fun y : R3 => Δ b y - 2 * (ion.energy - neutral.energy - 1 / ‖y‖) * b y
  have hRaw : Δ b x = 2 * ((ion.energy - neutral.energy - 1 / ‖x‖) * b x + residual x / 2) := by
    dsimp [residual]
    ring
  have hGauge := carrierWeight_signedEquation hΩ hxΩ hΩ₀ hκ hI hb hRaw
  have hS : (normalizedProjectedUpSource e neutral ion W (oneConfig x)).re = residual x / w x := by
    unfold normalizedProjectedUpSource
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, W, pos_oneConfig]
    rw [← hEq, ← hBe]
    dsimp [w, residual]
    ring
  change gaugeDrift w B x = _
  rw [hS]
  change gaugeDrift w B x = 2 * (residual x / 2) / w x - (p * (p + 1) / ‖x‖ ^ 2) * B x at hGauge
  rw [hGauge]
  ring

private theorem realProjection_le {V U : Config 2 → ℂ}
    (hV : MemLp V 2 volume) (hU : MemLp U 2 volume) :
    ‖∫ y, (V y).re • U y‖ ≤ Real.sqrt (∫ y, ‖V y‖ ^ 2) * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
  have hR : MemLp (fun y => (V y).re) 2 volume := Complex.reCLM.comp_memLp' hV
  have hVU : Integrable fun y => ‖V y‖ * ‖U y‖ := L2Limit.integrable_smul hV.norm hU.norm
  have hRU := (L2Limit.integrable_smul hR hU).norm
  have hI := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config 2)))
    Real.HolderConjugate.two_two (f := fun y => ‖V y‖) (g := fun y => ‖U y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hV.norm) (by simpa using hU.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hI
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hRU hVU fun y => ?_).trans hI)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

/-- The signed projection's amplitude requires only the same normalized
tagged norm as its source. The exact ionic normalization bounds each
spin component's contraction. -/
theorem projectedUpGround_amplitude_le {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) {ion : State mol 2} (hi : ion.IsNormalized)
    (W : Config 1 → ℝ) :
    ∀ᵐ X : Config 1, |(projectedUpGround e neutral ion X).re / W X| ≤
      ∑ σ : Spins 2, Real.sqrt (∫ y, ‖normalizedUpGroundFiber e neutral W σ X y‖ ^ 2) := by
  classical
  have hSlice : ∀ᵐ X : Config 1, ∀ σ : Spins 2,
      MemLp (normalizedUpGroundFiber e neutral W σ X) 2 volume := by
    rw [ae_all_iff]
    intro σ
    filter_upwards [(neutral.hasH1Gradient (e.joinSpin (fun _ => 0, σ))).slice e]
      with X hX
    exact hX.memLp.const_smul (Real.sqrt 3 / W X)
  filter_upwards [hSlice] with X hX
  let A (σ : Spins 2) := ∫ y, (ion.ψ σ y).re • normalizedUpGroundFiber e neutral W σ X y
  have he : (projectedUpGround e neutral ion X).re / W X = (∑ σ, A σ).re := by
    have hA (σ : Spins 2) : A σ = (Real.sqrt 3 / W X) •
        e.realComponent (fun y => (ion.ψ σ y).re) (neutral.ψ (e.joinSpin (fun _ => 0, σ))) X := by
      unfold A Division.realComponent
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by simp only [normalizedUpGroundFiber, smul_smul, mul_comm]
    unfold projectedUpGround
    simp_rw [hA]
    rw [← Finset.smul_sum]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_))
  have hMass : (∫ y, ‖ion.ψ σ y‖ ^ 2) ≤ 1 := by
    rw [← hi]
    exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => integral_nonneg fun y => sq_nonneg ‖ion.ψ j y‖)
      (Finset.mem_univ σ)
  have hR : Real.sqrt (∫ y, ‖ion.ψ σ y‖ ^ 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hMass
  exact (realProjection_le (ion.hasH1Gradient σ).memLp (hX σ)).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) hR)

/-- A uniform normalized tagged norm bound and a bounded signed
projection yield the pointwise inverse-square source on the exterior
comparison patch. -/
theorem physicalProjected_pointwiseGauge_of_normalization {D C D₀ M : ℝ} (hD : 0 < D)
    {g : EquilateralTrimer D} (e : Division 3 1 2) {neutral : State g.molecule 3}
    {ion : State g.molecule 2} (hn : neutral.IsGround) (hi : ion.IsGround)
    (hSource : ∀ W : Config 1 → ℝ, ∀ᵐ X : Config 1, D₀ ≤ ‖pos X 0‖ →
      ‖normalizedProjectedUpSource e neutral ion W X‖ ≤
        C * D / ‖pos X 0‖ ^ 2 *
          ∑ σ : Spins 2, Real.sqrt (∫ y, ‖normalizedUpGroundFiber e neutral W σ X y‖ ^ 2))
    (hC : 0 ≤ C) (_hM : 0 ≤ M)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3))
    (hExt : ∀ x ∈ Ω, D₀ ≤ ‖x‖)
    {κ : ℝ} (hκ : 0 < κ) (hI : κ ^ 2 / 2 = ion.energy - neutral.energy)
    {b : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω)
    (hbe : ∀ᵐ x, x ∈ Ω → b x = (projectedUpGround e neutral ion (oneConfig x)).re)
    (hNorm : let W := fun X : Config 1 => carrierWeight κ (κ⁻¹ - 1) ‖pos X 0‖
      ∀ᵐ x, x ∈ Ω → (∑ σ : Spins 2, Real.sqrt
          (∫ y, ‖normalizedUpGroundFiber e neutral W σ (oneConfig x) y‖ ^ 2)) ≤ M) :
    let p := κ⁻¹ - 1
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    let B := fun y => b y / w y
    (∀ x ∈ Ω, |B x| ≤ M) ∧
      ∀ x ∈ Ω, |gaugeDrift w B x| ≤ (C * D * M + |p * (p + 1)| * M) / ‖x‖ ^ 2 := by
  let p := κ⁻¹ - 1
  let w := fun y : R3 => carrierWeight κ p ‖y‖
  let W := fun X : Config 1 => carrierWeight κ p ‖pos X 0‖
  let B := fun y => b y / w y
  let K := C * D * M + |p * (p + 1)| * M
  have hw : ContDiffOn ℝ ∞ w Ω :=
    (((contDiffOn_const.mul contDiffOn_norm).add
      (contDiffOn_const.mul contDiffOn_log_norm)).exp).mono hΩ₀
  have hw0 (x : R3) : w x ≠ 0 := (Real.exp_pos _).ne'
  have hB := hb.div hw (fun x _ => hw0 x)
  have hG := continuousOn_gaugeDrift hΩ hw hB (fun x _ => hw0 x)
  have hConst : ContinuousOn (fun x : R3 => K / ‖x‖ ^ 2) Ω :=
    continuousOn_const.div ((continuous_norm.pow 2).continuousOn)
      (fun x hx => pow_ne_zero _ (norm_ne_zero_iff.mpr (hΩ₀ hx)))
  have hS := oneConfig.measurePreserving.quasiMeasurePreserving.ae (hSource W)
  have hPhysicalAmp := oneConfig.measurePreserving.quasiMeasurePreserving.ae
    (projectedUpGround_amplitude_le e neutral hi.1 W)
  have hAmp : ∀ᵐ x, x ∈ Ω → |B x| ≤ M := by
    filter_upwards [hPhysicalAmp, hbe, hNorm] with x ha hb' hN hx
    change |b x / w x| ≤ M
    rw [hb' hx]
    have hwE : w x = W (oneConfig x) := by simp only [w, W, pos_oneConfig]
    rw [hwE]
    exact ha.trans (hN hx)
  have hEq := physicalProjected_gauge_ae e hn hi hΩ hΩ₀ hκ hI hb hbe
  have hGae : ∀ᵐ x, x ∈ Ω → |gaugeDrift w B x| ≤ K / ‖x‖ ^ 2 := by
    filter_upwards [hS, hEq, hNorm, hAmp] with x hs he hN hA' hx
    have hN' := hN hx
    have hA'' : |B x| ≤ M := hA' hx
    have hSourcex := hs (by simpa only [pos_oneConfig] using hExt x hx)
    have hS' : |(normalizedProjectedUpSource e neutral ion W (oneConfig x)).re| ≤
        (C * D / ‖x‖ ^ 2) * M := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [pos_oneConfig] at hSourcex
      exact hSourcex.trans (mul_le_mul_of_nonneg_left hN' (by positivity))
    have he' := he hx
    change gaugeDrift w B x = (normalizedProjectedUpSource e neutral ion W (oneConfig x)).re -
      (p * (p + 1) / ‖x‖ ^ 2) * B x at he'
    have hc : |(p * (p + 1) / ‖x‖ ^ 2) * B x| ≤
        (|p * (p + 1)| / ‖x‖ ^ 2) * M := by
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
      exact mul_le_mul_of_nonneg_left hA'' (by positivity)
    rw [he']
    refine (abs_sub _ _).trans ((add_le_add hS' hc).trans_eq ?_)
    dsimp [K]
    ring
  have extend {f q : R3 → ℝ} (hf : ContinuousOn f Ω) (hq : ContinuousOn q Ω)
      (hae : ∀ᵐ x, x ∈ Ω → f x ≤ q x) : ∀ x ∈ Ω, f x ≤ q x := by
    have he : EqOn (fun x => max (f x) (q x)) q Ω := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hΩ (hf.sup hq) hq
      exact (ae_restrict_iff' hΩ.measurableSet).2 (hae.mono fun x hx hxΩ => max_eq_right (hx hxΩ))
    exact fun x hx => (le_max_left _ _).trans_eq (he hx)
  exact ⟨extend hB.continuousOn.abs continuousOn_const hAmp, extend hG.abs hConst hGae⟩

end MolecularGround.Fractional.ReciprocalCrossing
