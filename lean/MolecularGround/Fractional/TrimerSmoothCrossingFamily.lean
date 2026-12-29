module

public import MolecularGround.Fractional.TrimerCrossingAnnuli
public import MolecularGround.Fractional.TrimerReciprocalCutoff
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth reciprocal cutoffs from a fixed crossing chart. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The crossing chart is smooth on the positive-radius upper chart. -/
theorem chart_contDiffOn (D : ℝ) : ContDiffOn ℝ ∞ (crossingChart D) (chartSource D) := by
  have hp (i : Fin 3) : ContDiffOn ℝ ∞ (fun p : R3 => p i) (chartSource D) :=
    contDiffOn_piLp_apply 2
  have hN : ContDiffOn ℝ ∞ (north D) (chartSource D) := by
    apply ContDiffOn.sqrt
    · unfold northSquare
      exact (contDiffOn_const.sub ((hp 1).pow 2)).sub ((hp 2).pow 2)
    · exact fun p h => h.2.ne'
  apply contDiffOn_piLp' 2
  intro i
  fin_cases i
  · exact ((hp 0).mul (hp 1)).div_const D
  · exact ((hp 0).mul (hp 2)).div_const D
  · exact ((hp 0).mul hN).div_const D

private theorem profile_derivative_continuousOn {b : R3 → ℝ} {U : Set R3}
    (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U) (i : Fin 3) :
    ContinuousOn (partialDeriv i b) U :=
  (hb.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const

private theorem weighted_continuousOn {D : ℝ} (hD : 0 < D) {U : Set R3}
    (hU : U ⊆ chartSource D) :
    ContinuousOn (fun p : R3 => p 0 ^ 2 / (D * north D p)) U := by
  have hNorth : Continuous (north D) := by unfold north northSquare; fun_prop
  exact (((PiLp.continuous_apply 2 _ 0).pow 2).continuousOn).div
    (continuous_const.mul hNorth).continuousOn
    (fun p hp => mul_ne_zero hD.ne' (north_pos (hU hp)).ne')

private theorem energy_integrable {f : R3 → ℝ} (hf : IsTest f) :
    Integrable (fun x => ∑ i, partialDeriv i f x ^ 2) :=
  integrable_finsetSum _ fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_partialDeriv_sq i

private theorem latitudeMass_ae {S : ℝ → ℝ} {lo hi C r : ℝ} (hlo : lo ≤ hi) (_hr : 0 < r)
    (hI : IntervalIntegrable S volume lo hi)
    (hS : ∀ᵐ t ∂(volume.restrict (Icc lo hi)), S t ≤ C / r ^ 2) :
    (∫ t in lo..hi, S t) ≤ (hi - lo) * C / r ^ 2 := by
  calc
    _ ≤ ∫ _ : ℝ in lo..hi, C / r ^ 2 :=
      intervalIntegral.integral_mono_ae_restrict hlo hI intervalIntegrable_const hS
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A latitude interval of fixed width also preserves the transverse derivative
lower bound. The metric factor is accounted for in the annular comparison. -/
private theorem latitudeEnergy_ae {S : ℝ → ℝ} {lo hi c K r : ℝ} (hlo : lo ≤ hi)
    (hI : IntervalIntegrable S volume lo hi)
    (hS : ∀ᵐ t ∂(volume.restrict (Icc lo hi)), c ^ 2 * r ^ 2 / K ≤ S t) :
    (hi - lo) * (c ^ 2 / K) * r ^ 2 ≤ ∫ t in lo..hi, S t := by
  calc
    _ = ∫ _ : ℝ in lo..hi, c ^ 2 * r ^ 2 / K := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_ae_restrict hlo intervalIntegrable_const hI hS

/-- A chart volume bound by a constant times `r² dr dζ dξ` changes
inverse-square transverse mass into linear annular mass. -/
private theorem annularMass_ae {S : ℝ → ℝ} {R J C mass : ℝ} (hR : 0 < R) (hJ : 0 ≤ J)
    (hI : IntervalIntegrable (fun r => r ^ 2 * S r) volume (R / 2) (3 * R))
    (hS : ∀ᵐ r ∂(volume.restrict (Icc (R / 2) (3 * R))), S r ≤ C / r ^ 2)
    (hChart : mass ≤ J * ∫ r in R / 2..3 * R, r ^ 2 * S r) :
    mass ≤ (5 / 2 : ℝ) * J * C * R := by
  have hAB : R / 2 ≤ 3 * R := by linarith
  have hPoint : ∀ᵐ r ∂(volume.restrict (Icc (R / 2) (3 * R))), r ^ 2 * S r ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hS] with r hr hs
    have hr₀ : 0 < r := (half_pos hR).trans_le hr.1
    have hr₂ : 0 < r ^ 2 := by positivity
    calc
      _ ≤ r ^ 2 * (C / r ^ 2) := mul_le_mul_of_nonneg_left hs hr₂.le
      _ = C := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr₂.ne']
  calc
    _ ≤ _ := hChart
    _ ≤ J * ∫ _ : ℝ in R / 2..3 * R, C :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_ae_restrict hAB hI intervalIntegrable_const hPoint) hJ
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- After the chart metric-volume cancellation, a quadratic transverse lower
bound gives cubic annular kinetic energy. -/
private theorem annularEnergy_ae {S : ℝ → ℝ} {R J c energy : ℝ} (hR : 0 < R) (hJ : 0 ≤ J) (hc : 0 ≤ c)
    (hI : IntervalIntegrable S volume R (2 * R))
    (hS : ∀ᵐ r ∂(volume.restrict (Icc R (2 * R))), c * r ^ 2 ≤ S r)
    (hChart : J * (∫ r in R..2 * R, S r) ≤ energy) :
    J * c * R ^ 3 ≤ energy := by
  have hAB : R ≤ 2 * R := by linarith
  have hPoint : ∀ᵐ r ∂(volume.restrict (Icc R (2 * R))), c * R ^ 2 ≤ S r := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hS] with r hr hs
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr.1 2) hc).trans hs
  calc
    _ = J * ∫ _ : ℝ in R..2 * R, c * R ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ J * ∫ r in R..2 * R, S r :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_ae_restrict hAB intervalIntegrable_const hI hPoint) hJ
    _ ≤ _ := hChart

/-- The outer annulus mass estimate. The signed comparison enters only in
the inverse-square angular mass bound. -/
private theorem annularMass_onChart_ae {D s₀ R l u z₀ z₁ C : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) {f b : R3 → ℝ}
    (hBox : let U := chartBox (Icc (R / 2) (3 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     Function.support f ⊆ crossingChart D '' U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
        f (crossingChart D p) ^ 2) U ∧
     IntegrableOn (fun p => p 0 ^ 2 * b p ^ 2) U ∧
     (∀ p ∈ U, f (crossingChart D p) ^ 2 ≤ b p ^ 2)) :
    (∀ᵐ r ∂(volume.restrict (Icc (R / 2) (3 * R))),
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤ C / r ^ 2) →
    (∫ x, f x ^ 2) ≤ (5 / 2 : ℝ) * (D * s₀)⁻¹ * C * R := by
  intro hAngular
  obtain ⟨hSrc, hNorth, hSup, hIntF, hIntB, hBound⟩ := hBox
  have hr : R / 2 ≤ 3 * R := by linarith
  let S := fun r => ∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2
  have hfub (r : ℝ) :
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, (chartPoint r ξ ζ) 0 ^ 2 *
        b (chartPoint r ξ ζ) ^ 2) = r ^ 2 * S r := by
    change (∫ ζ in z₀..z₁, ∫ ξ in l..u, r ^ 2 * b (chartPoint r ξ ζ) ^ 2) = _
    simp_rw [intervalIntegral.integral_const_mul]
    rfl
  have hI := chartBox_intervalProfile_integrable hr hx hz hIntB
  simp_rw [hfub] at hI
  apply annularMass_ae hR (by positivity : 0 ≤ (D * s₀)⁻¹) hI hAngular
  have h := crossingMass_comparison hD hs₀
    (chartBox_measurable measurableSet_Icc measurableSet_Icc measurableSet_Icc)
    hSrc hNorth hSup hIntF hIntB hBound
  rw [chartBox_integral_intervals hr hx hz hIntB] at h
  simp_rw [hfub] at h
  exact h

/-- The inner annulus kinetic estimate. The signed comparison enters only
in the quadratic transverse slice energy bound averaged over latitude. -/
private theorem annularEnergy_onChart_ae {D s₀ R l u z₀ z₁ c : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hc : 0 ≤ c) {f b : R3 → ℝ}
    (hf : Differentiable ℝ f)
    (hInt : Integrable (fun x => ∑ i, partialDeriv i f x ^ 2))
    (hBox : let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     IntegrableOn (fun p => partialDeriv 1 b p ^ 2) U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
       (∑ i, partialDeriv i f (crossingChart D p) ^ 2)) U ∧
     (∀ p ∈ U, partialDeriv 1 (f ∘ crossingChart D) p = partialDeriv 1 b p)) :
    (∀ᵐ r ∂(volume.restrict (Icc R (2 * R))),
      c * r ^ 2 ≤ ∫ ζ in z₀..z₁, ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2) →
    (s₀ / D) * c * R ^ 3 ≤ ∫ x, ∑ i, partialDeriv i f x ^ 2 := by
  intro hAngular
  obtain ⟨hSrc, hNorth, hIntB, hIntF, hEq⟩ := hBox
  have hr : R ≤ 2 * R := by linarith
  apply annularEnergy_ae hR (div_nonneg hs₀.le hD.le) hc
    (chartBox_intervalProfile_integrable hr hx hz hIntB) hAngular
  have h := crossingEnergy_comparison hD
    (chartBox_measurable measurableSet_Icc measurableSet_Icc measurableSet_Icc)
    hSrc hNorth hf hInt hIntB hIntF hEq
  rwa [chartBox_integral_intervals hr hx hz hIntB] at h

/-- Explicit signed-channel hypotheses at each latitude yield the angular
mass premise of `annularMass_onChart`. Constants are fixed before radius
or latitude is varied. -/
theorem angularMass_of_ae_signedSlices {r l u z₀ z₁ k d : ℝ} (hr : 0 < r) (hz : z₀ ≤ z₁)
    (hk : 0 < k) (hd : 0 < d) {b : R3 → ℝ}
    (hI : IntervalIntegrable (fun ζ => ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁)
    (hSlice : ∀ᵐ ζ ∂(volume.restrict (Icc z₀ z₁)), ∃ (B : ℝ → ℝ) (root : ℝ),
      root ∈ Icc l u ∧ B root = 0 ∧ ContinuousOn B (Icc l u) ∧
      DifferentiableOn ℝ B (interior (Icc l u)) ∧
      (∀ ξ ∈ interior (Icc l u), d ≤ deriv B ξ) ∧
      ContinuousOn (fun ξ => b (chartPoint r ξ ζ)) (Icc l u) ∧
      (∀ ξ ∈ Icc l u, 0 ≤ b (chartPoint r ξ ζ) ∧
        b (chartPoint r ξ ζ) ≤ (1 + (k * r ^ 2) * |B ξ|)⁻¹)) :
    (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤
      ((z₁ - z₀) * (2 / (k * d))) / r ^ 2 := by
  apply latitudeMass_ae hz hr hI
  filter_upwards [hSlice] with ζ hData
  obtain ⟨B, root, hroot, hzero, hB, hdif, hSlope, hCont, hBound⟩ := hData
  have H := transverseMass (mul_pos hk (by positivity : 0 < r ^ 2)) hd
    hroot hzero hB hdif hSlope hCont hBound
  convert H using 1
  field_simp [hk.ne', hd.ne', hr.ne']

/-- The root and displaced-point orbital inequalities yield the kinetic
premise of `annularEnergy_onChart`. The small intervals can depend on the
radius and latitude, while all constants are fixed. -/
theorem angularEnergy_of_ae_displacedSlices {r l u z₀ z₁ C K : ℝ}
    (hr : 0 < r) (hz : z₀ ≤ z₁) (hC : 0 ≤ C) (hK : 0 < K) {b : R3 → ℝ}
    (hI : IntervalIntegrable
      (fun ζ => ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁)
    (hSlice : ∀ᵐ ζ ∂(volume.restrict (Icc z₀ z₁)), ∃ l' u' a h₀ h₁ : ℝ,
      l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧ 0 < a ∧ 0 ≤ h₀ ∧
      b (chartPoint r l' ζ) = a / (a + h₀) ∧
      b (chartPoint r u' ζ) = a / (a + h₁) ∧
      h₀ ≤ C * a ∧ (2 * C + 1) * a ≤ h₁ ∧ u' - l' ≤ K / r ^ 2 ∧
      (∀ ξ ∈ Icc l' u', DifferentiableAt ℝ b (chartPoint r ξ ζ)) ∧
      ContinuousOn (fun ξ => partialDeriv 1 b (chartPoint r ξ ζ)) (Icc l u)) :
    (z₁ - z₀) * ((((2 * (1 + C))⁻¹) ^ 2) / K) * r ^ 2 ≤
      ∫ ζ in z₀..z₁, ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2 := by
  apply latitudeEnergy_ae hz hI
  filter_upwards [hSlice] with ζ hData
  obtain ⟨l', u', a, h₀, h₁, hl, hlu, hu, ha, hh₀, hbl, hbu, hroot, hdis, hWidth,
    hDiff, hCont⟩ := hData
  let g := fun ξ => partialDeriv 1 b (chartPoint r ξ ζ)
  have hSub := Icc_subset_Icc hl hu
  have hDer : ∀ ξ ∈ Icc l' u', HasDerivAt (fun t => b (chartPoint r t ζ)) (g ξ) ξ :=
    fun ξ hξ => hasDerivAt_chartSlice (hDiff ξ hξ)
  have H := transverseEnergy_of_orbital_bounds hlu ha hh₀ hC hr hK hDer
    (hCont.mono hSub) hbl hbu hroot hdis hWidth
  have hFull : IntervalIntegrable (fun ξ => g ξ ^ 2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hl.trans (hlu.le.trans hu))]
    exact hCont.pow 2
  exact H.trans (intervalIntegral.integral_mono_interval hl hlu.le hu
    (ae_of_all _ fun _ => sq_nonneg _) hFull)

/-- Fixed-geometry data for the smooth cutoff. The tagged-state argument
supplies the angular mass and kinetic inequalities, through the signed-slice
lemmas. No uniformity in the fixed geometry or perturbation is required. -/
structure SmoothCrossingAnnularData (D : ℝ) (v : R3 → ℝ) where
  D_pos : 0 < D
  patch : Set R3
  patch_open : IsOpen patch
  h : R3 → ℝ
  dh : Fin 3 → R3 → ℝ
  a : R3 → ℝ
  h_sol : IsOrbitalSolution v h dh 0
  v_integrable : LocallyIntegrable v volume
  h_smooth : ContDiffOn ℝ ∞ h patch
  a_smooth : ContDiffOn ℝ ∞ a patch
  h_pos : ∀ x ∈ patch, 0 < h x
  a_pos : ∀ x ∈ patch, 0 < a x
  h_gradient : ∀ i, ∀ᵐ x, x ∈ patch → dh i x = partialDeriv i h x
  logBound : ℝ
  logBound_nonneg : 0 ≤ logBound
  logBound_applies : ∀ i x, x ∈ patch → |partialDeriv i a x / a x| ≤ logBound
  l : ℝ
  u : ℝ
  z₀ : ℝ
  z₁ : ℝ
  l_inner : ℝ
  u_inner : ℝ
  z₀_inner : ℝ
  z₁_inner : ℝ
  outer_x : l ≤ u
  outer_z : z₀ ≤ z₁
  inner_x : l_inner ≤ u_inner
  inner_z : z₀_inner ≤ z₁_inner
  inner_x_sub : Icc l_inner u_inner ⊆ Ioo l u
  inner_z_sub : Icc z₀_inner z₁_inner ⊆ Ioo z₀ z₁
  ref_in_chart : chartBox (Ioo (1 / 2) 3) (Ioo z₀ z₁) (Ioo l u) ⊆ chartSource D
  northMin : ℝ
  northMin_pos : 0 < northMin
  outer_tail : ∀ᶠ n : ℕ in atTop,
    let U := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc z₀ z₁) (Icc l u)
    U ⊆ chartSource D ∧ (∀ p ∈ U, northMin ≤ north D p) ∧
      crossingChart D '' U ⊆ patch
  massConst : ℝ
  energyConst : ℝ
  energyConst_pos : 0 < energyConst
  mass_tail : ∀ᶠ n : ℕ in atTop,
    ∀ᵐ r ∂(volume.restrict (Icc ((n : ℝ) / 2) (3 * n))),
    let b := (fun x => a x / (a x + h x)) ∘ crossingChart D
    (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤ massConst / r ^ 2
  energy_tail : ∀ᶠ n : ℕ in atTop,
    ∀ᵐ r ∂(volume.restrict (Icc (n : ℝ) (2 * n))),
    let b := (fun x => a x / (a x + h x)) ∘ crossingChart D
    energyConst * r ^ 2 ≤
      ∫ ζ in z₀_inner..z₁_inner, ∫ ξ in l_inner..u_inner,
        partialDeriv 1 b (chartPoint r ξ ζ) ^ 2

private theorem chartBox_mono {A Z X A' Z' X' : Set ℝ}
    (hA : A ⊆ A') (hZ : Z ⊆ Z') (hX : X ⊆ X') :
    chartBox A Z X ⊆ chartBox A' Z' X' :=
  Set.image_mono (Set.prod_mono hA (Set.prod_mono hZ hX))

/-- The fixed crossing data produce the exact three eventual rates consumed
by the reciprocal form-bound contradiction. -/
theorem SmoothCrossingAnnularData.cutoffFamily {D : ℝ} {v : R3 → ℝ}
    (d : SmoothCrossingAnnularData D v) : Nonempty (SmoothCutoffFamily v) := by
  classical
  obtain ⟨θ, C, _, hθ⟩ := exists_annularBumps d.D_pos d.inner_x_sub d.inner_z_sub d.ref_in_chart
  let outer (n : ℕ) :=
    chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc d.z₀ d.z₁) (Icc d.l d.u)
  let inner (n : ℕ) :=
    chartBox (Icc (n : ℝ) (2 * n)) (Icc d.z₀_inner d.z₁_inner) (Icc d.l_inner d.u_inner)
  let ok (n : ℕ) := 0 < (n : ℝ) ∧ outer n ⊆ chartSource D ∧
    (∀ p ∈ outer n, d.northMin ≤ north D p) ∧ crossingChart D '' outer n ⊆ d.patch
  have hGood : ∀ᶠ n : ℕ in atTop, ok n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), d.outer_tail] with n hn hg
    exact ⟨by exact_mod_cast hn, hg⟩
  let ψ (n : ℕ) := if ok n then θ n else fun _ => 0
  have hOpenSub (n : ℕ) : chartBox (Ioo ((n : ℝ) / 2) (3 * n))
      (Ioo d.z₀ d.z₁) (Ioo d.l d.u) ⊆ outer n :=
    chartBox_mono Ioo_subset_Icc_self Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hInnerSub (n : ℕ) (hn : 0 < (n : ℝ)) : inner n ⊆ outer n :=
    chartBox_mono (Icc_subset_Icc (by linarith) (by linarith))
      (d.inner_z_sub.trans Ioo_subset_Icc_self) (d.inner_x_sub.trans Ioo_subset_Icc_self)
  have hψ (n : ℕ) : IsTest (ψ n) ∧ tsupport (ψ n) ⊆ d.patch := by
    by_cases hn : ok n
    · simp only [ψ, ite_eq_left hn]
      exact ⟨(hθ n hn.1).1, (hθ n hn.1).2.1.trans
        ((Set.image_mono (hOpenSub n)).trans hn.2.2.2)⟩
    · simp only [ψ, ite_eq_right hn]
      exact ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩
  let F := fun x => d.a x / (d.a x + d.h x)
  let b := F ∘ crossingChart D
  let Q := chartSource D ∩ crossingChart D ⁻¹' d.patch
  have hQOpen : IsOpen Q := (chartSource_isOpen D).inter
    (d.patch_open.preimage (crossingChart_continuous D))
  have hB : ContDiffOn ℝ ∞ b Q :=
    (d.a_smooth.div (d.a_smooth.add d.h_smooth)
      (fun x hx => (add_pos (d.a_pos x hx) (d.h_pos x hx)).ne')).comp
      ((chart_contDiffOn D).mono inter_subset_left) (fun _ hp => hp.2)
  have hBd : ContinuousOn (partialDeriv 1 b) Q :=
    profile_derivative_continuousOn hQOpen hB 1
  have hχ (n : ℕ) : IsTest (fun x => ψ n x * F x) :=
    (reciprocalCutoff_test d.patch_open d.a_smooth d.h_smooth
      (fun x hx => add_pos (d.a_pos x hx) (d.h_pos x hx)) (hψ n).1 (hψ n).2).1
  have hOuterQ {n : ℕ} (hn : ok n) : outer n ⊆ Q :=
    fun p hp => ⟨hn.2.1 hp, hn.2.2.2 ⟨p, hp, rfl⟩⟩
  have hOuterCompact (n : ℕ) : IsCompact (outer n) :=
    chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc
  have hInnerCompact (n : ℕ) : IsCompact (inner n) :=
    chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc
  refine ⟨{
    patch := d.patch
    patch_open := d.patch_open
    h := d.h
    dh := d.dh
    a := d.a
    h_sol := d.h_sol
    v_integrable := d.v_integrable
    h_smooth := d.h_smooth
    a_smooth := d.a_smooth
    h_pos := d.h_pos
    a_pos := d.a_pos
    h_gradient := d.h_gradient
    logBound := d.logBound
    logBound_nonneg := d.logBound_nonneg
    logBound_applies := d.logBound_applies
    θ := ψ
    θ_test := fun n => (hψ n).1
    θ_support := fun n => (hψ n).2
    c := (d.northMin / D) * d.energyConst
    Cθ := C
    Cχ := (5 / 2 : ℝ) * (D * d.northMin)⁻¹ * d.massConst
    c_pos := mul_pos (div_pos d.northMin_pos d.D_pos) d.energyConst_pos
    θ_linear := ?_
    χ_linear := ?_
    χ_cubic := ?_ }⟩
  · filter_upwards [hGood] with n hn
    exact (show kinetic (ψ n) = C * (n : ℝ) by
      simpa only [ψ, ite_eq_left hn, kinetic, directionalEnergy] using (hθ n hn.1).2.2.2.2).le
  · filter_upwards [hGood, d.mass_tail] with n hn hMass
    let f := fun x => ψ n x * F x
    change (∫ x, f x ^ 2) ≤ _
    have hw := weighted_continuousOn d.D_pos hn.2.1
    have hIntF := (hw.mul ((((hχ n).smooth.continuous.comp
      (crossingChart_continuous D)).pow 2).continuousOn)).integrableOn_compact (μ := volume) (hOuterCompact n)
    have hIntB := ((((PiLp.continuous_apply 2 _ 0).pow 2).continuousOn).mul
      ((hB.continuousOn.mono (hOuterQ hn)).pow 2)).integrableOn_compact (μ := volume) (hOuterCompact n)
    have hSup : Function.support f ⊆ crossingChart D '' outer n :=
      ((Function.support_mul_subset_left _ _).trans (subset_closure)).trans
        ((by simpa only [ψ, ite_eq_left hn] using (hθ n hn.1).2.1 :
          tsupport (ψ n) ⊆ _) |>.trans (Set.image_mono (hOpenSub n)))
    apply annularMass_onChart_ae d.D_pos d.northMin_pos hn.1 d.outer_x d.outer_z
      ⟨hn.2.1, hn.2.2.1, hSup, hIntF, hIntB, ?_⟩ hMass
    intro p hp
    have hψB : ψ n (crossingChart D p) ∈ Icc 0 1 := by
      simpa only [ψ, ite_eq_left hn] using (hθ n hn.1).2.2.1 (crossingChart D p)
    rw [show f (crossingChart D p) = ψ n (crossingChart D p) * b p by rfl, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ hψB.1 hψB.2 2)
  · filter_upwards [hGood, d.energy_tail] with n hn hEnergy
    let f := fun x => ψ n x * F x
    change (d.northMin / D) * d.energyConst * (n : ℝ) ^ 3 ≤ ∫ x, ∑ i, partialDeriv i f x ^ 2
    have hSub := hInnerSub n hn.1
    have hS : inner n ⊆ chartSource D := hSub.trans hn.2.1
    have hIntB := (((hBd.mono (hSub.trans (hOuterQ hn))).pow 2)).integrableOn_compact (μ := volume)
      (hInnerCompact n)
    have hdf : Continuous (fun x => ∑ i, partialDeriv i f x ^ 2) :=
      continuous_finsetSum _ fun i _ => ((contDiff_partialDeriv (hχ n).smooth i).continuous.pow 2)
    have hIntF := ((weighted_continuousOn d.D_pos hS).mul
      (hdf.comp (crossingChart_continuous D)).continuousOn).integrableOn_compact (μ := volume) (hInnerCompact n)
    obtain ⟨V, hV, hKV, hOne⟩ := (hθ n hn.1).2.2.2.1
    have hEq : ∀ p ∈ inner n, partialDeriv 1 (f ∘ crossingChart D) p = partialDeriv 1 b p := by
      intro p hp
      have hψOne : ∀ x ∈ V, ψ n x = 1 := by simpa only [ψ, ite_eq_left hn] using hOne
      exact reciprocal_transverse_eq hV hψOne (hKV ⟨p, hp, rfl⟩)
    exact annularEnergy_onChart_ae d.D_pos d.northMin_pos hn.1 d.inner_x d.inner_z d.energyConst_pos.le
      ((hχ n).smooth.differentiable (by simp)) (energy_integrable (hχ n))
      ⟨hS, fun p hp => hn.2.2.1 p (hSub hp), hIntB, hIntF, hEq⟩ hEnergy

theorem SmoothCrossingAnnularData.not_inInfinitesimalClass {D : ℝ} {v : R3 → ℝ}
    (d : SmoothCrossingAnnularData D v) : ¬ InInfinitesimalClass v := by
  obtain ⟨f⟩ := d.cutoffFamily
  exact f.not_inInfinitesimalClass

end MolecularGround.Fractional.ReciprocalCrossing
