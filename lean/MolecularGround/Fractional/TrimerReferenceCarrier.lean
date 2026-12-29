module

public import MolecularGround.Fractional.TrimerCrossingAnnuli
public import MolecularGround.Fractional.TrimerCenteredFrame
public import MolecularGround.Fractional.TrimerCarrierLaplacian
public import MolecularGround.Fractional.TrimerSignedProfile

/-! The shifted reference carrier on the actual centered trimer chart. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The fixed planar linear profile selected by the scaled polar angles. -/
def referenceProjection (D : ℝ) (site : R3) (ξ ζ : ℝ) : ℝ :=
  (site 0 * ξ + site 1 * ζ) / D

/-- The actual distance to a fixed old site, on one radial/latitude slice. -/
def referenceDistance (D r ζ : ℝ) (site : R3) (ξ : ℝ) : ℝ :=
  ‖crossingChart D (chartPoint r ξ ζ) - site‖

/-- Each of the actual three centered vertices lies in the horizontal plane
and has the common centroid distance. -/
theorem centeredVertex_geometry (D : ℝ) (i : Fin 3) :
    (EquilateralTrimer.centeredVertices D i) 2 = 0 ∧
      ‖EquilateralTrimer.centeredVertices D i‖ ^ 2 = D ^ 2 / 3 := by
  have hS : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₀ : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
  constructor
  · fin_cases i <;> rfl
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [EquilateralTrimer.centeredVertices] <;>
      field_simp [hs₀] <;> nlinarith only [hS]

/-- Exact squared distance, including the common spherical correction that
has size one when the spatial radius is of order `D²`. -/
theorem referenceDistance_sq {D r ξ ζ : ℝ} (hD : 0 < D) {site : R3}
    (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D) :
    referenceDistance D r ζ site ξ ^ 2 =
      r ^ 2 - 2 * r * referenceProjection D site ξ ζ + D ^ 2 / 3 := by
  let x := crossingChart D (chartPoint r ξ ζ)
  have hn : ‖x‖ = r := norm_crossingChart hD hChart
  have hInner : ⟪x, site⟫_ℝ = r * referenceProjection D site ξ ζ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    simp only [Fin.sum_univ_three, x, crossingChart_first, crossingChart_second,
      crossingChart_third, star_trivial, hSite, zero_mul, add_zero]
    change site 0 * (r * ξ / D) + site 1 * (r * ζ / D) = _
    unfold referenceProjection
    ring
  change ‖x - site‖ ^ 2 = _
  rw [norm_sub_sq_real, hn, hInner, hNorm]
  ring

private theorem continuous_referencePoint (r ζ : ℝ) : Continuous (fun ξ => chartPoint r ξ ζ) := by
  unfold chartPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

/-- The derivative is of the actual shifted distance in the same chart,
including the moving north coordinate. -/
theorem referenceDistance_deriv {D r ξ ζ : ℝ} (hD : 0 < D) {site : R3}
    (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (hPos : 0 < referenceDistance D r ζ site ξ) :
    HasDerivAt (referenceDistance D r ζ site)
      (-(r * (site 0 / D)) / referenceDistance D r ζ site ξ) ξ := by
  let q := fun t => r ^ 2 - 2 * r * referenceProjection D site t ζ + D ^ 2 / 3
  let ρ := referenceDistance D r ζ site
  have hQ : q ξ = ρ ξ ^ 2 := (referenceDistance_sq hD hSite hNorm hChart).symm
  have hLoc : ρ =ᶠ[𝓝 ξ] fun t => Real.sqrt (q t) := by
    have hp := ((chartSource_isOpen D).preimage (continuous_referencePoint r ζ)).mem_nhds hChart
    filter_upwards [hp] with t ht
    dsimp only [ρ, q]
    rw [← referenceDistance_sq hD hSite hNorm (show chartPoint r t ζ ∈ chartSource D from ht)]
    exact (Real.sqrt_sq (show 0 ≤ referenceDistance D r ζ site t from norm_nonneg _)).symm
  have hProj : HasDerivAt (fun t => referenceProjection D site t ζ) (site 0 / D) ξ := by
    convert (((hasDerivAt_id ξ).const_mul (site 0)).add_const (site 1 * ζ)).div_const D using 1
    · funext t
      rfl
    · simp
  have hPoly : HasDerivAt q (-(2 * r * (site 0 / D))) ξ := by
    exact ((hProj.const_mul (2 * r)).const_sub (r ^ 2)).add_const (D ^ 2 / 3)
  have h := (hPoly.sqrt (by rw [hQ]; positivity)).congr_of_eventuallyEq hLoc
  rw [hQ, Real.sqrt_sq hPos.le] at h
  convert h using 1
  ring

/-- Rationalizing the exact distance avoids an uncontrolled Taylor
remainder. The bound uses only the angular projection, radius, and the
true centroid radius of an old site. -/
theorem referenceDistance_expansion {D r ξ ζ L : ℝ} (hD : 0 < D) (hr : D ^ 2 ≤ r)
    {site : R3} (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (hL : 0 ≤ L) (hU : |referenceProjection D site ξ ζ| ≤ L) :
    let ρ := referenceDistance D r ζ site ξ
    let a := ρ - r
    let a₀ := -referenceProjection D site ξ ζ + (D ^ 2 / r) / 6
    |a| ≤ 2 * (L + 1 / 6) ∧ |a - a₀| ≤ 2 * (L + 1 / 6) ^ 2 / r := by
  intro ρ a a₀
  have hr₀ : 0 < r := (sq_pos_of_ne_zero hD.ne').trans_le hr
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hSum : 0 < ρ + r := add_pos_of_nonneg_of_pos hρ hr₀
  have hSq := referenceDistance_sq hD hSite hNorm hChart
  have hId : a * (ρ + r) = 2 * r * a₀ := by
    dsimp only [a, a₀, ρ]
    field_simp [hr₀.ne']
    nlinarith only [hSq]
  have hY : 0 ≤ D ^ 2 / r ∧ D ^ 2 / r ≤ 1 :=
    ⟨by positivity, (div_le_one hr₀).mpr hr⟩
  have ha₀ : |a₀| ≤ L + 1 / 6 := by
    dsimp only [a₀]
    have H := abs_add_le (-referenceProjection D site ξ ζ) ((D ^ 2 / r) / 6)
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (D ^ 2 / r) / 6)] at H
    exact H.trans (add_le_add hU (by linarith only [hY.2]))
  have h₁ : |a| ≤ 2 * (L + 1 / 6) := by
    have H := congrArg abs hId
    rw [abs_mul, abs_mul, abs_of_pos hSum, abs_of_pos (by positivity : 0 < 2 * r)] at H
    apply (mul_le_mul_iff_right₀ hr₀).mp
    calc
      r * |a| = |a| * r := by ring
      _ ≤ |a| * (ρ + r) := mul_le_mul_of_nonneg_left (by linarith only [hρ]) (abs_nonneg _)
      _ = (2 * r) * |a₀| := H
      _ ≤ (2 * r) * (L + 1 / 6) := mul_le_mul_of_nonneg_left ha₀ (by positivity)
      _ = _ := by ring
  refine ⟨h₁, ?_⟩
  have h₂ : (a - a₀) * (ρ + r) = -(a₀ * a) := by
    have he : ρ + r = a + 2 * r := by dsimp [a]; ring
    rw [sub_mul, hId, he]
    ring
  have H := congrArg abs h₂
  rw [abs_mul, abs_of_pos hSum, abs_neg, abs_mul] at H
  apply (le_div_iff₀ hr₀).mpr
  calc
    _ ≤ |a - a₀| * (ρ + r) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ]) (abs_nonneg _)
    _ = |a₀| * |a| := H
    _ ≤ (L + 1 / 6) * (2 * (L + 1 / 6)) := mul_le_mul ha₀ h₁ (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem log_half_bound {t : ℝ} (ht : 1 / 2 ≤ t) :
    |Real.log t| ≤ 2 * |t - 1| := by
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht
  have hUp := Real.log_le_sub_one_of_pos ht₀
  have hLo := Real.one_sub_inv_le_log_of_pos ht₀
  have hInv : t⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ ht₀).mpr (by linarith)
  apply abs_le.mpr
  constructor
  · calc
      _ ≤ (t - 1) / t := by
        rw [show (t - 1) / t = t⁻¹ * (t - 1) by ring]
        nlinarith only [mul_le_mul_of_nonneg_right hInv (abs_nonneg (t - 1)),
          mul_le_mul_of_nonneg_left (neg_abs_le (t - 1)) (inv_nonneg.mpr ht₀.le)]
      _ = 1 - t⁻¹ := by field_simp [ht₀.ne']
      _ ≤ _ := hLo
  · linarith only [hUp, le_abs_self (t - 1), abs_nonneg (t - 1)]

/-- Exponent of the shifted carrier relative to the single common gauge.
The term `−κY/6` is retained in the leading reference. -/
def referenceCarrierExponent (D κ p r ζ : ℝ) (site : R3) (ξ : ℝ) : ℝ :=
  -κ * (referenceDistance D r ζ site ξ - r) +
    p * Real.log (referenceDistance D r ζ site ξ / r)

def referenceCarrierLeadingExponent (D κ r ζ : ℝ) (site : R3) (ξ : ℝ) : ℝ :=
  κ * referenceProjection D site ξ ζ - κ * (D ^ 2 / r) / 6

theorem referenceCarrier_ratio {D κ p r ζ ξ : ℝ} {site : R3}
    (hr : 0 < r) (hρ : 0 < referenceDistance D r ζ site ξ) :
    carrierWeight κ p (referenceDistance D r ζ site ξ) / carrierWeight κ p r =
      Real.exp (referenceCarrierExponent D κ p r ζ site ξ) := by
  unfold carrierWeight referenceCarrierExponent
  rw [← Real.exp_sub, Real.log_div hρ.ne' hr.ne']
  congr 1
  ring

/-- Inverse-radius error with explicit constants, for the exact reference
carrier on the fixed angular chart. -/
theorem referenceCarrierExponent_bound {D κ p r ζ ξ L : ℝ} (hD : 0 < D) (hr : D ^ 2 ≤ r)
    {site : R3} (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (hL : 0 ≤ L) (hU : |referenceProjection D site ξ ζ| ≤ L)
    (hLarge : 4 * (L + 1 / 6) ≤ r) :
    |referenceCarrierExponent D κ p r ζ site ξ -
        referenceCarrierLeadingExponent D κ r ζ site ξ| ≤
      (2 * |κ| * (L + 1 / 6) ^ 2 + 4 * |p| * (L + 1 / 6)) / r := by
  let ρ := referenceDistance D r ζ site ξ
  let a := ρ - r
  let a₀ := -referenceProjection D site ξ ζ + (D ^ 2 / r) / 6
  have hr₀ : 0 < r := (sq_pos_of_ne_zero hD.ne').trans_le hr
  obtain ⟨ha, ha'⟩ := referenceDistance_expansion hD hr hSite hNorm hChart hL hU
  change |a| ≤ 2 * (L + 1 / 6) at ha
  change |a - a₀| ≤ 2 * (L + 1 / 6) ^ 2 / r at ha'
  have hHalf : r / 2 ≤ ρ := by linarith only [(abs_le.mp ha).1, hLarge]
  have ht : 1 / 2 ≤ ρ / r := (le_div_iff₀ hr₀).mpr (by linarith only [hHalf])
  have hLog := log_half_bound ht
  have hLog' : |Real.log (ρ / r)| ≤ 4 * (L + 1 / 6) / r := by
    calc
      _ ≤ 2 * |ρ / r - 1| := hLog
      _ = 2 * (|a| / r) := by
        rw [show ρ / r - 1 = a / r by dsimp only [a]; field_simp [hr₀.ne'],
          abs_div, abs_of_pos hr₀]
      _ ≤ 2 * ((2 * (L + 1 / 6)) / r) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hr₀.le) (by norm_num)
      _ = _ := by ring
  have he : referenceCarrierExponent D κ p r ζ site ξ -
      referenceCarrierLeadingExponent D κ r ζ site ξ =
      -κ * (a - a₀) + p * Real.log (ρ / r) := by
    simp only [referenceCarrierExponent, referenceCarrierLeadingExponent, a, a₀, ρ]
    ring
  rw [he]
  calc
    _ ≤ |-κ * (a - a₀)| + |p * Real.log (ρ / r)| := abs_add_le _ _
    _ = |κ| * |a - a₀| + |p| * |Real.log (ρ / r)| := by rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |κ| * (2 * (L + 1 / 6) ^ 2 / r) + |p| * (4 * (L + 1 / 6) / r) :=
      add_le_add (mul_le_mul_of_nonneg_left ha' (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hLog' (abs_nonneg _))
    _ = _ := by ring

/-- The transverse derivative of the same exponent error loses no
additional power of radius. -/
theorem referenceCarrierExponent_hasDerivative_bound {D κ p r ζ ξ L : ℝ}
    (hD : 0 < D) (hr : D ^ 2 ≤ r) {site : R3}
    (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (hL : 0 ≤ L) (hU : |referenceProjection D site ξ ζ| ≤ L)
    (hLarge : 4 * (L + 1 / 6) ≤ r) :
    ∃ δ, HasDerivAt
        (fun x => referenceCarrierExponent D κ p r ζ site x -
          referenceCarrierLeadingExponent D κ r ζ site x) δ ξ ∧
      |δ| ≤ 4 * |site 0 / D| * (|κ| * (L + 1 / 6) + |p|) / r := by
  let ρ := referenceDistance D r ζ site
  let c := site 0 / D
  let G := -(r * c) / ρ ξ
  have hr₀ : 0 < r := (sq_pos_of_ne_zero hD.ne').trans_le hr
  have ha := (referenceDistance_expansion hD hr hSite hNorm hChart hL hU).1
  have hHalf : r / 2 ≤ ρ ξ := by linarith only [(abs_le.mp ha).1, hLarge]
  have hρ : 0 < ρ ξ := (half_pos hr₀).trans_le hHalf
  have hdρ : HasDerivAt ρ G ξ := referenceDistance_deriv hD hSite hNorm hChart hρ
  have hProj : HasDerivAt (fun t => referenceProjection D site t ζ) c ξ := by
    convert (((hasDerivAt_id ξ).const_mul (site 0)).add_const (site 1 * ζ)).div_const D using 1
    · funext t; rfl
    · simp [c]
  have hLead : HasDerivAt (referenceCarrierLeadingExponent D κ r ζ site) (κ * c) ξ :=
    (hProj.const_mul κ).sub_const _
  have hActual : HasDerivAt (referenceCarrierExponent D κ p r ζ site)
      (-κ * G + p * (G / ρ ξ)) ξ := by
    have H := ((hdρ.sub_const r).const_mul (-κ)).add
      (((hdρ.div_const r).log (div_ne_zero hρ.ne' hr₀.ne')).const_mul p)
    convert H using 1
    · funext t; rfl
    · field_simp [hr₀.ne', hρ.ne']
  have hG₁ : |G + c| ≤ 4 * |c| * (L + 1 / 6) / r := by
    have Heq : G + c = c * (ρ ξ - r) / ρ ξ := by
      dsimp only [G]
      field_simp [hρ.ne']
      ring
    rw [Heq, abs_div, abs_of_pos hρ, abs_mul]
    calc
      _ ≤ (|c| * (2 * (L + 1 / 6))) / ρ ξ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hρ.le
      _ ≤ (|c| * (2 * (L + 1 / 6))) / (r / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hr₀) hHalf
      _ = _ := by ring
  have hG₂ : |G / ρ ξ| ≤ 4 * |c| / r := by
    change |(-(r * c) / ρ ξ) / ρ ξ| ≤ _
    rw [abs_div, abs_div, abs_neg, abs_mul, abs_of_pos hr₀, abs_of_pos hρ]
    calc
      _ ≤ (r * |c| / (r / 2)) / (r / 2) :=
        div_le_div_of_nonneg_left (by positivity) (half_pos hr₀) hHalf |>.trans
          (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (half_pos hr₀) hHalf) (by positivity))
      _ = _ := by field_simp [hr₀.ne']; ring
  refine ⟨_, hActual.sub hLead, ?_⟩
  rw [show -κ * G + p * (G / ρ ξ) - κ * c =
    -κ * (G + c) + p * (G / ρ ξ) by ring]
  change _ ≤ 4 * |c| * (|κ| * (L + 1 / 6) + |p|) / r
  calc
    _ ≤ |-κ * (G + c)| + |p * (G / ρ ξ)| := abs_add_le _ _
    _ = |κ| * |G + c| + |p| * |G / ρ ξ| := by rw [abs_mul, abs_mul, abs_neg]
    _ ≤ |κ| * (4 * |c| * (L + 1 / 6) / r) + |p| * (4 * |c| / r) :=
      add_le_add (mul_le_mul_of_nonneg_left hG₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hG₂ (abs_nonneg _))
    _ = _ := by ring

/-- Multiplicative correction to the leading carrier for one actual old site. -/
def referenceCarrierCorrection (D κ p r ζ : ℝ) (site : R3) (ξ : ℝ) : ℝ :=
  Real.exp (referenceCarrierExponent D κ p r ζ site ξ -
    referenceCarrierLeadingExponent D κ r ζ site ξ)

theorem referenceCarrier_factor {D κ p r ζ ξ : ℝ} {site : R3}
    (hr : 0 < r) (hρ : 0 < referenceDistance D r ζ site ξ) :
    carrierWeight κ p (referenceDistance D r ζ site ξ) / carrierWeight κ p r =
      Real.exp (-κ * (D ^ 2 / r) / 6) * Real.exp (κ * referenceProjection D site ξ ζ) *
        referenceCarrierCorrection D κ p r ζ site ξ := by
  rw [referenceCarrier_ratio hr hρ]
  unfold referenceCarrierCorrection referenceCarrierLeadingExponent
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem abs_exp_sub_one_le (a : ℝ) : |Real.exp a - 1| ≤ Real.exp |a| * |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha))]
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at H
    nlinarith only [H]
  · rw [abs_of_nonpos ha,
      abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ha))]
    have H := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (neg_nonneg.mpr ha))
      (neg_nonneg.mpr ha)
    linarith only [H, Real.add_one_le_exp a]

/-- Near the crossing carrier, the exact multiplicative correction differs
from one by an inverse-radius bound, including one transverse derivative. -/
theorem referenceCarrierCorrection_bounds {D κ p r ζ ξ L : ℝ}
    (hD : 0 < D) (hr : D ^ 2 ≤ r) {site : R3}
    (hSite : site 2 = 0) (hNorm : ‖site‖ ^ 2 = D ^ 2 / 3)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (hL : 0 ≤ L) (hU : |referenceProjection D site ξ ζ| ≤ L)
    (hLarge : 4 * (L + 1 / 6) ≤ r) :
    let A := (2 * |κ| * (L + 1 / 6) ^ 2 + 4 * |p| * (L + 1 / 6)) / r
    let B := 4 * |site 0 / D| * (|κ| * (L + 1 / 6) + |p|) / r
    |referenceCarrierCorrection D κ p r ζ site ξ - 1| ≤ Real.exp A * A ∧
      ∃ δ, HasDerivAt (referenceCarrierCorrection D κ p r ζ site) δ ξ ∧
        |δ| ≤ Real.exp A * B := by
  let E := fun t => referenceCarrierExponent D κ p r ζ site t -
    referenceCarrierLeadingExponent D κ r ζ site t
  have hE := referenceCarrierExponent_bound hD hr hSite hNorm hChart hL hU hLarge
    (κ := κ) (p := p)
  obtain ⟨δ, hdE, hδ⟩ :=
    referenceCarrierExponent_hasDerivative_bound hD hr hSite hNorm hChart hL hU hLarge
      (κ := κ) (p := p)
  change HasDerivAt E δ ξ at hdE
  dsimp only
  constructor
  · refine (abs_exp_sub_one_le (E ξ)).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr hE) hE (abs_nonneg _) (Real.exp_pos _).le
  · refine ⟨_, hdE.exp, ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self (E ξ)).trans hE)) hδ
      (abs_nonneg _) (Real.exp_pos _).le

/-- The exact linear exponents contributed by the actual three centered sites. -/
theorem centeredVertex_projections {D : ℝ} (hD : D ≠ 0) (ξ ζ : ℝ) :
    let R := EquilateralTrimer.centeredVertices D
    referenceProjection D (R 0) ξ ζ = ξ / Real.sqrt 3 ∧
      referenceProjection D (R 1) ξ ζ = -ξ / (2 * Real.sqrt 3) + ζ / 2 ∧
      referenceProjection D (R 2) ξ ζ = -ξ / (2 * Real.sqrt 3) - ζ / 2 := by
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num)).ne'
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [referenceProjection, EquilateralTrimer.centeredVertices] <;>
    field_simp [hD, hs]; ring

/-- The even coefficient vector of the reviewed reference gives exactly the
signed profile used by the small-error slope theorem. The common radial
factor in `referenceCarrier_factor` is independent of the site. -/
theorem centeredVertex_evenReference {D : ℝ} (hD : D ≠ 0) (κ ξ ζ : ℝ) :
    let R := EquilateralTrimer.centeredVertices D
    Real.exp (κ * referenceProjection D (R 0) ξ ζ) -
      (Real.exp (κ * referenceProjection D (R 1) ξ ζ) +
        Real.exp (κ * referenceProjection D (R 2) ξ ζ)) / 2 =
          signedEvenReference κ ζ ξ := by
  dsimp only
  obtain ⟨h₀, h₁, h₂⟩ := centeredVertex_projections hD ξ ζ
  rw [h₀, h₁, h₂]
  unfold signedEvenReference
  rw [Real.cosh_eq,
    show κ * (ξ / Real.sqrt 3) = κ * ξ / Real.sqrt 3 by ring,
    show κ * (-ξ / (2 * Real.sqrt 3) + ζ / 2) =
      -(κ * ξ) / (2 * Real.sqrt 3) + κ * ζ / 2 by ring,
    show κ * (-ξ / (2 * Real.sqrt 3) - ζ / 2) =
      -(κ * ξ) / (2 * Real.sqrt 3) + -(κ * ζ / 2) by ring,
    Real.exp_add, Real.exp_add]
  ring

end MolecularGround.Fractional.ReciprocalCrossing
