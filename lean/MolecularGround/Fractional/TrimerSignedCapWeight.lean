module

public import MolecularGround.Fractional.TrimerNearestBarrier
public import MolecularGround.Fractional.TrimerSignedLocalCaps

/-! A bounded upper cap keeps the multicenter site sum comparable to
the centered radial gauge. -/

open Set
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- On a bounded scaled chord cap about the north pole, the centered
planar site distances differ from the radius by a uniform amount. -/
theorem signedCap_siteDistance {D L : ℝ} (hD : 0 < D) (hL : 0 ≤ L)
    {x a : R3} (hr : D ^ 2 / 2 ≤ ‖x‖) (ha : a 2 = 0) (haD : ‖a‖ ≤ D)
    (hCap : D * ‖‖x‖⁻¹ • x - EuclideanSpace.single 2 1‖ ≤ L) :
    |‖x - a‖ - ‖x‖| ≤ 2 * L + 2 := by
  let r := ‖x‖
  let ω : R3 := r⁻¹ • x
  let n : R3 := EuclideanSpace.single 2 1
  have hr0 : 0 < r := (by positivity : 0 < D ^ 2 / 2).trans_le hr
  have hx : x = r • ω := by simp [ω, smul_smul, hr0.ne']
  have hNorth : ⟪n, a⟫_ℝ = 0 := by
    rw [real_inner_comm a n, show n = EuclideanSpace.single 2 1 from rfl, EuclideanSpace.inner_single_right]
    simp [ha]
  have hInner : |⟪ω, a⟫_ℝ| ≤ L := by
    have hi := abs_real_inner_le_norm (ω - n) a
    rw [inner_sub_left, hNorth, sub_zero] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left haD (norm_nonneg _)).trans (by simpa only [mul_comm] using hCap))
  have hId : (‖x - a‖ - r) * (‖x - a‖ + r) = ‖a‖ ^ 2 - 2 * r * ⟪ω, a⟫_ℝ := by
    rw [show (‖x - a‖ - r) * (‖x - a‖ + r) = ‖x - a‖ ^ 2 - r ^ 2 by ring,
      norm_sub_sq_real, show ‖x‖ = r from rfl,
      show ⟪x, a⟫_ℝ = r * ⟪ω, a⟫_ℝ by rw [hx, real_inner_smul_left]]
    ring
  have hNum : |‖a‖ ^ 2 - 2 * r * ⟪ω, a⟫_ℝ| ≤ D ^ 2 + 2 * r * L := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) haD 2
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
      exact mul_le_mul_of_nonneg_left hInner (by positivity)
  have hAbs := congrArg abs hId
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x - a‖ + r)] at hAbs
  apply (mul_le_mul_iff_left₀ (show 0 < ‖x - a‖ + r from
    add_pos_of_nonneg_of_pos (norm_nonneg _) hr0)).1
  calc
    _ = _ := hAbs
    _ ≤ D ^ 2 + 2 * r * L := hNum
    _ ≤ (2 * L + 2) * (‖x - a‖ + r) := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * L + 2 by positivity) (norm_nonneg (x - a))]

/-- On the bounded cap, compare a site weight with the centered radial
weight. The bound depends on the cap width and the carrier parameters,
independently of separation and radius. -/
theorem signedCap_siteWeight_div {D L κ p : ℝ} (hD : 0 < D) (hL : 0 ≤ L)
    {x a : R3} (hr : D ^ 2 / 2 ≤ ‖x‖) (hrL : 2 * (2 * L + 2) ≤ ‖x‖)
    (ha : a 2 = 0) (haD : ‖a‖ ≤ D)
    (hCap : D * ‖‖x‖⁻¹ • x - EuclideanSpace.single 2 1‖ ≤ L) :
    radialSiteWeight κ p ‖x - a‖ / carrierWeight κ p ‖x‖ ≤
      Real.exp (|κ| * (2 * L + 2) + |p| * Real.log 2) := by
  let r := ‖x‖
  let t := ‖x - a‖
  have hr0 : 0 < r := (by positivity : 0 < D ^ 2 / 2).trans_le hr
  have hDist : |t - r| ≤ 2 * L + 2 := signedCap_siteDistance hD hL hr ha haD hCap
  have htR : r / 2 ≤ t := by linarith only [(abs_le.mp hDist).1, hrL]
  have ht0 : 0 < t := (half_pos hr0).trans_le htR
  have htHi : t ≤ 2 * r := by linarith only [(abs_le.mp hDist).2, hrL, hr0]
  have hLow : 1 / 2 ≤ t / r := (le_div_iff₀ hr0).2 (by linarith)
  have hHigh : t / r ≤ 2 := (div_le_iff₀ hr0).2 htHi
  have hlog : |Real.log (t / r)| ≤ Real.log 2 := by
    apply abs_le.mpr
    constructor
    · have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hLow
      rwa [one_div, Real.log_inv] at h
    · exact Real.log_le_log (div_pos ht0 hr0) hHigh
  have hExpo : radialSiteWeight κ p t / carrierWeight κ p r =
      Real.exp (-κ * (t - r) + p * Real.log (t / r)) := by
    unfold radialSiteWeight carrierWeight
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.exp_sub,
      Real.log_div ht0.ne' hr0.ne']
    congr 1
    ring
  change radialSiteWeight κ p t / carrierWeight κ p r ≤ _
  rw [hExpo]
  apply Real.exp_le_exp.mpr
  have h₁ : -κ * (t - r) ≤ |κ| * (2 * L + 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hDist (abs_nonneg _)
  have h₂ : p * Real.log (t / r) ≤ |p| * Real.log 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  exact add_le_add h₁ h₂

/-- The three centered sites have a single uniform upper cap bound
in the matching radial gauge. -/
theorem signedCap_sumSiteWeight_div {D L κ p : ℝ} (hD : 0 < D) (hL : 0 ≤ L)
    {x : R3} (hr : D ^ 2 / 2 ≤ ‖x‖) (hrL : 2 * (2 * L + 2) ≤ ‖x‖)
    {sites : Fin 3 → R3} (hPlane : ∀ i, sites i 2 = 0) (hSize : ∀ i, ‖sites i‖ ≤ D)
    (hCap : D * ‖‖x‖⁻¹ • x - EuclideanSpace.single 2 1‖ ≤ L) :
    (∑ i, radialSiteWeight κ p ‖x - sites i‖) / carrierWeight κ p ‖x‖ ≤
      3 * Real.exp (|κ| * (2 * L + 2) + |p| * Real.log 2) := by
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _i : Fin 3, Real.exp (|κ| * (2 * L + 2) + |p| * Real.log 2) :=
      Finset.sum_le_sum fun i _ => signedCap_siteWeight_div hD hL hr hrL (hPlane i) (hSize i) hCap
    _ = _ := by simp [nsmul_eq_mul]

end MolecularGround.Fractional.ReciprocalCrossing
