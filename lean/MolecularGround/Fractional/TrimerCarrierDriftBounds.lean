module

public import MolecularGround.Fractional.TrimerCarrierLaplacian

/-! The radial carrier drift has bounded coefficients and inverse-radius
divergence on exterior annuli. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The coordinate coefficients of the radial gauge drift. -/
def carrierDrift (κ p : ℝ) (i : Fin 3) (x : R3) : ℝ :=
  2 * (partialDeriv i (fun y : R3 => carrierWeight κ p ‖y‖) x / carrierWeight κ p ‖x‖)

theorem carrierDrift_contDiffOn (κ p : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (carrierDrift κ p i) ({0}ᶜ : Set R3) := by
  have hw : ContDiffOn ℝ ∞ (fun y : R3 => carrierWeight κ p ‖y‖) ({0}ᶜ : Set R3) :=
    ((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp
  exact contDiffOn_const.mul ((contDiffOn_partialDeriv isOpen_compl_singleton hw i).div hw
    fun _ _ => (Real.exp_pos _).ne')

private theorem carrier_partial_div {κ p : ℝ} {x : R3} (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv i (fun y : R3 => carrierWeight κ p ‖y‖) x / carrierWeight κ p ‖x‖ =
      (-κ + p / ‖x‖) * (x i / ‖x‖) := by
  have hC := (carrierWeight_deriv (κ := κ) (p := p) (norm_pos_iff.mpr hx)).comp_hasFDerivAt x
    ((contDiffAt_norm (n := 1) ℝ hx).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fun y : R3 => carrierWeight κ p ‖y‖) _ x at hC
  unfold partialDeriv
  rw [hC.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_norm_apply hx, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial]
  have hw : carrierWeight κ p ‖x‖ ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hw, (norm_pos_iff.mpr hx).ne']

private theorem partialDeriv_ratio {w : R3 → ℝ} {x : R3} {i : Fin 3}
    (hw : DifferentiableAt ℝ w x) (hd : DifferentiableAt ℝ (partialDeriv i w) x)
    (hw0 : w x ≠ 0) :
    partialDeriv i (fun y => 2 * (partialDeriv i w y / w y)) x =
      2 * (partialDeriv i (partialDeriv i w) x / w x - (partialDeriv i w x / w x) ^ 2) := by
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hw0).comp x hw.hasFDerivAt
  have hh := ((hd.hasFDerivAt.mul hi).const_mul 2).fderiv
  change fderiv ℝ (fun y => 2 * (partialDeriv i w y * (w y)⁻¹)) x = _ at hh
  simp only [div_eq_mul_inv]
  change (fderiv ℝ (fun y => 2 * (partialDeriv i w y * (w y)⁻¹)) x)
    (EuclideanSpace.single i 1) = _
  rw [hh]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul]
  rw [show fderiv ℝ w x (EuclideanSpace.single i 1) = partialDeriv i w x from rfl,
    show fderiv ℝ (partialDeriv i w) x (EuclideanSpace.single i 1) =
      partialDeriv i (partialDeriv i w) x from rfl]
  field_simp [hw0]
  ring

/-- The exact divergence of the physical radial drift. -/
theorem carrierDrift_divergence {κ p : ℝ} {x : R3} (hx : x ≠ 0) :
    (∑ i, partialDeriv i (carrierDrift κ p i) x) =
      -4 * κ / ‖x‖ + 2 * p / ‖x‖ ^ 2 := by
  let w := fun y : R3 => carrierWeight κ p ‖y‖
  have hr := norm_pos_iff.mpr hx
  have hwS : ContDiffOn ℝ ∞ w ({0}ᶜ : Set R3) :=
    ((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp
  have hN : ({0}ᶜ : Set R3) ∈ 𝓝 x := IsOpen.mem_nhds isOpen_compl_singleton hx
  have hw := hwS.contDiffAt hN
  have hd (i : Fin 3) := ((contDiffOn_partialDeriv isOpen_compl_singleton hwS i).contDiffAt hN).differentiableAt (by simp)
  have hD := hw.differentiableAt (by simp)
  have hLap : Δ w x = ∑ i, partialDeriv i (partialDeriv i w) x := by
    have hD2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
      (hw.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold partialDeriv
    rw [fderiv_clm_apply hD2 (differentiableAt_const _), iteratedFDeriv_two_apply]
    simp
  have hw0 : w x ≠ 0 := (Real.exp_pos _).ne'
  have hQ (i : Fin 3) :
      partialDeriv i (carrierDrift κ p i) x =
        2 * (partialDeriv i (partialDeriv i w) x / w x - (partialDeriv i w x / w x) ^ 2) :=
    partialDeriv_ratio hD (hd i) hw0
  have he (i : Fin 3) : partialDeriv i w x / w x =
      (-κ + p / ‖x‖) * (x i / ‖x‖) := carrier_partial_div hx i
  have hUnit : (∑ i, (x i / ‖x‖) ^ 2) = 1 := by
    simp_rw [div_pow, ← Finset.sum_div]
    have he : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← he, div_self (pow_ne_zero _ hr.ne')]
  have hSq : (∑ i, (partialDeriv i w x / w x) ^ 2) = (-κ + p / ‖x‖) ^ 2 := by
    simp_rw [he, mul_pow, ← Finset.mul_sum, hUnit, mul_one]
  have hHalf := carrierWeight_laplacian_half (κ := κ) (p := p) hx
  change Δ w x / (2 * w x) =
    κ ^ 2 / 2 - κ * (p + 1) / ‖x‖ + p * (p + 1) / (2 * ‖x‖ ^ 2) at hHalf
  have hScaled : Δ w x / w x = 2 * (κ ^ 2 / 2 - κ * (p + 1) / ‖x‖ +
      p * (p + 1) / (2 * ‖x‖ ^ 2)) := by rw [← hHalf]; ring
  simp_rw [hQ, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← hLap, hSq, hScaled]
  field_simp [hr.ne']
  ring

/-- Fixed exterior annuli need only the radial carrier parameters to
supply bounded drift and inverse-radius divergence. -/
theorem carrierDrift_bounds {κ p R a : ℝ} {x : R3} (ha : 0 < a) (hR : 0 < R)
    (h1 : 1 ≤ ‖x‖) (hBand : a * R ≤ ‖x‖) :
    (∀ i, |carrierDrift κ p i x| ≤ 2 * (|κ| + |p|)) ∧
      |∑ i, partialDeriv i (carrierDrift κ p i) x| ≤ ((4 * |κ| + 2 * |p|) / a) / R := by
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
  have hx : x ≠ 0 := norm_pos_iff.mp hr
  have hP : |p| / ‖x‖ ≤ |p| := div_le_self (abs_nonneg _) h1
  have hAbs : |-κ + p / ‖x‖| ≤ |κ| + |p| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_of_pos hr]
    exact add_le_add (le_refl _) hP
  refine ⟨fun i => ?_, ?_⟩
  · have hxSq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    have hxAbs : |x i| ≤ ‖x‖ := by
      nlinarith [abs_nonneg (x i), sq_abs (x i)]
    have hi : |x i / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).2 hxAbs
    rw [carrierDrift, carrier_partial_div hx i, abs_mul, abs_mul]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have hInner : |-κ + p / ‖x‖| * |x i / ‖x‖| ≤ |κ| + |p| := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hi (abs_nonneg (-κ + p / ‖x‖))).trans
          (show |-κ + p / ‖x‖| * 1 ≤ |κ| + |p| by simpa only [mul_one] using hAbs)
    exact mul_le_mul_of_nonneg_left hInner (by norm_num)
  · rw [carrierDrift_divergence hx]
    refine (abs_add_le _ _).trans ?_
    have hκ : |(-4 : ℝ) * κ / ‖x‖| = (4 * |κ|) / ‖x‖ := by
      rw [abs_div, abs_mul, abs_of_pos hr]
      norm_num
    have hp : |(2 : ℝ) * p / ‖x‖ ^ 2| = (2 * |p|) / ‖x‖ ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2)]
      norm_num
    rw [hκ, hp]
    have hInv : (2 * |p|) / ‖x‖ ^ 2 ≤ (2 * |p|) / ‖x‖ :=
      div_le_div_of_nonneg_left (by positivity) hr (by nlinarith)
    refine (add_le_add (le_refl ((4 * |κ|) / ‖x‖)) hInv).trans ?_
    rw [← add_div, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hR) hBand

end MolecularGround.Fractional.ReciprocalCrossing
