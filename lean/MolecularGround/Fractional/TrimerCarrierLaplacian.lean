module

public import MolecularGround.Fractional.TrimerAngularRescale

/-! The Coulomb radial weight used in the projected marked-state equation. -/

open Filter Set Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem carrierWeight_deriv₂ {κ p r : ℝ} (hr : 0 < r) :
    deriv (deriv (carrierWeight κ p)) r =
      ((-κ + p / r) ^ 2 - p / r ^ 2) * carrierWeight κ p r := by
  have hEq : deriv (carrierWeight κ p) =ᶠ[𝓝 r]
      (fun s => (-κ + p / s) * carrierWeight κ p s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (carrierWeight_deriv hs).deriv
  have hB : HasDerivAt (fun s : ℝ => -κ + p / s) (-(p / r ^ 2)) r := by
    convert (((hasDerivAt_inv hr.ne').const_mul p).const_add (-κ)) using 1
    · funext s
      ring
    · ring
  have hC : HasDerivAt (fun s => (-κ + p / s) * carrierWeight κ p s)
      (-(p / r ^ 2) * carrierWeight κ p r +
        (-κ + p / r) * ((-κ + p / r) * carrierWeight κ p r)) r :=
    hB.mul (carrierWeight_deriv hr)
  rw [hEq.deriv_eq, hC.deriv]
  ring

private theorem carrierNorm_diff {κ p : ℝ} {x : R3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : R3 => carrierWeight κ p ‖y‖)
      (((-κ + p / ‖x‖) * carrierWeight κ p ‖x‖) • fderiv ℝ norm x) x :=
  (carrierWeight_deriv (norm_pos_iff.mpr hx)).comp_hasFDerivAt x
    ((contDiffAt_norm (n := 1) ℝ hx).differentiableAt (by simp)).hasFDerivAt

private theorem carrierRotation_zero {κ p : ℝ} {x : R3} (hx : x ≠ 0)
    (i j : Fin 3) :
    angularRotation i j (fun y : R3 => carrierWeight κ p ‖y‖) x = 0 := by
  unfold angularRotation partialDeriv
  rw [(carrierNorm_diff hx).fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_norm_apply hx, fderiv_norm_apply hx, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Exact Laplacian quotient of the common radial weight away from the
centroid, in the energy convention used by the tagged state equation. -/
theorem carrierWeight_laplacian_half {κ p : ℝ} {x : R3} (hx : x ≠ 0) :
    let r := ‖x‖
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    Δ w x / (2 * w x) =
      κ ^ 2 / 2 - κ * (p + 1) / r + p * (p + 1) / (2 * r ^ 2) := by
  intro r w
  have hr : 0 < r := norm_pos_iff.mpr hx
  let dir : R3 := r⁻¹ • x
  have hdir : ‖dir‖ = 1 := by
    rw [show dir = r⁻¹ • x by rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hX : r • dir = x := by rw [show dir = r⁻¹ • x by rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hSmooth : ContDiffOn ℝ ∞ w ({0}ᶜ : Set R3) :=
    ((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp
  have hRadial : (fun t : ℝ => w (t • dir)) =ᶠ[𝓝 r] carrierWeight κ p := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht' : 0 < t := ht
    change carrierWeight κ p ‖t • dir‖ = _
    rw [norm_smul, Real.norm_of_nonneg ht'.le, hdir, mul_one]
  have hL : angularLaplacian w x = 0 := by
    unfold angularLaplacian angularRotation
    have hEq (i j : Fin 3) : angularRotation i j w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set R3) from hx)] with y hy
      exact carrierRotation_zero hy i j
    have h0 (i j k : Fin 3) : partialDeriv k (angularRotation i j w) x = 0 := by
      unfold partialDeriv
      rw [(hEq i j).fderiv_eq]
      change fderiv ℝ (Function.const R3 (0 : ℝ)) x (EuclideanSpace.single k 1) = 0
      simp
    -- Keep the inner rotation intact so that its local vanishing can be used.
    change (1 / 2 : ℝ) • ∑ i, ∑ j, angularRotation i j (angularRotation i j w) x = 0
    have hR (i j : Fin 3) : angularRotation i j (angularRotation i j w) x = 0 := by
      unfold angularRotation
      change x i * partialDeriv j (angularRotation i j w) x -
        x j * partialDeriv i (angularRotation i j w) x = 0
      simp only [h0, mul_zero, sub_zero]
    simp only [hR, Finset.sum_const_zero, smul_zero]
  have H := scalar_polar_laplacian_local (U := ({0}ᶜ : Set R3)) isOpen_compl_singleton
    hSmooth dir hdir hr (by rw [hX]; exact hx)
  rw [hX, hRadial.deriv.deriv_eq, hRadial.deriv_eq, hL, carrierWeight_deriv₂ hr,
    (carrierWeight_deriv hr).deriv] at H
  norm_num [Fintype.card_fin] at H
  rw [H]
  change _ / (2 * carrierWeight κ p r) = _
  have hw : 0 < carrierWeight κ p r := Real.exp_pos _
  field_simp [hr.ne', hw.ne']
  ring

/-- With the Coulomb exponent selected from the actual ionization energy,
the scalar gauge correction has the exact monopole and inverse-square terms. -/
theorem carrierWeight_ionization {κ I : ℝ} (hκ : 0 < κ) (hI : κ ^ 2 / 2 = I)
    {x : R3} (hx : x ≠ 0) :
    let r := ‖x‖
    let p := κ⁻¹ - 1
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    Δ w x / (2 * w x) = I - 1 / r + p * (p + 1) / (2 * r ^ 2) := by
  intro r p w
  rw [carrierWeight_laplacian_half hx, hI]
  change I - κ * ((κ⁻¹ - 1) + 1) / ‖x‖ + _ = _
  rw [sub_add_cancel, mul_inv_cancel₀ hκ.ne']

/-- Conjugate the actual monopole-separated scalar source in the common
weight. This keeps the signed channel and source in their original gauge. -/
theorem carrierWeight_signedEquation {Ω : Set R3} (hΩ : IsOpen Ω) {x : R3} (hx : x ∈ Ω)
    (hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3)) {κ I : ℝ} (hκ : 0 < κ) (hI : κ ^ 2 / 2 = I)
    {b : R3 → ℝ} (hb : ContDiffOn ℝ ∞ b Ω) {source : ℝ}
    (hSource : Δ b x = 2 * ((I - 1 / ‖x‖) * b x + source)) :
    let p := κ⁻¹ - 1
    let w := fun y : R3 => carrierWeight κ p ‖y‖
    let B := fun y => b y / w y
    gaugeDrift w B x = 2 * source / w x - (p * (p + 1) / ‖x‖ ^ 2) * B x := by
  intro p w B
  have hx₀ := hΩ₀ hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  have hw : ContDiffOn ℝ ∞ w Ω :=
    (((contDiffOn_const.mul contDiffOn_norm).add
      (contDiffOn_const.mul contDiffOn_log_norm)).exp).mono hΩ₀
  have hwPos (y : R3) : 0 < w y := Real.exp_pos _
  have hB : ContDiffOn ℝ ∞ B Ω := hb.div hw fun y _ => (hwPos y).ne'
  have hEq : (fun y => w y • B y) =ᶠ[𝓝 x] b := Eventually.of_forall fun y => by
    change w y * (b y / w y) = b y
    field_simp [(hwPos y).ne']
  have hGauge := tagged_gauge_conjugation hΩ hx hw hB (hwPos x).ne'
  rw [(InnerProductSpace.laplacian_congr_nhds hEq).eq_of_nhds, hSource,
    smul_eq_mul, smul_eq_mul] at hGauge
  have hLap := carrierWeight_ionization hκ hI hx₀
  change Δ w x / (2 * w x) =
    I - 1 / ‖x‖ + p * (p + 1) / (2 * ‖x‖ ^ 2) at hLap
  have hDiv : Δ w x / w x = 2 * (I - 1 / ‖x‖) + p * (p + 1) / ‖x‖ ^ 2 := by
    rw [show Δ w x / w x = 2 * (Δ w x / (2 * w x)) by field_simp [(hwPos x).ne'], hLap]
    ring
  rw [hDiv] at hGauge
  change (w x)⁻¹ * (2 * ((I - 1 / ‖x‖) * b x + source)) = _ +
    (2 * (I - 1 / ‖x‖) + p * (p + 1) / ‖x‖ ^ 2) * (b x / w x) at hGauge
  change _ = 2 * source / w x - (p * (p + 1) / ‖x‖ ^ 2) * (b x / w x)
  linear_combination -hGauge

end MolecularGround.Fractional.ReciprocalCrossing
