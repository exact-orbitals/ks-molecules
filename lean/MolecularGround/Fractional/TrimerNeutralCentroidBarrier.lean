module

public import MolecularGround.Fractional.TrimerCarrierLaplacian

/-! A corrected radial supersolution at the exact neutral ionization rate. -/

open Filter Set Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The correction equals the prescribed amplitude on the inner sphere. -/
def centroidBarrier (κ p A B R : ℝ) (x : R3) : ℝ :=
  carrierWeight κ p ‖x‖ * (A + B * (1 / R - 1 / ‖x‖))

private theorem carrierWeight_sub_one {κ p r : ℝ} (hr : 0 < r) :
    carrierWeight κ (p - 1) r = carrierWeight κ p r / r := by
  unfold carrierWeight
  rw [show -κ * r + (p - 1) * Real.log r = (-κ * r + p * Real.log r) - Real.log r by ring,
    Real.exp_sub, Real.exp_log hr]

theorem centroidBarrier_smooth (κ p A B R : ℝ) :
    ContDiffOn ℝ ∞ (centroidBarrier κ p A B R) ({0}ᶜ : Set R3) := by
  have hw : ContDiffOn ℝ ∞ (fun x : R3 => carrierWeight κ p ‖x‖) ({0}ᶜ : Set R3) :=
    ((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp
  apply hw.mul
  exact contDiffOn_const.add (contDiffOn_const.mul
    (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_norm fun _ hx => norm_ne_zero_iff.mpr hx)))

/-- Exact normalized Laplacian of the corrected carrier. -/
theorem centroidBarrier_laplacian {κ p I A B R : ℝ} (hκ : 0 < κ)
    (hI : κ ^ 2 / 2 = I) (hp : p = κ⁻¹ - 1) {x : R3} (hx : x ≠ 0) :
    Δ (centroidBarrier κ p A B R) x / (2 * carrierWeight κ p ‖x‖) =
      (I - 1 / ‖x‖ + p * (p + 1) / (2 * ‖x‖ ^ 2)) *
        (A + B * (1 / R - 1 / ‖x‖)) - B / ‖x‖ ^ 2 * (κ - p / ‖x‖) := by
  let w := fun p (y : R3) => carrierWeight κ p ‖y‖
  let a := A + B / R
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hN := isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set R3) from hx)
  have hEq : centroidBarrier κ p A B R =ᶠ[𝓝 x] (a • w p - B • w (p - 1)) := by
    filter_upwards [hN] with y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    change w p y * (A + B * (1 / R - 1 / ‖y‖)) = a * w p y - B * w (p - 1) y
    rw [show w (p - 1) y = w p y / ‖y‖ from carrierWeight_sub_one hy']
    dsimp only [a]
    ring
  have hs (q : ℝ) : ContDiffAt ℝ 2 (w q) x :=
    ((((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp :
      ContDiffOn ℝ ∞ (w q) ({0}ᶜ : Set R3)).contDiffAt hN).of_le (by simp)
  have ha : ContDiffAt ℝ 2 (a • w p) x := (hs p).const_smul a
  have hb : ContDiffAt ℝ 2 (B • w (p - 1)) x := (hs (p - 1)).const_smul B
  rw [(InnerProductSpace.laplacian_congr_nhds hEq).eq_of_nhds,
    ContDiffAt.laplacian_sub ha hb,
    InnerProductSpace.laplacian_smul a (hs p), InnerProductSpace.laplacian_smul B (hs (p - 1))]
  have hw₀ (q : ℝ) : 0 < w q x := Real.exp_pos _
  have hL (q : ℝ) : Δ (w q) x =
      (I - κ * (q + 1) / ‖x‖ + q * (q + 1) / (2 * ‖x‖ ^ 2)) * (2 * w q x) := by
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (hw₀ q)))).mp
    have H := carrierWeight_laplacian_half (κ := κ) (p := q) hx
    rwa [hI] at H
  have hc : κ * (p + 1) = 1 := by rw [hp, sub_add_cancel, mul_inv_cancel₀ hκ.ne']
  have hp' : κ * p = 1 - κ := by linarith only [hc]
  change (a * Δ (w p) x - B * Δ (w (p - 1)) x) / (2 * w p x) = _
  rw [hL, hL, hc, sub_add_cancel, hp',
    show w (p - 1) x = w p x / ‖x‖ from carrierWeight_sub_one hr]
  dsimp only [a]
  field_simp [hr.ne', (hw₀ p).ne']
  ring

/-- Explicit normalization bounds on the radial correction. -/
theorem centroidBarrier_factor_bounds {A B R r : ℝ} (hR : 0 < R) (hr : R ≤ r)
    (hB : 0 ≤ B) (hBR : B ≤ A * R) :
    A ≤ A + B * (1 / R - 1 / r) ∧ A + B * (1 / R - 1 / r) ≤ 2 * A := by
  have hLow : 0 ≤ 1 / R - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hR hr)
  have hp : 0 < r := hR.trans_le hr
  have hHigh : 1 / R - 1 / r ≤ 1 / R := sub_le_self _ (by positivity)
  have hi : B * (1 / R) ≤ A := by rwa [mul_one_div, div_le_iff₀ hR]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hB hLow), by
    linarith only [mul_le_mul_of_nonneg_left hHigh hB, hi]⟩

/-- The corrected carrier is a supersolution for the monopole and exact
exterior inverse-square floor, with explicit normalization conditions. -/
theorem centroidBarrier_supersolution {κ p I A B R K : ℝ}
    (hκ : 0 < κ) (hI : κ ^ 2 / 2 = I) (hp : p = κ⁻¹ - 1)
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hBR : B ≤ A * R)
    (hpR : 2 * |p| ≤ κ * R)
    (hBK : 2 * A * (K + |p * (p + 1)| / 2) ≤ B * (κ / 2))
    {x : R3} (hx : R ≤ ‖x‖) :
    Δ (centroidBarrier κ p A B R) x ≤
      2 * (I - 1 / ‖x‖ - K / ‖x‖ ^ 2) * centroidBarrier κ p A B R x := by
  let r := ‖x‖
  let g := A + B * (1 / R - 1 / r)
  let w := carrierWeight κ p r
  have hr : 0 < r := hR.trans_le hx
  have hw : 0 < w := Real.exp_pos _
  have hFactor := centroidBarrier_factor_bounds hR hx hB hBR
  have hg : 0 ≤ g := hA.trans hFactor.1
  have hgp : g ≤ 2 * A := hFactor.2
  have hSpeed : κ / 2 ≤ κ - p / r := by
    have H : 2 * p ≤ κ * r :=
      ((by linarith only [le_abs_self p] : 2 * p ≤ 2 * |p|).trans hpR).trans
        (mul_le_mul_of_nonneg_left hx hκ.le)
    have H' : p / r ≤ κ / 2 := (div_le_iff₀ hr).2 (by linarith)
    linarith only [H']
  have hErr : (K + p * (p + 1) / 2) * g ≤ B * (κ - p / r) := by
    have hSpeed' := mul_le_mul_of_nonneg_left hSpeed hB
    by_cases he : 0 ≤ K + p * (p + 1) / 2
    · calc
        _ ≤ (K + p * (p + 1) / 2) * (2 * A) := mul_le_mul_of_nonneg_left hgp he
        _ ≤ (K + |p * (p + 1)| / 2) * (2 * A) := by
          exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self (p * (p + 1))])
            (by positivity)
        _ ≤ B * (κ / 2) := by rwa [mul_comm]
        _ ≤ _ := hSpeed'
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he) hg).trans
        (mul_nonneg hB ((by positivity : 0 ≤ κ / 2).trans hSpeed))
  have hCalc := centroidBarrier_laplacian (A := A) (B := B) (R := R) hκ hI hp (norm_pos_iff.mp hr)
  change Δ (centroidBarrier κ p A B R) x / (2 * w) =
    (I - 1 / r + p * (p + 1) / (2 * r ^ 2)) * g - B / r ^ 2 * (κ - p / r) at hCalc
  have hBound : Δ (centroidBarrier κ p A B R) x / (2 * w) ≤ (I - 1 / r - K / r ^ 2) * g := by
    rw [hCalc]
    have hRewrite : (I - 1 / r + p * (p + 1) / (2 * r ^ 2)) * g -
        B / r ^ 2 * (κ - p / r) - (I - 1 / r - K / r ^ 2) * g =
        ((K + p * (p + 1) / 2) * g - B * (κ - p / r)) / r ^ 2 := by ring
    linarith only [hRewrite, show ((K + p * (p + 1) / 2) * g - B * (κ - p / r)) /
        r ^ 2 ≤ 0 from div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hErr) (sq_nonneg _)]
  have H := (div_le_iff₀ (by positivity : 0 < 2 * w)).1 hBound
  change Δ (centroidBarrier κ p A B R) x ≤ 2 * (I - 1 / r - K / r ^ 2) * (w * g)
  linarith only [H, show (I - 1 / r - K / r ^ 2) * g * (2 * w) =
    2 * (I - 1 / r - K / r ^ 2) * (w * g) by ring]

end MolecularGround.Fractional.ReciprocalCrossing
