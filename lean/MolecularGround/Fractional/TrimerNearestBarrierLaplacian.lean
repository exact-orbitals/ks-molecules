module

public import MolecularGround.Fractional.TrimerNearestBarrierScale
public import MolecularGround.Fractional.TrimerCarrierLaplacian
public import MolecularGround.Recenter

/-! Exact radial operators on corrected weights at the old sites. -/

open Filter Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def correctedSite (κ p a b : ℝ) (c x : R3) : ℝ :=
  radialSiteWeight κ p ‖x-c‖ * nearestCorrection a b ‖x-c‖

theorem radialSiteWeight_eq_carrier {κ p r : ℝ} (hr : 0 < r) :
    radialSiteWeight κ p r = carrierWeight κ p r := by
  rw [radialSiteWeight, carrierWeight, Real.exp_add, Real.rpow_def_of_pos hr, mul_comm p]

private theorem carrierWeight_sub_one {κ p r : ℝ} (hr : 0 < r) :
    carrierWeight κ (p - 1) r = carrierWeight κ p r / r := by
  unfold carrierWeight
  rw [show -κ * r + (p - 1) * Real.log r = (-κ * r + p * Real.log r) - Real.log r by ring,
    Real.exp_sub, Real.exp_log hr]

private theorem carrier_shift_up {κ p r : ℝ} (hr : 0 < r) :
    carrierWeight κ (p+1) r = carrierWeight κ p r * r := by
  unfold carrierWeight
  rw [show -κ*r+(p+1)*Real.log r = (-κ*r+p*Real.log r)+Real.log r by ring,
    Real.exp_add, Real.exp_log hr]

set_option maxHeartbeats 600000 in
theorem correctedSite_operator_at_origin {κ p a b C d : ℝ} (hκ : 0 < κ)
    (hp : p = κ⁻¹-1) (hd : 0 < d) {x : R3} (hx : x ≠ 0) :
    -(1/2:ℝ) * Δ (correctedSite κ p a b 0) x +
        (κ^2/2 - 1/d - C/d^2) * correctedSite κ p a b 0 x =
      nearestResidual κ p C d a b ‖x‖ * radialSiteWeight κ p ‖x‖ := by
  let w := fun q (y : R3) => carrierWeight κ q ‖y‖
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hn := isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set R3) from hx)
  have hEq : correctedSite κ p a b 0 =ᶠ[𝓝 x] (a • w p - w (p-1) + b • w (p+1)) := by
    filter_upwards [hn] with y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [correctedSite, sub_zero, radialSiteWeight_eq_carrier hy', nearestCorrection,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w,
      carrierWeight_sub_one hy', carrier_shift_up hy', one_div]
    ring
  have hs (q : ℝ) : ContDiffAt ℝ 2 (w q) x :=
    ((((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp :
      ContDiffOn ℝ ∞ (w q) ({0}ᶜ : Set R3)).contDiffAt hn).of_le (by simp)
  have ha : ContDiffAt ℝ 2 (a • w p) x := (hs p).const_smul a
  have hb : ContDiffAt ℝ 2 (b • w (p+1)) x := (hs (p+1)).const_smul b
  have hAdd : Δ (a • w p - w (p-1) + b • w (p+1)) x =
      Δ (a • w p - w (p-1)) x + Δ (b • w (p+1)) x :=
    ContDiffAt.laplacian_add (ha.sub (hs (p-1))) hb
  have hSub : Δ (a • w p - w (p-1)) x = Δ (a • w p) x - Δ (w (p-1)) x :=
    ContDiffAt.laplacian_sub ha (hs (p-1))
  rw [(InnerProductSpace.laplacian_congr_nhds hEq).eq_of_nhds, hAdd,hSub,
    InnerProductSpace.laplacian_smul a (hs p), InnerProductSpace.laplacian_smul b (hs (p+1)),
    hEq.eq_of_nhds, radialSiteWeight_eq_carrier hr]
  have hw₀ (q : ℝ) : 0 < w q x := Real.exp_pos _
  have hL (q : ℝ) : Δ (w q) x =
      (κ^2/2 - κ*(q+1)/‖x‖ + q*(q+1)/(2*‖x‖^2))*(2*w q x) := by
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0:ℝ)<2) (hw₀ q)))).mp
    exact carrierWeight_laplacian_half hx
  have hc : κ*(p+1) = 1 := by rw [hp, sub_add_cancel, mul_inv_cancel₀ hκ.ne']
  have hm : κ*p = 1-κ := by linarith only [hc]
  have hh : κ*(p+1+1) = 1+κ := by linarith only [hc]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hL,hL,hL,hc,sub_add_cancel,hm,hh,
    show w (p-1) x = w p x/‖x‖ from carrierWeight_sub_one hr,
    show w (p+1) x = w p x*‖x‖ from carrier_shift_up hr]
  change _ = nearestResidual κ p C d a b ‖x‖ * w p x
  unfold nearestResidual nearestCorrection
  field_simp [hr.ne',hd.ne']
  ring

theorem correctedSite_operator {κ p a b C d : ℝ} (hκ : 0 < κ)
    (hp : p = κ⁻¹-1) (hd : 0 < d) {x c : R3} (hx : x ≠ c) :
    -(1/2:ℝ) * Δ (correctedSite κ p a b c) x +
        (κ^2/2 - 1/d - C/d^2) * correctedSite κ p a b c x =
      nearestResidual κ p C d a b ‖x-c‖ * radialSiteWeight κ p ‖x-c‖ := by
  have hEq : correctedSite κ p a b c =
      fun y => correctedSite κ p a b 0 (y + -c) := by
    funext y
    simp [correctedSite, sub_eq_add_neg]
  rw [hEq, laplacian_translate, ← sub_eq_add_neg]
  exact correctedSite_operator_at_origin hκ hp hd (sub_ne_zero.mpr hx)

theorem correctedSite_contDiffAt {κ p a b : ℝ} {c x : R3} (hx : x ≠ c) :
    ContDiffAt ℝ 2 (correctedSite κ p a b c) x := by
  let r : R3 → ℝ := fun y => ‖y-c‖
  have hr₀ : 0 < r x := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hr : ContDiffAt ℝ 2 r x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  have hn : ∀ᶠ y in 𝓝 x, 0 < r y :=
    continuousAt_const.eventually_lt hr.continuousAt hr₀
  have heq : (fun y => carrierWeight κ p (r y) * nearestCorrection a b (r y)) =ᶠ[𝓝 x]
      correctedSite κ p a b c := by
    filter_upwards [hn] with y hy
    simp only [correctedSite, ← radialSiteWeight_eq_carrier hy, r]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
  have hw : ContDiffAt ℝ 2 (fun s => carrierWeight κ p (r s)) x :=
    ((contDiffAt_const.mul hr).add (contDiffAt_const.mul (hr.log hr₀.ne'))).exp
  exact hw.mul ((contDiffAt_const.sub
    (contDiffAt_const.div hr hr₀.ne')).add (contDiffAt_const.mul hr))

private theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) {u : ι → R3 → ℝ}
    {x : R3} (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) x) :
    Δ (∑ i ∈ s, u i) x = ∑ i ∈ s, Δ (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Δ (fun _ : R3 => (0:ℝ)) x = 0
    rw [InnerProductSpace.laplacian_const]
    rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hrest (j : ι) (hj : j ∈ s) := hu j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ 2 (∑ j ∈ s, u j) x := by
      rw [show (∑ j ∈ s, u j) = (fun y => ∑ j ∈ s, u j y) by ext y; simp only [Finset.sum_apply]]
      exact ContDiffAt.sum hrest
    exact ((hu i (Finset.mem_insert_self i s)).laplacian_add hsum).trans
      (congrArg (fun v => Δ (u i) x + v) (ih hrest))

/-- The summed site barrier pays a positive residual throughout the
logarithmic nearest-site exterior. -/
theorem eventually_correctedSite_operator_sum {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ D : ℝ in atTop, ∀ (center : ι → R3) (k : ι) {x : R3} {κ : ℝ}
      (_hκ : 1/2 ≤ κ), let d := ‖x-center k‖
      let p := κ⁻¹-1
      let B : R3 → ℝ := ∑ i, correctedSite κ p (2/Real.log D) (1/D^2) (center i)
      Real.log D ≤ d → (∀ i, d ≤ ‖x-center i‖) →
      ((1/8)*(1/d^2+1/D^2))*radialSiteWeight κ p d ≤
        -(1/2:ℝ)*Δ B x+(κ^2/2-1/d-C/d^2)*B x := by
  filter_upwards [eventually_logNearestResidual (ι := ι) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with D hD hLog center k x κ hκ d p B hd hnear
  have hd₀ : 0 < d := by linarith
  have hk₀ : 0 < κ := by linarith
  have hp₀ : -1 ≤ p := by dsimp [p]; linarith [inv_nonneg.mpr hk₀.le]
  have hp : p ≤ 1 := by
    have h : κ⁻¹ ≤ (2:ℝ) := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) hκ
    dsimp [p]
    linarith
  have hx (i : ι) : x ≠ center i := sub_ne_zero.mp
    (norm_pos_iff.mp (hd₀.trans_le (hnear i)))
  have hTerm (i : ι) := correctedSite_operator (a := 2/Real.log D) (b := 1/D^2)
    (C := C) hk₀ (p := p) rfl hd₀ (hx i)
  have hΔ : Δ B x = ∑ i, Δ (correctedSite κ p (2/Real.log D) (1/D^2) (center i)) x :=
    laplacian_finset_sum _ (fun i _ => correctedSite_contDiffAt (hx i))
  have hBx : B x = ∑ i, correctedSite κ p (2/Real.log D) (1/D^2) (center i) x :=
    Finset.sum_apply _ _ _
  rw [hΔ, hBx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simpa only [hTerm] using hD (r := fun i => ‖x-center i‖) k rfl hd hnear hκ hp₀ hp

end MolecularGround.Fractional.ReciprocalCrossing
