module

public import MolecularGround.Fractional.TrimerNearestBarrierLaplacian

/-! The finite site reference has the requisite signed inhomogeneous
error for the physical matching-sphere comparison. -/

open Filter Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem siteWeight_contDiffAt {κ p : ℝ} {s x : R3} (hx : x ≠ s) :
    ContDiffAt ℝ 2 (fun y : R3 => radialSiteWeight κ p ‖y - s‖) x := by
  let r := fun y : R3 => ‖y - s‖
  have hr₀ : 0 < r x := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hr : ContDiffAt ℝ 2 r x := (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  have hn : ∀ᶠ y in 𝓝 x, 0 < r y :=
    continuousAt_const.eventually_lt hr.continuousAt hr₀
  have h := ((contDiffAt_const.mul hr).add (contDiffAt_const.mul (hr.log hr₀.ne'))).exp
    (f := fun y => -κ * r y + p * Real.log (r y))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hn] with y hy
  exact radialSiteWeight_eq_carrier hy

private theorem siteWeight_lap_defect {κ p : ℝ} (hκ : 0 < κ) (hp : p = κ⁻¹ - 1)
    {s x : R3} (hx : x ≠ s) :
    let w := fun y : R3 => radialSiteWeight κ p ‖y - s‖
    let ri := ‖x - s‖
    Δ w x = 2 * (κ ^ 2 / 2 - 1 / ri + p * (p + 1) / (2 * ri ^ 2)) * w x := by
  intro w ri
  let r := fun y : R3 => ‖y - s‖
  let w₀ := fun y : R3 => carrierWeight κ p ‖y‖
  have hr₀ : 0 < ri := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hr : ContinuousAt r x := (continuousAt_id.sub continuousAt_const).norm
  have hn : ∀ᶠ y in 𝓝 x, 0 < r y :=
    continuousAt_const.eventually_lt hr hr₀
  have he : w =ᶠ[𝓝 x] fun y => w₀ (y + -s) := by
    filter_upwards [hn] with y hy
    simpa [w,w₀,r,sub_eq_add_neg] using (radialSiteWeight_eq_carrier (κ := κ) (p := p) hy)
  have hL := carrierWeight_laplacian_half (κ := κ) (p := p) (sub_ne_zero.mpr hx)
  have hc : κ * (p + 1) = 1 := by rw [hp,sub_add_cancel,mul_inv_cancel₀ hκ.ne']
  have hw0 : 0 < w₀ (x - s) := Real.exp_pos _
  have hLp := (div_eq_iff (by positivity : 2 * w₀ (x - s) ≠ 0)).1
    (show Δ w₀ (x - s) / (2 * w₀ (x - s)) =
      κ ^ 2 / 2 - κ * (p + 1) / ri + p * (p + 1) / (2 * ri ^ 2) from hL)
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,laplacian_translate,
    ← sub_eq_add_neg,hLp,hc]
  rw [show w x = w₀ (x - s) from radialSiteWeight_eq_carrier hr₀]
  ring

/-- The reference residual is controlled uniformly in the coefficient cap
and the size of the three site displacements. -/
theorem signedReference_residual {D κ p M : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ)
    (hp : p = κ⁻¹ - 1) (hM : 0 ≤ M) (s : Fin 3 → R3) (hs : ∀ i, ‖s i‖ ≤ D)
    (c : Fin 3 → ℝ) (hc : ∀ i, |c i| ≤ M) {x : R3} (hx : 2 * D ≤ ‖x‖) :
    let w := fun i (y : R3) => radialSiteWeight κ p ‖y - s i‖
    let S := fun y : R3 => ∑ i, w i y
    let b₀ := fun y : R3 => ∑ i, c i * w i y
    let V := κ ^ 2 / 2 - 1 / ‖x‖
    let A := M * (2 + 2 * |p * (p + 1)|)
    |Δ b₀ x - 2 * V * b₀ x| ≤ 2 * (A * D * S x / ‖x‖ ^ 2) := by
  intro w S b₀ V A
  let r := ‖x‖
  have hr : 0 < r := by dsimp [r]; linarith
  have hri (i : Fin 3) : r / 2 ≤ ‖x - s i‖ := by
    have h := norm_le_insert' x (s i)
    dsimp [r]
    linarith [hs i]
  have hripos (i : Fin 3) : 0 < ‖x - s i‖ := (half_pos hr).trans_le (hri i)
  have hneq (i : Fin 3) : x ≠ s i := sub_ne_zero.mp (norm_pos_iff.mp (hripos i))
  have hsmooth (i : Fin 3) : ContDiffAt ℝ 2 (fun y => c i • w i y) x :=
    (siteWeight_contDiffAt (hneq i)).const_smul _
  have hb₀ : b₀ = (fun y => c 0 • w 0 y) + (fun y => c 1 • w 1 y) + (fun y => c 2 • w 2 y) := by
    funext y
    simp [b₀,Fin.sum_univ_three]
  have hLap : Δ b₀ x = ∑ i, c i * Δ (w i) x := by
    have hAdd :
        Δ (((fun y => c 0 • w 0 y) + fun y => c 1 • w 1 y) + fun y => c 2 • w 2 y) x =
          Δ ((fun y => c 0 • w 0 y) + fun y => c 1 • w 1 y) x + Δ (fun y => c 2 • w 2 y) x :=
      ((hsmooth 0).add (hsmooth 1)).laplacian_add (hsmooth 2)
    rw [hb₀,hAdd,(hsmooth 0).laplacian_add (hsmooth 1),Fin.sum_univ_three]
    have hmul (i : Fin 3) : Δ (fun y => c i • w i y) x = c i * Δ (w i) x :=
      InnerProductSpace.laplacian_smul (c i) (siteWeight_contDiffAt (hneq i))
    rw [hmul,hmul,hmul]
  have hDef (i : Fin 3) :
      |Δ (w i) x - 2 * V * w i x| ≤
        2 * ((2 + 2 * |p * (p + 1)|) * D * w i x / r ^ 2) := by
    let ri := ‖x - s i‖
    have hri0 : 0 < ri := hripos i
    have hwi : 0 ≤ w i x := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hri0.le _)
    have hdiff : |ri - r| ≤ D := (abs_norm_sub_norm_le _ _).trans
      (by simpa [sub_sub_cancel_left,norm_neg] using hs i)
    have hRec : |1 / r - 1 / ri| ≤ 2 * D / r ^ 2 := by
      have he : 1 / r - 1 / ri = (ri - r) / (r * ri) := by
        field_simp [hr.ne',hri0.ne']
      rw [he,abs_div,abs_of_pos (mul_pos hr hri0)]
      apply (div_le_div_of_nonneg_right hdiff (mul_nonneg hr.le hri0.le)).trans
      apply (div_le_iff₀ (mul_pos hr hri0)).2
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      nlinarith only [mul_le_mul_of_nonneg_left (hri i) (by positivity : 0 ≤ D * r),hD]
    have hPow : |p * (p + 1) / (2 * ri ^ 2)| ≤ 2 * |p * (p + 1)| / r ^ 2 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2 * ri ^ 2)]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * ri ^ 2) (sq_pos_of_pos hr)).2
      have hprod := mul_nonneg (show 0 ≤ 2 * ri - r by linarith [hri i])
        (show 0 ≤ 2 * ri + r by positivity)
      have hn : r ^ 2 ≤ 4 * ri ^ 2 := by nlinarith only [hprod]
      have hMul := mul_le_mul_of_nonneg_left hn (abs_nonneg (p * (p + 1)))
      linarith only [hMul]
    have hLapDef : Δ (w i) x = 2 * (κ ^ 2 / 2 - 1 / ri + p * (p + 1) / (2 * ri ^ 2)) * w i x :=
      siteWeight_lap_defect hκ hp (hneq i)
    rw [hLapDef]
    have he : 2 * (κ ^ 2 / 2 - 1 / ri + p * (p + 1) / (2 * ri ^ 2)) * w i x -
        2 * V * w i x = (2 * w i x) * ((1 / r - 1 / ri) + p * (p + 1) / (2 * ri ^ 2)) := by
      dsimp [V,r]
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * w i x)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hRec hPow))
      (by positivity)).trans ?_
    have hpD := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ |p * (p + 1)|)
    field_simp [hr.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hpD hwi]
  rw [hLap]
  have he : (∑ i, c i * Δ (w i) x) - 2 * V * b₀ x =
      ∑ i, c i * (Δ (w i) x - 2 * V * w i x) := by
    simp only [b₀,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    ext i
    ring
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, M * (2 * ((2 + 2 * |p * (p + 1)|) * D * w i x / r ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hc i) (hDef i) (abs_nonneg _) hM
    _ = _ := by
      change _ = 2 * (A * D * S x / r ^ 2)
      simp only [S,A,Finset.mul_sum,Finset.sum_div]
      congr 1
      ext i
      ring

end MolecularGround.Fractional.ReciprocalCrossing
