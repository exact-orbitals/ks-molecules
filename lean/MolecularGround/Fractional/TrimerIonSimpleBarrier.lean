module

public import MolecularGround.Fractional.TrimerTwoScaleBarrier
import all MolecularGround.Fractional.TrimerNearestBarrierLaplacian

/-! Exponential barrier for the ionic bridge density. -/

open Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem ionSimpleBarrier_weighted {D I : ℝ} (hD : 128 ≤ D) (hI : 1/2 ≤ I)
    {g : EquilateralTrimer D} (x : R3) (hd : 8 ≤ siteDistance g x) :
    let s := 1 - 32/D
    let r := fun i : Fin 3 => ‖x - g.position i‖
    let V := ∑ i, 1 / r i
    0 ≤ ∑ i, (I - s^2/2 - V + s/r i) * exp (-s * r i) := by
  intro s r V
  let d := siteDistance g x
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  have hsd : 32 / D ≤ 1/4 := (div_le_iff₀ hD0).mpr (by linarith)
  have hs : 1/2 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hr (i : Fin 3) : d ≤ r i := siteDistance_le g x i
  have hr0 (i : Fin 3) : 0 < r i := hd0.trans_le (hr i)
  have hshift : 28 / D ≤ I - s^2/2 := by
    have hmul := mul_le_mul_of_nonneg_left hsd (show 0 ≤ 32 / D by positivity)
    dsimp [s]
    rw [show 28 / D = (7/8) * (32/D) by ring]
    nlinarith only [hI, hmul]
  by_cases hfar : D/4 ≤ d
  · have hV : V ≤ 12/D := by
      have hsum : V ≤ ∑ _i : Fin 3, 1 / (D/4) :=
        Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) (hfar.trans (hr i))
      simpa [show (3:ℝ) * (4 / D) = 12/D by ring] using hsum
    have hC : 0 ≤ I - s^2/2 - V := by
      have hpos : 0 ≤ 16/D := by positivity
      simp only [div_eq_mul_inv] at hpos hshift hV ⊢
      linarith only [hpos, hshift, hV]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg hC (div_nonneg hs0 (hr0 i).le)) (exp_pos _).le
  · obtain ⟨k,hk⟩ := siteDistance_eq g x
    change r k = d at hk
    have hD4 : d < D/4 := lt_of_not_ge hfar
    have haway (i : Fin 3) (hi : i ≠ k) : 3*D/4 ≤ r i := by
      have h := dist_triangle (g.position i) x (g.position k)
      rw [g.equilateral _ _ hi, dist_comm (g.position i) x, dist_eq_norm, dist_eq_norm] at h
      change D ≤ r i + r k at h
      linarith
    have hV : V ≤ 1/d + 4/D := by
      have hterm (i : Fin 3) (hi : i ∈ Finset.univ.erase k) : 1 / r i ≤ 2/D := by
        have hnear : D/2 ≤ r i := by linarith [haway i (Finset.mem_erase.mp hi).1]
        exact (one_div_le_one_div_of_le (by positivity) hnear).trans_eq (by ring)
      have hsum := Finset.sum_le_sum hterm
      have he : (Finset.univ.erase k).card = 2 := by simp
      have hsplit := Finset.sum_erase_add Finset.univ (fun i => 1/r i) (Finset.mem_univ k)
      dsimp only [V]
      rw [← hsplit, hk]
      simpa [Finset.sum_const, he, nsmul_eq_mul, add_comm, show (2:ℝ) * (2 / D) = 4/D by ring] using add_le_add_right hsum (1/d)
    have hnear : 20/D ≤ I - s^2/2 - V + s/r k := by
      have hm := mul_le_mul_of_nonneg_left (show (1:ℝ)/d ≤ 1/8 from
        one_div_le_one_div_of_le (by norm_num) hd) (show 0 ≤ 32/D by positivity)
      rw [hk]
      rw [show I - s^2/2 - V + s/d = I - s^2/2 - (V - 1/d) - (32/D)*(1/d) by
        dsimp [s]; ring]
      simp only [div_eq_mul_inv] at hshift hV hm ⊢
      norm_num at hm
      linarith only [hshift, hV, hm]
    have hneg (i : Fin 3) : -(1:ℝ) ≤ I - s^2/2 - V + s/r i := by
      have hh : 1/d ≤ 1/8 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) hd
      have hp : 0 ≤ s/r i := div_nonneg hs0 (hr0 i).le
      have hpos : 0 ≤ 24/D := by positivity
      simp only [div_eq_mul_inv] at hh hp hpos hV hshift ⊢
      norm_num at hh
      linarith only [hh, hp, hpos, hV, hshift]
    have hsmall (i : Fin 3) (hi : i ≠ k) : exp (-s*r i) ≤ (4/D) * exp (-s*r k) := by
      have hsep : D/4 ≤ s * (r i - r k) := by
        have hdist : D/2 ≤ r i - r k := by linarith [haway i hi]
        have hmul := mul_le_mul hs hdist (by positivity : 0 ≤ D/2) hs0
        nlinarith only [hmul]
      have hb : exp (-(D/4)) ≤ 4/D := by
        rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
        have h := add_one_le_exp (D/4)
        calc
          1 ≤ (4/D) * (D/4) := (by field_simp [hD0.ne'] : (1:ℝ) = (4/D) * (D/4)).le
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        _ ≤ exp (-(D/4) + -s*r k) := exp_le_exp.mpr (by linarith only [hsep])
        _ = exp (-(D/4)) * exp (-s*r k) := exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (exp_pos _).le
    let f (i : Fin 3) := (I - s^2/2 - V + s/r i) * exp (-s * r i)
    have hother (i : Fin 3) (hi : i ∈ Finset.univ.erase k) :
        -(4/D * exp (-s*r k)) ≤ f i := by
      exact (neg_le_neg (hsmall i (Finset.mem_erase.mp hi).1)).trans
        (by simpa only [neg_one_mul, f] using mul_le_mul_of_nonneg_right (hneg i) (exp_pos (-s*r i)).le)
    have hsum := Finset.sum_le_sum hother
    have he : (Finset.univ.erase k).card = 2 := by simp
    have hkterm := mul_le_mul_of_nonneg_right hnear (exp_pos (-s*r k)).le
    change 0 ≤ ∑ i, f i
    rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ k)]
    simp only [Finset.sum_const, he, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    change (20/D) * exp (-s*r k) ≤ f k at hkterm
    have hpos : 0 ≤ (12/D) * exp (-s*r k) := by positivity
    simp only [div_eq_mul_inv] at hpos hsum hkterm
    linarith only [hpos, hsum, hkterm]


def ionBridgeWeight {D : ℝ} (g : EquilateralTrimer D) (y : R3) : ℝ :=
  ∑ i, exp (-(1 - 32/D) * ‖y - g.position i‖)

theorem ionBridgeWeight_operator {D I : ℝ} (hD : 128 ≤ D) (hI : 1/2 ≤ I)
    {g : EquilateralTrimer D} (x : R3) (hd : 8 ≤ siteDistance g x) :
    -(1/2:ℝ) * Δ (ionBridgeWeight g) x +
      (I - ∑ i, 1 / ‖x - g.position i‖) * ionBridgeWeight g x ≥ 0 := by
  let s := 1 - 32/D
  let u (i : Fin 3) (y : R3) := exp (-s * ‖y - g.position i‖)
  have hx (i : Fin 3) : x - g.position i ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 8)
      (hd.trans (siteDistance_le g x i))).ne'
  have hs (i : Fin 3) : ContDiffAt ℝ 2 (u i) x :=
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ (hx i))).exp
  have hl (i : Fin 3) : Δ (u i) x =
      (s ^ 2 / 2 - s / ‖x - g.position i‖) * (2 * u i x) := by
    have h := carrierWeight_laplacian_half (κ := s) (p := 0) (hx i)
    have hw (y : R3) : carrierWeight s 0 ‖y‖ = exp (-s * ‖y‖) := by simp [carrierWeight]
    simp_rw [hw] at h
    let f := fun y : R3 => exp (-s * ‖y‖)
    rw [show u i = fun y => f (y + -g.position i) by
      funext y
      simp only [u, f, sub_eq_add_neg]]
    rw [laplacian_translate f (-g.position i) x, ← sub_eq_add_neg]
    apply (div_eq_iff (ne_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) (exp_pos _)))).mp
    simpa [u, f, sub_eq_add_neg] using h
  have hU : ionBridgeWeight g = ∑ i, u i := by ext y; simp only [ionBridgeWeight, Finset.sum_apply, u, s]
  rw [hU, laplacian_finset_sum _ (fun i _ => hs i)]
  simp only [hl, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (ionSimpleBarrier_weighted hD hI x hd).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  dsimp [s, u]
  ring

end MolecularGround.Fractional.ReciprocalCrossing
