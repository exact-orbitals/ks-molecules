module

public import MolecularGround.Fractional.TrimerNearestBarrierLaplacian
import all MolecularGround.Fractional.TrimerNearestBarrierLaplacian

/-! Two bounded scalar corrections on overlapping nearest-site exteriors. -/

open Filter Set Topology Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {D κ d C M : ℝ}

def correctedSum (g : EquilateralTrimer D) (κ L a b : ℝ) : R3 → ℝ :=
  L • ∑ i, correctedSite κ (κ⁻¹-1) a b (g.position i)

def innerCorrection (g : EquilateralTrimer D) (κ M : ℝ) :=
  correctedSum g κ M (1/M) (4/(M*D^4))

def outerCorrection (g : EquilateralTrimer D) (κ M : ℝ) :=
  correctedSum g κ (M*D) (4/(M*D)) 0

def siteSum (g : EquilateralTrimer D) (κ : ℝ) (x : R3) : ℝ :=
  ∑ i, radialSiteWeight κ (κ⁻¹-1) ‖x-g.position i‖

def siteDistance (g : EquilateralTrimer D) (x : R3) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => ‖x-g.position i‖)

variable (g : EquilateralTrimer D) {x : R3}

lemma siteDistance_le (x : R3) (i : Fin 3) : siteDistance g x ≤ ‖x-g.position i‖ :=
  Finset.inf'_le _ (Finset.mem_univ _)

lemma siteDistance_eq (x : R3) : ∃ i, ‖x-g.position i‖ = siteDistance g x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => ‖x-g.position i‖)
  exact ⟨i,hi.symm⟩

lemma siteDistance_continuous : Continuous (siteDistance g) := by
  unfold siteDistance
  exact Continuous.finset_inf'_apply (f := fun i x => ‖x-g.position i‖) _ fun i _ => (continuous_id.sub continuous_const).norm

lemma siteDistance_upper (x : R3) (i : Fin 3) :
    ‖x-g.position i‖ ≤ siteDistance g x + D := by
  obtain ⟨k,hk⟩ := siteDistance_eq g x
  by_cases h : k = i
  · have hd : 0 ≤ D := (dist_nonneg (x := g.position 0) (y := g.position 1)).trans_eq
      (g.equilateral _ _ (by decide))
    rw [← h,hk]
    exact le_add_of_nonneg_right hd
  rw [← hk,← dist_eq_norm_sub,← dist_eq_norm_sub]
  exact (dist_triangle _ (g.position k) _).trans_eq (congrArg (_ + ·) (g.equilateral k i h))

lemma correctedSum_smooth {L a b : ℝ} (hx : 0 < siteDistance g x) :
    ContDiffAt ℝ 2 (correctedSum g κ L a b) x := by
  unfold correctedSum
  refine ContDiffAt.const_smul L (f := ∑ i, correctedSite κ (κ⁻¹-1) a b (g.position i)) ?_
  rw [show (∑ i, correctedSite κ (κ⁻¹-1) a b (g.position i)) =
      (fun y => ∑ i, correctedSite κ (κ⁻¹-1) a b (g.position i) y) by
    ext y; simp only [Finset.sum_apply]]
  exact ContDiffAt.sum fun i _ => correctedSite_contDiffAt
    (sub_ne_zero.mp (norm_pos_iff.mp (hx.trans_le (siteDistance_le g x i))))

private lemma correctedSum_operator {L a b : ℝ} (hL : 0 ≤ L) (hκ : 1/2 ≤ κ)
    (hd : 8 ≤ siteDistance g x) (hC : 0 ≤ C) (ha : 1/siteDistance g x ≤ a) (hb : 0 ≤ b)
    (hsmall : (3 * (48 * exp (1/2))) * ((C+1)*(a+b*(siteDistance g x+1))) ≤ 1/8) :
    Δ (correctedSum g κ L a b) x ≤
      2 * (κ^2/2-1/siteDistance g x-C/siteDistance g x^2) * correctedSum g κ L a b x := by
  let d := siteDistance g x
  let p := κ⁻¹-1
  have hd₀ : 0 < d := by dsimp [d];linarith
  have hk₀ : 0 < κ := by linarith
  have hp₀ : -1 ≤ p := by dsimp [p]; linarith [inv_nonneg.mpr hk₀.le]
  have hp : p ≤ 1 := by
    have h : κ⁻¹ ≤ (2:ℝ) := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ)<1/2) hκ
    dsimp [p]
    linarith
  obtain ⟨k,hk⟩ := siteDistance_eq g x
  have hr := summedNearestResidual_lower (r := fun i => ‖x-g.position i‖)
    k hk hκ hp₀ hp hC hd (siteDistance_le g x) ha hb (by
      rw [Fintype.card_fin,Nat.cast_ofNat]
      exact hsmall.trans (by nlinarith [mul_nonneg hb (sq_nonneg (siteDistance g x))]))
  have hx (i : Fin 3) : x ≠ g.position i :=
    sub_ne_zero.mp (norm_pos_iff.mp (hd₀.trans_le (siteDistance_le g x i)))
  let B := ∑ i, correctedSite κ p a b (g.position i)
  have hB : ContDiffAt ℝ 2 B x := by
    simpa [correctedSum,p,B] using correctedSum_smooth (κ := κ) (L := 1) (a := a) (b := b) g hd₀
  have hΔ : Δ B x = ∑ i, Δ (correctedSite κ p a b (g.position i)) x :=
    laplacian_finset_sum _ (fun i _ => correctedSite_contDiffAt (hx i))
  have hBx : B x = ∑ i, correctedSite κ p a b (g.position i) x := Finset.sum_apply _ _ _
  have hpos : 0 ≤ -(1/2:ℝ)*Δ B x+(κ^2/2-1/d-C/d^2)*B x := by
    rw [hΔ,hBx,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    simp only [fun i => correctedSite_operator (a := a) (b := b) (C := C) hk₀ (p := p)
      rfl hd₀ (hx i)]
    exact (mul_nonneg (by positivity) (radialSiteWeight_pos hd₀).le).trans hr
  change Δ (L • B) x ≤ 2 * (κ^2/2-1/d-C/d^2) * (L • B) x
  rw [InnerProductSpace.laplacian_smul L hB,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [mul_nonneg hL hpos]

def scaleCost (C : ℝ) := 100 * (3 * (48 * exp (1/2))) * (C+1) + C + 32

lemma scaleCost_ge (hC : 0 ≤ C) : C + 32 ≤ scaleCost C := by
  unfold scaleCost
  linarith [show 0 ≤ 100 * (3 * (48 * exp (1/2))) * (C+1) by positivity]

lemma innerCorrection_operator (hκ : 1/2 ≤ κ) (hC : 0 ≤ C) (hM : scaleCost C ≤ M)
    (hd : 2*M ≤ siteDistance g x) (hu : siteDistance g x ≤ D^4) :
    Δ (innerCorrection g κ M) x ≤
      2 * (κ^2/2-1/siteDistance g x-C/siteDistance g x^2) * innerCorrection g κ M x := by
  have h₀ := (scaleCost_ge hC).trans hM
  have hm : 0 < M := by linarith
  have hD : 0 < D^4 := by linarith
  refine correctedSum_operator g hm.le hκ (by linarith) hC
    (one_div_le_one_div_of_le hm (by linarith)) (by positivity) ?_
  have h1 : 4/(M*D^4)*(siteDistance g x+1) ≤ 8/M := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hm]
    nlinarith only [mul_le_mul_of_nonneg_right (show siteDistance g x+1 ≤ 2*D^4 by linarith) hm.le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right h1 (1/M)) (by positivity : 0 ≤ C+1))
    (by positivity : 0 ≤ 3*(48*exp (1/2)))).trans
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hm]
  unfold scaleCost at hM
  linarith [show 0 ≤ (3*(48*exp (1/2)))*(C+1) by positivity]

lemma outerCorrection_operator (hκ : 1/2 ≤ κ) (hC : 0 ≤ C) (hM : scaleCost C ≤ M)
    (hD : 1 ≤ D) (hd : 2*M*D ≤ siteDistance g x) :
    Δ (outerCorrection g κ M) x ≤
      2 * (κ^2/2-1/siteDistance g x-(C*D)/siteDistance g x^2) * outerCorrection g κ M x := by
  have h₀ := (scaleCost_ge hC).trans hM
  have hm : 0 < M := by linarith
  have hmD : M ≤ M*D := le_mul_of_one_le_right hm.le hD
  have hmd := hm.trans_le hmD
  refine correctedSum_operator g hmd.le hκ (by linarith) (by positivity)
    ((one_div_le_one_div_of_le hmd (by linarith)).trans
      (div_le_div_of_nonneg_right (by norm_num) hmd.le)) le_rfl ?_
  rw [zero_mul,add_zero,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hmd]
  unfold scaleCost at hM
  have h := mul_le_mul_of_nonneg_right hM (show 0 ≤ D by linarith)
  linarith only [h,mul_le_mul_of_nonneg_left hD (show 0 ≤ 3*(48*exp (1/2)) by positivity),
    show 0 ≤ (3*(48*exp (1/2)))*(C+1)*D by positivity,show 0 ≤ C*D by positivity,hD]

private lemma correctedSum_bounds {L a b lo hi : ℝ} (hd : 0 < siteDistance g x)
    (hh : ∀ r : ℝ, siteDistance g x ≤ r → r ≤ siteDistance g x + D →
      lo ≤ L * nearestCorrection a b r ∧ L * nearestCorrection a b r ≤ hi) :
    lo * siteSum g κ x ≤ correctedSum g κ L a b x ∧
      correctedSum g κ L a b x ≤ hi * siteSum g κ x := by
  simp only [siteSum,correctedSum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Finset.mul_sum,correctedSite]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm L, mul_comm lo]
    exact mul_le_mul_of_nonneg_left ((hh _ (siteDistance_le g x i)
      (siteDistance_upper g x i)).1) (radialSiteWeight_pos (hd.trans_le (siteDistance_le g x i))).le
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm L, mul_comm hi]
    exact mul_le_mul_of_nonneg_left ((hh _ (siteDistance_le g x i)
      (siteDistance_upper g x i)).2) (radialSiteWeight_pos (hd.trans_le (siteDistance_le g x i))).le

lemma innerCorrection_bounds (hm : 0 < M) (hD : 16*D ≤ D^4) (hD₀ : 0 < D)
    (hd : 2*M ≤ siteDistance g x) (_hu : siteDistance g x ≤ D^4) :
    (1/2+4*siteDistance g x/D^4)*siteSum g κ x ≤ innerCorrection g κ M x ∧
      innerCorrection g κ M x ≤ (5/4+4*siteDistance g x/D^4)*siteSum g κ x := by
  apply correctedSum_bounds g (by linarith : 0 < siteDistance g x)
  intro r hr hr'
  have h : 0 < r := by linarith
  rw [show M * nearestCorrection (1/M) (4/(M*D^4)) r = 1-M/r+4*r/D^4 by
    unfold nearestCorrection;field_simp]
  constructor
  · linarith [(div_le_iff₀ h).mpr (show M ≤ 1/2*r by linarith),
      div_le_div_of_nonneg_right (show 4*siteDistance g x ≤ 4*r by linarith) (show 0 ≤ D^4 by positivity)]
  · have : 4*r/D^4 - 4*siteDistance g x/D^4 ≤ 1/4 := by
      rw [← sub_div,div_le_iff₀ (by positivity)]
      linarith
    linarith [show 0 ≤ M/r by positivity]

lemma outerCorrection_bounds (hm : 0 < M) (hD : 0 < D) (hd : 2*M*D ≤ siteDistance g x) :
    7/2 * siteSum g κ x ≤ outerCorrection g κ M x ∧
      outerCorrection g κ M x ≤ 4 * siteSum g κ x := by
  apply correctedSum_bounds g ((by positivity : 0 < 2*M*D).trans_le hd)
  intro r hr _
  have h : 0 < r := (by positivity : 0 < 2*M*D).trans_le (hd.trans hr)
  rw [show M*D*nearestCorrection (4/(M*D)) 0 r = 4-M*D/r by
    unfold nearestCorrection;field_simp;ring]
  constructor
  · linarith [(div_le_iff₀ h).mpr (show M*D ≤ 1/2*r by linarith)]
  · linarith [show 0 ≤ M*D/r by positivity]

lemma siteSum_nonneg (hd : 0 < siteDistance g x) : 0 ≤ siteSum g κ x :=
  Finset.sum_nonneg fun i _ => (radialSiteWeight_pos (hd.trans_le (siteDistance_le g x i))).le

end MolecularGround.Fractional.ReciprocalCrossing
