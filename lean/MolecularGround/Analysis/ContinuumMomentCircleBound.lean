module
public import MolecularGround.Analysis.ContinuumMomentCircleResidue
open Complex Metric MeasureTheory Set
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentCircle_radial_gap (r s a t : ℝ) (hr : 0≤r) (hs : 0 ≤ s) :
    |r-s|≤‖(r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖ := by
  have h := abs_norm_sub_norm_le ((r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)) ((s:ℂ)*Complex.exp ((t:ℂ)*Complex.I))
  simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs] using h

theorem continuumMomentCircle_angle_gap (r s t : ℝ) (hr : 0≤r) (hs : 0<s) (ht : |t|≤Real.pi) :
    s*|t|/Real.pi≤‖(r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖ := by
  let N := ‖(r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖
  have hRad : |r-s|≤N := by
    simpa [N] using continuumMomentCircle_radial_gap r s 0 t hr hs.le
  have hTri := norm_add_le ((s:ℂ)-(r:ℂ)) ((r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I))
  have hEq : (s:ℂ)-(r:ℂ)+((r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I))=(s:ℂ)*(1-Complex.exp ((t:ℂ)*Complex.I)) := by ring
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm s r] at hTri
  have hTri' : s*‖1-Complex.exp ((t:ℂ)*Complex.I)‖≤2*N := by unfold N at hRad ⊢;linarith [hTri,hRad]
  have hChord : ‖1-Complex.exp ((t:ℂ)*Complex.I)‖=2*Real.sin (|t|/2) := by
    rw [norm_sub_rev,mul_comm (t:ℂ),Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul]
    norm_num only [abs_of_pos (show (0:ℝ)<2 by norm_num)]
    by_cases ht0 : 0≤t
    · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
          have h : t≤Real.pi := by simpa [abs_of_nonneg ht0] using ht
          linarith [Real.pi_pos])),abs_of_nonneg ht0]
    · have htn : t≤0 := le_of_not_ge ht0
      rw [abs_of_nonpos htn,show -t/2= -(t/2) by ring,Real.sin_neg]
      have hsin : 0≤Real.sin (-t/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by
          have h : -t≤Real.pi := by simpa [abs_of_nonpos htn] using ht
          linarith [Real.pi_pos])
      have hsin' : Real.sin (t/2)≤0 := by rw [show t/2= -(-t/2) by ring,Real.sin_neg];linarith
      rw [abs_of_nonpos hsin']
  have hSin := Real.mul_le_sin (show 0≤|t|/2 by positivity) (show |t|/2≤Real.pi/2 by linarith)
  have hSin' := mul_le_mul_of_nonneg_left hSin hs.le
  rw [hChord] at hTri'
  have he : s*(2/Real.pi*(|t|/2))=s*|t|/Real.pi := by ring
  rw [he] at hSin'
  change s*|t|/Real.pi≤N
  linarith only [hSin',hTri']

/-- A fractional-power majorant avoids a separate logarithmic antiderivative.
The radial singularity has exponent 1/4, square-integrable, while the
angular singularity exponent 3/4 is integrable. -/
theorem continuumMomentCircle_inverse_bound (r s t : ℝ) (hr : 0≤r) (hs : 0<s)
    (hrt : r≠s) (ht : |t|≤Real.pi) (ht0 : t≠0) :
    ‖(r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖⁻¹ ≤
      |r-s|^(-1/4:ℝ)*(s*|t|/Real.pi)^(-3/4:ℝ) := by
  let N := ‖(r:ℂ)-(s:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖
  have hd : 0 < |r-s| := abs_pos.mpr (sub_ne_zero.2 hrt)
  have ht' : 0<s*|t|/Real.pi := div_pos (mul_pos hs (abs_pos.mpr ht0)) Real.pi_pos
  have hRad : |r-s|≤N := by simpa [N] using continuumMomentCircle_radial_gap r s 0 t hr hs.le
  have hAng : s*|t|/Real.pi≤N := continuumMomentCircle_angle_gap r s t hr hs ht
  have hN : 0<N := hd.trans_le hRad
  have h1 := Real.rpow_le_rpow hd.le hRad (by norm_num : 0≤(1/4:ℝ))
  have h2 := Real.rpow_le_rpow ht'.le hAng (by norm_num : 0≤(3/4:ℝ))
  have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg ht'.le _) (Real.rpow_nonneg hN.le _)
  rw [←Real.rpow_add hN,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at h3
  change N⁻¹≤_
  rw [show (-1/4:ℝ)= -(1/4) by norm_num,show (-3/4:ℝ)= -(3/4) by norm_num,
    Real.rpow_neg hd.le,Real.rpow_neg ht'.le,←mul_inv]
  exact (inv_le_inv₀ hN (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos ht' _))).2 h3

end MolecularGround
