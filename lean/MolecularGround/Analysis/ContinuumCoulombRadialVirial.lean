module

public import MolecularGround.Analysis.ContinuumMolecularContour

open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- Scalar radial Coulomb virial bounds for the exact displaced center.
No asymptotic expansion of the radial derivative is needed. -/
def continuumOneCentreRadial (Z a b r : ℝ) : ℝ := -Z/(Real.sqrt (r^2-2*a*r+b))

theorem continuumOneCentreRadial_virial (Z a b A r : ℝ) (hZ : 0<Z) (hA : 0≤A)
    (ha : |a|≤A) (hb : b=A^2) (hr : 0<r) (hR : 8*A≤r) :
    let V := continuumOneCentreRadial Z a b
    (3/2)*V r+r*deriv V r≤ -Z/(32*r) ∧ V r+(r/2)*deriv V r≤ -Z/(32*r) := by
  intro V
  let D := r^2-2*a*r+b
  let d := Real.sqrt D
  have hA' : A≤r/8 := by linarith
  have hap : a≤r/8 := (le_abs_self a).trans (ha.trans hA')
  have ham : -r/8≤a := by linarith [(abs_le.mp ha).1]
  have hDp : 0<D := by
    unfold D
    rw [hb]
    nlinarith [mul_le_mul_of_nonneg_right hap hr.le,sq_nonneg A,sq_pos_of_pos hr]
  have hd : 0<d := Real.sqrt_pos.2 hDp
  have hd2 : d^2=D := Real.sq_sqrt hDp.le
  have hdB : d≤2*r := by
    apply (Real.sqrt_le_left (by positivity : 0≤2*r)).2
    unfold D
    rw [hb]
    nlinarith [mul_le_mul_of_nonneg_right ham hr.le,mul_le_mul_of_nonneg_left hA' hA,
      mul_le_mul_of_nonneg_right hA' hr.le]
  have hDeriv : deriv V r=Z*(r-a)/d^3 := by
    have hP : HasDerivAt (fun t : ℝ => t^2-2*a*t+b) (2*r-2*a) r := by
      convert (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2*a))).add_const b using 1
      · funext t
        simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
      · simp only [id_eq]
        ring
    have hs := (Real.hasDerivAt_sqrt hDp.ne').comp r hP
    have hv := (hasDerivAt_const r (-Z)).div hs hd.ne'
    change HasDerivAt V _ r at hv
    rw [hv.deriv]
    change (0*d-(-Z)*(1/(2*d)*(2*r-2*a)))/d^2=Z*(r-a)/d^3
    field_simp [hd.ne']
    ring
  have hF : (3/2)*V r+r*deriv V r=Z*(-r^2/2+2*a*r-3*b/2)/d^3 := by
    rw [hDeriv]
    change 3/2*(-Z/d)+r*(Z*(r-a)/d^3)=_
    field_simp [hd.ne']
    rw [hd2]
    unfold D
    ring
  have hG : V r+r/2*deriv V r=Z*(-r^2/2+3*a*r/2-b)/d^3 := by
    rw [hDeriv]
    change -Z/d+r/2*(Z*(r-a)/d^3)=_
    field_simp [hd.ne']
    rw [hd2]
    unfold D
    ring
  have hnF : -r^2/2+2*a*r-3*b/2≤ -r^2/4 := by
    rw [hb]
    nlinarith [mul_le_mul_of_nonneg_right hap hr.le,sq_nonneg A]
  have hnG : -r^2/2+3*a*r/2-b≤ -r^2/4 := by
    rw [hb]
    nlinarith [mul_le_mul_of_nonneg_right hap hr.le,sq_nonneg A]
  have hd3 : d^3≤(2*r)^3 := pow_le_pow_left₀ hd.le hdB 3
  have hBound : Z*(-r^2/4)/d^3≤ -Z/(32*r) := by
    apply (div_le_div_iff₀ (pow_pos hd 3) (by positivity : 0<32*r)).2
    have h := mul_le_mul_of_nonpos_left hd3 (show -Z≤0 by linarith)
    nlinarith only [h]
  rw [hF,hG]
  exact ⟨(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnF hZ.le) (pow_nonneg hd.le _)).trans hBound,
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnG hZ.le) (pow_nonneg hd.le _)).trans hBound⟩

end MolecularGround
