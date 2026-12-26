module

public import MolecularGround.Analysis.FlatDerivativeBounds

/-!
# Two scalar inequalities

For large `B` the leading term of order zero is larger than all bounded corrections.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround

/-- The leading coefficient of `|w|²`: the term from the symmetric part is larger than the negative
second derivative along the radius. -/
lemma flat_scalar_margin {D b r s a w : ℝ}
    (hD : 0 < D) (hb : 0 ≤ b) (hr : 0 < r)
    (hs : s = D + b/r) (hbr : b/r ≤ D/20)
    (ha : -(5/4:ℝ)*b/r^2 ≤ a) (hw : w = 4*D/(5*r)) :
    (D^2/5)*(b/r^2) ≤ a*s^2 + w*(s^2-D^2) := by
  have hq : 0 ≤ b/r := div_nonneg hb hr.le
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ (21/20:ℝ)*D := by linarith
  have hs2 := pow_le_pow_left₀ hs0 hs1 2
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg s)
  have h2 := mul_le_mul_of_nonpos_left hs2 (show -(5/4:ℝ)*b/r^2 ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg r))
  have h3 : (8/5:ℝ)*D^2*(b/r^2) ≤ w*(s^2-D^2) := by
    rw [hs,hw]
    have he : 4*D/(5*r)*((D+b/r)^2-D^2) =
        (8/5:ℝ)*D^2*(b/r^2) + 4*D/(5*r)*(b/r)^2 := by field_simp; ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have he : -(5/4:ℝ)*b/r^2*((21/20:ℝ)*D)^2 =
      -(2205/1600:ℝ)*D^2*(b/r^2) := by ring
  rw [he] at h2
  nlinarith [mul_nonneg (sq_nonneg D) (div_nonneg hb (sq_nonneg r))]

/-- For large `B` the leading coefficient of `|w|²` stays above a positive multiple of itself after
the bounded terms are subtracted. -/
lemma flat_mass_absorption {D B b r C E : ℝ}
    (hD : 0 < D) (hb : B ≤ b) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hB : 20*C ≤ D^2*B)
    (hE : (D^2/10)*(b/r^2) - C/r^2 - C/r^3 ≤ E) :
    0 ≤ E := by
  have hr0 : 0 < r := by linarith
  have hb1 := mul_le_mul_of_nonneg_left hb (sq_nonneg D)
  have hc1 : C/r^3 ≤ C/r^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg hC (show 0 ≤ r^3-r^2 from by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ r-1 by linarith)])]
  have h := (div_le_div_of_nonneg_right (hB.trans hb1) (sq_nonneg r))
  have he : D^2/10*(b/r^2)= (D^2*b/r^2)/10 := by ring
  rw [he] at hE
  rw [show 20*C/r^2=20*(C/r^2) by ring] at h
  linarith

end MolecularGround

