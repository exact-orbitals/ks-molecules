module

public import MolecularGround.Analysis.FlatGradientGeometry

/-!
# The term of order zero in the estimate

The factor of `|w|²` is positive if `B` is large: the angular part of the weight changes it only at
the order `(σR)² / r³`.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A lower bound for `F''[∇F, ∇F] + (4D/5r)(|∇F|² - D²)`. The angular part of the exponent changes
it only at the order `(σR)² / r³`. -/
lemma flat_mass_geometry {D B sigma R : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hs : 0 ≤ sigma) (hs1 : sigma ≤ 1) (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : R ≤ ‖x‖)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ‖∇ η x‖ ≤ C₁/‖x‖)
    (h2 : ‖iteratedFDeriv ℝ 2 η x‖ ≤ C₂/‖x‖^2)
    (hsmall : flatB B (sigma*R) R ‖x‖/‖x‖ ≤ D/20) :
    let F := flatExponent D B sigma R η
    let r := ‖x‖
    let b := flatB B (sigma*R) R r
    (D^2/5-4*sigma*((2*D+C₂)*C₁^2))*b/r^2 ≤
      secondAlong F x (∇ F x) + 4*D/(5*r)*(‖∇ F x‖^2-D^2) := by
  dsimp only
  let N := sigma*R
  let r := ‖x‖
  let s := flatSpeed D B N R r
  let b := flatB B N R r
  let a := ∇ η x
  have hr : 0 < r := hR.trans_le hx
  have hx0 := norm_pos_iff.1 hr
  have hN : 0 ≤ N := mul_nonneg hs hR.le
  have hNr : N ≤ r := (by simpa [N] using mul_le_mul_of_nonneg_right hs1 hR.le : N ≤ R).trans hx
  have hb : 0 ≤ b := by unfold b flatB flatTau; positivity
  have hspeed : s = D+b/r := rfl
  have hs0 : 0 ≤ s := by rw [hspeed]; positivity
  have hs2 : s ≤ 2*D := by rw [hspeed]; linarith
  have ha2 : ‖a‖^2 ≤ (C₁/r)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hA : |fderiv ℝ (fderiv ℝ η) x a a| ≤ (C₂/r^2)*‖a‖^2 := by
    apply (flat_hessian_bound η x a a).trans
    have hh := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖a‖)
    linarith only [hh]
  have hrbound : (s/r)*N^2*‖a‖^2 + N^3*fderiv ℝ (fderiv ℝ η) x a a ≤
      ((2*D+C₂)*C₁^2)*(N^2/r^3) := by
    have hA' := (le_abs_self _).trans hA
    have hL := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ (2*D/r)*N^2 by positivity)
    have hS := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs2 hr.le) (show 0 ≤ N^2*‖a‖^2 by positivity)
    have hT := mul_le_mul_of_nonneg_left hA' (show 0 ≤ N^3 by positivity)
    have hU := mul_le_mul_of_nonneg_right hNr (show 0 ≤ N^2*(C₂/r^2)*‖a‖^2 by positivity)
    have hV := mul_le_mul_of_nonneg_left ha2 (show 0 ≤ r*N^2*(C₂/r^2) by positivity)
    calc _ ≤ (2*D/r)*N^2*(C₁/r)^2 + r*N^2*(C₂/r^2)*(C₁/r)^2 := by nlinarith
      _ = _ := by field_simp
  have hN2 := flatN_sq_div_le hB hs hR hx
  have hscale := mul_le_mul_of_nonneg_right hN2 (show 0 ≤ ((2*D+C₂)*C₁^2)/r^2 by positivity)
  have hLoss : ((2*D+C₂)*C₁^2)*(N^2/r^3) ≤ 4*sigma*((2*D+C₂)*C₁^2)*b/r^2 := by
    convert hscale using 1 <;> simp only [N,b,r] <;> ring
  have hmar := flat_scalar_margin hD hb hr hspeed hsmall (flatAccel_lower hB hN hR hr) (rfl : 4*D/(5*r)=4*D/(5*r))
  rw [flat_selfHessian_eq hR hη hx0,flat_gradient_norm_sq hR hη hx0]
  change (D^2/5-4*sigma*((2*D+C₂)*C₁^2))*b/r^2 ≤ _ 
  have hpos : 0 ≤ (4*D/(5*r))*N^2*‖a‖^2 := by positivity
  change _ ≤ flatAccel B N R r*s^2+s/r*N^2*‖a‖^2-2*(s/r)*N^2*‖a‖^2-N^3*fderiv ℝ (fderiv ℝ η) x a a +
    4*D/(5*r)*(s^2+N^2*‖a‖^2-D^2)
  calc _ = D^2/5*(b/r^2) - 4*sigma*((2*D+C₂)*C₁^2)*b/r^2 := by ring
    _ ≤ (flatAccel B N R r*s^2 + 4*D/(5*r)*(s^2-D^2)) - (s/r*N^2*‖a‖^2+N^3*fderiv ℝ (fderiv ℝ η) x a a) := sub_le_sub hmar (hrbound.trans hLoss)
    _ ≤ _ := by
      have he : flatAccel B N R r*s^2+s/r*N^2*‖a‖^2-2*(s/r)*N^2*‖a‖^2-N^3*fderiv ℝ (fderiv ℝ η) x a a + 4*D/(5*r)*(s^2+N^2*‖a‖^2-D^2) =
          (flatAccel B N R r*s^2 + 4*D/(5*r)*(s^2-D^2)) - (s/r*N^2*‖a‖^2+N^3*fderiv ℝ (fderiv ℝ η) x a a) + (4*D/(5*r))*N^2*‖a‖^2 := by ring
      rw [he]
      exact le_add_of_nonneg_right hpos

end MolecularGround

