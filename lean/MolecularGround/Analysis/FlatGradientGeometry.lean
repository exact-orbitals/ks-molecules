module

public import MolecularGround.Analysis.FlatGradientForm

/-!
# The Hessian of the weight on its gradient

The number `F''[∇F, ∇F]` for the exponent `F`. Because the angular part has degree zero, there is no
term that is linear in it.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_norm_gradient_le (f : E → ℝ) (x : E) : ‖∇ f x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (∇ f x)
  rw [← inner_gradient_left,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at h
  by_cases hz : ‖∇ f x‖ = 0
  · simp [hz]
  · exact (le_of_mul_le_mul_right (by nlinarith : ‖∇ f x‖*‖∇ f x‖ ≤ ‖fderiv ℝ f x‖*‖∇ f x‖) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))

lemma flat_gradient_expand {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) :
    ∇ (flatExponent D B sigma R η) x =
      (flatSpeed D B (sigma*R) R ‖x‖/‖x‖) • x - (sigma*R) • ∇ η x := by
  let f := fun y : E => flatRadial D B (sigma*R) R ‖y‖
  have hfd := ((flatRadial_smooth hR (D := D) (B := B) (N := sigma*R)).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hgd := (hη.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have he : flatExponent D B sigma R η = fun y => f y - (sigma*R)*η y := by
    funext y
    unfold flatExponent f flatRadial flatTau
    ring
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left,he,fderiv_fun_sub hfd (hgd.const_mul _),sub_apply,fderiv_const_mul hgd,smul_apply,smul_eq_mul,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left]
  rw [(flatRadialAlong hR hx z (D := D) (B := B) (N := sigma*R)).1]
  rw [show flatSpeed D B (sigma*R) R ‖x‖*(⟪x,z⟫_ℝ/‖x‖) =
      flatSpeed D B (sigma*R) R ‖x‖/‖x‖*⟪x,z⟫_ℝ by ring]

lemma flat_angular_gradient_orthogonal {η : E → ℝ} (hη : IsFlatAngularWeight η)
    {x : E} (hx : x ≠ 0) : ⟪x,∇ η x⟫_ℝ = 0 := by
  rw [real_inner_comm,inner_gradient_left,flatAngular_euler hη hx]

lemma flat_hessian_bound (f : E → ℝ) (x z w : E) :
    |fderiv ℝ (fderiv ℝ f) x z w| ≤ ‖iteratedFDeriv ℝ 2 f x‖*‖z‖*‖w‖ := by
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![z,w]
  rw [iteratedFDeriv_two_apply] at h
  simpa [Fin.prod_univ_two,mul_assoc] using h

end MolecularGround

namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_gradient_norm_sq {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) :
    ‖∇ (flatExponent D B sigma R η) x‖^2 =
      (flatSpeed D B (sigma*R) R ‖x‖)^2 + (sigma*R)^2*‖∇ η x‖^2 := by
  have hr := norm_ne_zero_iff.2 hx
  rw [flat_gradient_expand hR hη hx,norm_sub_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      real_inner_smul_left,real_inner_smul_right,flat_angular_gradient_orthogonal hη hx]
  field_simp
  ring

lemma flat_gradient_radial_component {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) :
    ⟪x,∇ (flatExponent D B sigma R η) x⟫_ℝ/‖x‖ = flatSpeed D B (sigma*R) R ‖x‖ := by
  have hr := norm_ne_zero_iff.2 hx
  rw [flat_gradient_expand hR hη hx,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,flat_angular_gradient_orthogonal hη hx]
  field_simp
  ring

/-- The Hessian of the angular part, evaluated on the gradient of the exponent. There is no term
that is linear in `N = σR`. -/
lemma flat_angular_on_gradient {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) :
    let g := ∇ (flatExponent D B sigma R η) x
    let a := ∇ η x
    let N := sigma*R
    let s := flatSpeed D B N R ‖x‖
    fderiv ℝ (fderiv ℝ η) x g g =
      2*(s/‖x‖)*N*‖a‖^2+N^2*fderiv ℝ (fderiv ℝ η) x a a := by
  dsimp only
  let A := fderiv ℝ (fderiv ℝ η) x
  let a := ∇ η x
  have hxx : A x x = 0 := by rw [flatAngular_hessian_radial hη hx,flatAngular_euler hη hx,neg_zero]
  have hxa : A x a = -‖a‖^2 := by rw [flatAngular_hessian_radial' hη hx,← inner_gradient_left,real_inner_self_eq_norm_sq]
  have hax : A a x = -‖a‖^2 := by rw [flatAngular_hessian_radial hη hx,← inner_gradient_left,real_inner_self_eq_norm_sq]
  rw [flat_gradient_expand hR hη hx]
  change A (_ • x-_ • a) (_ • x-_ • a) = _
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hxx,hxa,hax]
  ring

end MolecularGround


namespace MolecularGround
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The number `F''[∇F, ∇F]` as a radial part and an angular part, which is of second order in `N =
σR`. -/
lemma flat_selfHessian_eq {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) :
    let F := flatExponent D B sigma R η
    let a := ∇ η x
    let N := sigma*R
    let s := flatSpeed D B N R ‖x‖
    secondAlong F x (∇ F x) =
      flatAccel B N R ‖x‖*s^2 + (s/‖x‖)*N^2*‖a‖^2 -
      2*(s/‖x‖)*N^2*‖a‖^2-N^3*fderiv ℝ (fderiv ℝ η) x a a := by
  dsimp only
  unfold secondAlong
  rw [flatExponentHessian hR hη hx,flatRadialHessian hR hx]
  dsimp only
  rw [flat_gradient_radial_component hR hη hx,real_inner_self_eq_norm_sq,flat_gradient_norm_sq hR hη hx,
    flat_angular_on_gradient hR hη hx]
  ring

end MolecularGround

