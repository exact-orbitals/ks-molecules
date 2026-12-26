module

public import MolecularGround.Analysis.FlatMassGeometry

/-!
# The gradient term in the estimate for flat functions

A lower bound for the quadratic form of the gradient that belongs to the weight: the part along the
sphere is positive, and the part along the radius has a small negative bound.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_hessian_entry_local {F : E → ℝ} {x : E}
    (hF : ContDiffAt ℝ 2 F x) (i j : ι) :
    partialDeriv i (partialDeriv j F) x =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold partialDeriv
  rw [fderiv_clm_apply ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) (differentiableAt_const _)]
  simp

lemma flat_hessian_entry {D B sigma R : ℝ} (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : x ≠ 0) (i j : ι) :
    let n := fun k : ι => x k/‖x‖
    let r := ‖x‖
    (partialDeriv i (partialDeriv j (flatExponent D B sigma R η)) x) =
      flatAccel B (sigma*R) R r*n i*n j+
      (flatSpeed D B (sigma*R) R r/r)*((if i=j then 1 else 0)-n i*n j) -
      (sigma*R)*fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  dsimp only
  have hs : ContDiffAt ℝ 2 (flatExponent D B sigma R η) x :=
    ((flatExponent_smooth hη hR).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)
  rw [flat_hessian_entry_local hs,flatExponentHessian hR hη hx,flatRadialHessian hR hx]
  dsimp only
  simp only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,mul_one]
  have he : (EuclideanSpace.single i (1:ℝ)).ofLp j = if i=j then 1 else 0 := by
    change (EuclideanSpace.single i (1:ℝ)) j = _
    simp [eq_comm]
  rw [he]
  ring

end MolecularGround



namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_radial_norm {x : E} (hx : x ≠ 0) :
    ∑ i, (x i/‖x‖)^2 = 1 := by
  simp only [div_pow,← Finset.sum_div]
  have he := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs,sq_abs] at he
  rw [← he,div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))]

/-- A lower bound for the form of the gradient, with a negative radial part and a positive
tangential part. -/
lemma flat_gradient_coefficient {D B sigma R : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hs : 0 ≤ sigma) (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : R ≤ ‖x‖)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (h2 : ‖iteratedFDeriv ℝ 2 η x‖ ≤ C₂/‖x‖^2)
    (hsmall : flatB B (sigma*R) R ‖x‖/‖x‖ ≤ D/20)
    (hσsmall : sigma*(Fintype.card ι : ℝ)*C₂ ≤ D/20)
    (g : ι → H) :
    let n := fun i : ι => x i/‖x‖
    let p := ∑ i,n i • g i
    let t : ι → H := fun i => g i-n i • p
    (-(D/‖x‖)*‖p‖^2+(D/(10*‖x‖))*(∑ i,‖t i‖^2) ≤
      (∑ i,∑ j,partialDeriv i (partialDeriv j (flatExponent D B sigma R η)) x*⟪g i,g j⟫_ℝ) - 4*D/(5*‖x‖)*(∑ i,‖g i‖^2)) := by
  dsimp only
  let r := ‖x‖
  let N := sigma*R
  let n := fun i : ι => x i/r
  let p := ∑ i,n i • g i
  let t := fun i => g i-n i • p
  let a := flatAccel B N R r
  let s := flatSpeed D B N R r
  let b := flatB B N R r
  have hr : 0 < r := hR.trans_le hx
  have hx0 := norm_pos_iff.1 hr
  have hN : 0 ≤ N := mul_nonneg hs hR.le
  have hb : 0 ≤ b := by unfold b flatB flatTau; positivity
  have hspeed : s = D+b/r := rfl
  have hsD : D ≤ s := by rw [hspeed]; exact le_add_of_nonneg_right (by positivity)
  let h := fun i j : ι => fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hh (i j : ι) : |h i j| ≤ C₂/r^2 := by
    have HH := flat_hessian_bound η x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [h] using HH.trans (by simpa using h2)
  have herror := flatGradientForm_error h g (div_nonneg hC₂ (sq_nonneg r)) hh
  have hsum := (radial_tangential_split n (flat_radial_norm hx0) g).2
  change (∑ i,‖g i‖^2) = ‖p‖^2+∑ i,‖t i‖^2 at hsum
  have hrad := flatGradientForm_radial n g a (s/r)
  have heq : (∑ i,∑ j,partialDeriv i (partialDeriv j (flatExponent D B sigma R η)) x*⟪g i,g j⟫_ℝ) =
      (∑ i,∑ j,(a*n i*n j+(s/r)*((if i=j then 1 else 0)-n i*n j))*⟪g i,g j⟫_ℝ) -
      N*(∑ i,∑ j,h i j*⟪g i,g j⟫_ℝ) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [flat_hessian_entry hR hη hx0 i j]
    dsimp only [n,a,s,r,N,h]
    ring
  have hminor : N*(C₂/r^2)*(Fintype.card ι : ℝ) ≤ D/(20*r) := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ sigma*C₂*(Fintype.card ι : ℝ) by positivity)
    have hh2 := mul_le_mul_of_nonneg_right hσsmall hr.le
    apply (le_div_iff₀ (by positivity)).2
    have he : N*(C₂/r^2)*(Fintype.card ι : ℝ)*(20*r) = 20*sigma*R*C₂*(Fintype.card ι : ℝ)/r := by dsimp [N]; field_simp
    rw [he]
    apply (div_le_iff₀ hr).2
    nlinarith
  have herr := mul_le_mul_of_nonneg_left ((le_abs_self _).trans herror) hN
  have herr' := mul_le_mul_of_nonneg_right hminor (show 0 ≤ ∑ i,‖g i‖^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hhbound : N*(∑ i,∑ j,h i j*⟪g i,g j⟫_ℝ) ≤ D/(20*r)*(∑ i,‖g i‖^2) := by
    calc _ ≤ N*(C₂/r^2*(Fintype.card ι : ℝ)*(∑ i,‖g i‖^2)) := herr
      _ = N*(C₂/r^2)*(Fintype.card ι : ℝ)*(∑ i,‖g i‖^2) := by ring
      _ ≤ _ := herr'
  have ha : -(D/(16*r)) ≤ a := by
    have H := flatAccel_lower hB hN hR hr
    change -(5/4:ℝ)*b/r^2 ≤ a at H
    have hsm := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (5/4:ℝ)/r by positivity)
    have hle : (5/4:ℝ)*b/r^2 ≤ D/(16*r) := by
      convert hsm using 1 <;> dsimp [r,b,N] <;> ring
    exact (neg_le_neg hle).trans (by simpa only [neg_mul,neg_div] using H)
  have hp := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖p‖)
  have ht := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsD hr.le) (show 0 ≤ ∑ i,‖t i‖^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [heq,hrad]
  change _ ≤ a*‖p‖^2+s/r*((∑ i,‖g i‖^2)-‖p‖^2)-N*(∑ i,∑ j,h i j*⟪g i,g j⟫_ℝ)-4*D/(5*r)*(∑ i,‖g i‖^2)
  rw [hsum] at *
  change -(D/r)*‖p‖^2+(D/(10*r))*(∑ i,‖t i‖^2) ≤ _
  let P := ‖p‖^2
  let T := ∑ i,‖t i‖^2
  let Q := N*(∑ i,∑ j,h i j*⟪g i,g j⟫_ℝ)
  have hP : 0 ≤ P := sq_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
  change -(D/r)*P+D/(10*r)*T ≤ a*P+s/r*(P+T-P)-Q-4*D/(5*r)*(P+T)
  have hpos := mul_nonneg (show 0 ≤ D/r by positivity) hP
  have hpos2 := mul_nonneg (show 0 ≤ D/r by positivity) hT
  have h1 : -(D/r)*P+D/(10*r)*T ≤ -(D/(16*r))*P+D/r*T-D/(20*r)*(P+T)-4*D/(5*r)*(P+T) := by
    have he : -(D/(16*r))*P+D/r*T-D/(20*r)*(P+T)-4*D/(5*r)*(P+T) - (-(D/r)*P+D/(10*r)*T) = (7/80:ℝ)*(D/r*P)+(1/20:ℝ)*(D/r*T) := by ring
    apply sub_nonneg.mp
    rw [he]
    positivity
  have h2 := add_le_add hp ht
  have h3 := sub_le_sub h2 hhbound
  have h4 := sub_le_sub_right h3 (4*D/(5*r)*(P+T))
  have hPT : P+T-P = T := by ring
  rw [hPT]
  exact h1.trans h4
end MolecularGround




