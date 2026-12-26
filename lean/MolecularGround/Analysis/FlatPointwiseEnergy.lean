module

public import MolecularGround.Analysis.FlatSupport

/-!
# The lower bound at every point

All terms with the weight and its derivatives together are at least a multiple of `r⁻² |w|²`.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
 [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma flat_partial_congr {F G : E → ℝ} {x : E} (h : F =ᶠ[𝓝 x] G) (i : ι) :
    partialDeriv i F =ᶠ[𝓝 x] partialDeriv i G := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [partialDeriv,hy]

/-- The lower bound at a point near which `F` and `w` agree with the exponent and with `4D/5r`, from
bounds for their derivatives. -/
lemma flat_pointwise_energy {D B sigma R : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hs : 0 ≤ sigma) (hs1 : sigma ≤ 1) (hR : 0 < R)
    {η : E → ℝ} (hη : IsFlatAngularWeight η) {x : E} (hx : R ≤ ‖x‖)
    {F w : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF_loc : F =ᶠ[𝓝 x] flatExponent D B sigma R η)
    (hw : w x = 4*D/(5*‖x‖))
    {C₁ C₂ K M : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ‖∇ η x‖ ≤ C₁/‖x‖)
    (h2 : ‖iteratedFDeriv ℝ 2 η x‖ ≤ C₂/‖x‖^2)
    (hK : 0 ≤ K) (hLap : |Δ (flatExponent D B sigma R η) x| ≤ 2*K/‖x‖)
    (hLap' : Δ F x = Δ (flatExponent D B sigma R η) x)
    (hsmall : flatB B (sigma*R) R ‖x‖/‖x‖ ≤ D/20)
    (hσsmall : sigma*(Fintype.card ι : ℝ)*C₂ ≤ D/20)
    (hσdrift : 4*D*(sigma*C₁)^2 ≤ (D/10)*D^2)
    (hrlarge : 4*D ≤ D^2*‖x‖)
    (hσmass : 4*sigma*((2*D+C₂)*C₁^2) ≤ D^2/20)
    (hM : 0 ≤ M) (hE : -(1/4:ℝ)*Δ (Δ F) x+(1/2:ℝ)*Δ w x-w x^2 ≥ -M/‖x‖^2-M/‖x‖^3)
    (hR1 : 1 ≤ ‖x‖) (hBbig : 20*(M+4*D*K^2/D^2) ≤ D^2*B)
    (v : E → H) (g : ι → E → H) :
    (D^2/20)*(flatB B (sigma*R) R ‖x‖/‖x‖^2)*‖v x‖^2 ≤
      ‖drift F v g x‖^2+freeGradientTerm F w g x+freeScalarTerm D F w x*‖v x‖^2 := by
  let r := ‖x‖
  let b := flatB B (sigma*R) R r
  let F₀ := flatExponent D B sigma R η
  let n := fun i : ι => x i/r
  let p := ∑ i,n i • g i x
  let t := fun i => g i x-n i • p
  have hr : 0 < r := hR.trans_le hx
  have hb : B ≤ b := by unfold b flatB flatTau; exact le_add_of_nonneg_right (by positivity)
  have hb0 : 0 ≤ b := hB.trans hb
  have hpart (i : ι) : partialDeriv i F x = partialDeriv i F₀ x := (flat_partial_congr hF_loc i).eq_of_nhds
  have hessian (i j : ι) : partialDeriv i (partialDeriv j F) x = partialDeriv i (partialDeriv j F₀) x :=
    (flat_partial_congr (flat_partial_congr hF_loc j) i).eq_of_nhds
  have hdeq : drift F v g x = drift F₀ v g x := by simp only [drift,hpart,hLap',F₀]
  have hG := flat_gradient_coefficient hD hB hs hR hη hx hC₂ h2 hsmall hσsmall (fun i => g i x)
  change -(D/r)*‖p‖^2+(D/(10*r))*(∑ i,‖t i‖^2) ≤ _ at hG
  have hG' : -(D/r)*‖p‖^2+(D/(10*r))*(∑ i,‖t i‖^2) ≤ freeGradientTerm F w g x := by
    simpa only [freeGradientTerm,hw,hessian] using hG
  have hD' := flat_drift_bound hD hB hs hR hη hx hC₁ h1 hK hLap v g
  change D*‖p‖ ≤ ‖drift F₀ v g x‖+(sigma*C₁)*√(∑ i,‖t i‖^2)+K/r*‖v x‖ at hD'
  rw [← hdeq] at hD'
  have hT : 0 ≤ ∑ i,‖t i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA := flat_drift_absorption hD (show 0 < D/10 by positivity) hD hK hr hrlarge
    (mul_nonneg hs hC₁) hσdrift (norm_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) hD'
  rw [Real.sq_sqrt hT,show D/10/r = D/(10*r) by ring] at hA
  have hAG : -(4*D*K^2/(D^2*r^3))*‖v x‖^2 ≤ ‖drift F v g x‖^2+freeGradientTerm F w g x := by
    linarith only [hG',hA]
  have hMgeom := flat_mass_geometry hD hB hs hs1 hR hη hx hC₁ hC₂ h1 h2 hsmall
  have hS : (D^2/20)*(b/r^2) + (D^2/10)*(b/r^2) ≤
      secondAlong F x (∇ F x)+w x*(‖∇ F x‖^2-D^2) := by
    have hgrad := hF_loc.gradient.eq_of_nhds
    rw [hgrad,hw,secondAlong_congr hF_loc]
    calc _ ≤ (D^2/5-4*sigma*((2*D+C₂)*C₁^2))*b/r^2 := by
          calc _ = (D^2/20+D^2/10)*(b/r^2) := by ring
            _ ≤ (D^2/5-4*sigma*((2*D+C₂)*C₁^2))*(b/r^2) := mul_le_mul_of_nonneg_right (by linarith only [hσmass]) (div_nonneg hb0 (sq_nonneg r))
            _ = _ := by ring
      _ ≤ _ := hMgeom
  have hnorm : (∑ i,partialDeriv i F x^2) = ‖∇ F x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs,gradient_apply]
  have hS' : (D^2/20)*(b/r^2)+(D^2/10)*(b/r^2)-M/r^2-M/r^3 ≤ freeScalarTerm D F w x := by
    unfold freeScalarTerm
    rw [hnorm]
    have he : (∑ i,∑ j,partialDeriv i (partialDeriv j F) x*partialDeriv i F x*partialDeriv j F x) =
      secondAlong F x (∇ F x) := by
        simp [secondAlong_eq_sum hF, MolecularGround.hessian, gradient_apply]
    rw [he]
    change -(1/4:ℝ)*Δ (Δ F) x+(1/2:ℝ)*Δ w x-w x^2 ≥ -M/r^2-M/r^3 at hE
    have hh := add_le_add hS hE
    convert hh using 1 <;> ring
  let C := M+4*D*K^2/D^2
  have hC : 0 ≤ C := by positivity
  have hAbs := flat_mass_absorption hD hb hR1 hC hBbig (le_refl ((D^2/10)*(b/r^2)-C/r^2-C/r^3))
  have hSS : (D^2/20)*(b/r^2) + (4*D*K^2/(D^2*r^3)) ≤ freeScalarTerm D F w x := by
    have he : C/r^3 = M/r^3+4*D*K^2/(D^2*r^3) := by dsimp [C]; ring
    rw [he] at hAbs
    have hCM : M/r^2 ≤ C/r^2 := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg r)
    linarith only [hAbs,hCM,hS']
  have hh := mul_le_mul_of_nonneg_right hSS (sq_nonneg ‖v x‖)
  nlinarith only [hh,hAG]

end MolecularGround


namespace MolecularGround
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
lemma flat_laplacian_congr {F G : E → ℝ} {x : E} (h : F =ᶠ[𝓝 x] G) : Δ F x = Δ G x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F (EuclideanSpace.basisFun ι ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis G (EuclideanSpace.basisFun ι ℝ)]
  dsimp only
  rw [
    (h.iteratedFDeriv ℝ 2).eq_of_nhds]
end MolecularGround
