module
public import MolecularGround.Analysis.ContinuumMomentArcPath
open Complex Metric MeasureTheory Set Filter
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentCircle_kernel (w : ℂ) (s : ℝ) (hs : 0<s) (hws : ‖w‖≠s) :
    (∮ z in C(0,s),1/(w-z)) = if ‖w‖<s then -(2*Real.pi*Complex.I) else 0 := by
  have he : (fun z : ℂ=>1/(w-z))=fun z=> (-1:ℂ)*(z-w)⁻¹ := by
    funext z
    rw [show w-z= -(z-w) by ring,one_div,inv_neg,neg_one_mul]
  rw [he,circleIntegral.integral_const_mul]
  split
  · rename_i h
    have hw : w∈ball 0 s := by simpa [mem_ball,dist_zero_right] using h
    rw [circleIntegral.integral_sub_inv_of_mem_ball hw,neg_one_mul]
  · rename_i h
    have hlt : s<‖w‖ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hws)
    have hd : DifferentiableOn ℂ (fun z : ℂ=>(z-w)⁻¹) (closedBall 0 s) := by
      apply DifferentiableOn.inv
      · exact (differentiable_id.sub (differentiable_const w)).differentiableOn
      · intro z hz hne
        have he := sub_eq_zero.mp hne
        subst z
        have hle : ‖w‖ ≤ s := by simpa [mem_closedBall,dist_zero_right] using hz
        exact (not_lt_of_ge hle) hlt
    have hdc : DiffContOnCl ℂ (fun z : ℂ=>(z-w)⁻¹) (ball 0 s) := by
      refine ⟨hd.mono ball_subset_closedBall,?_⟩
      rw [closure_ball _ hs.ne']
      exact hd.continuousOn
    rw [hdc.circleIntegral_eq_zero hs.le,mul_zero]

/-- At a shared radial contour point the two Cauchy transforms agree on
all nonendpoint angular parameters in a full turn around the radius. -/
theorem continuumMomentTransform_eq_shared_circle (θ₀ θ₁ : ℝ → ℝ) (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (w₀ w₁ : ℝ → ℂ) (R : ℝ) (hR : 0<R) (hθ : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioi R))) (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi R)))
    (hMom : ∀ m : ℕ,0 < m → (∫ r in Ioi R,w₀ r/(continuumMomentRay θ₀ r)^m)=(∫ r in Ioi R,w₁ r/(continuumMomentRay θ₁ r)^m))
    (s : ℝ) (hs : R ≤ s) (hShare : continuumMomentRay θ₀ s=continuumMomentRay θ₁ s)
    (t : ℝ) (ht : 0 < t) (ht2 : t<2*Real.pi) :
    continuumMomentTransform (continuumMomentRay θ₀) w₀ R (circleMap 0 s (θ₀ s+t)) =
      continuumMomentTransform (continuumMomentRay θ₁) w₁ R (circleMap 0 s (θ₀ s+t)) := by
  have hsame := continuumMomentRay_common_angle θ₀ θ₁ s (hR.trans_le hs) (hθ s hs) hShare
  let a := t/(2*Real.pi)
  have ha : 0<a := div_pos ht (by positivity)
  have ha1 : a<1 := (div_lt_one (by positivity)).2 ht2
  have he : continuumMomentRay (continuumMomentOuterAngle θ₀ θ₁ a) s=circleMap 0 s (θ₀ s+t) := by
    unfold continuumMomentRay continuumMomentOuterAngle
    rw [←hsame,min_self,max_self,circleMap_zero]
    have he' : θ₀ s+a*(θ₀ s+2*Real.pi-θ₀ s)=θ₀ s+t := by
      unfold a
      field_simp [Real.pi_ne_zero]
      ring
    rw [he']
  rw [←he]
  exact continuumMomentTransform_eq_outer_ray θ₀ θ₁ hθ₀ hθ₁ w₀ w₁ R hR hθ hw₀ hw₁ hMom a s ha ha1 (hR.trans_le hs).le

end MolecularGround
