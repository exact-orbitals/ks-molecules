module
public import MolecularGround.Analysis.JointLaurentPrimitive
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local radial primitive for an arbitrary jointly analytic angular and
radial coefficient. The coefficient functions of the primitive are
jointly analytic at the endpoint and the same neighborhood works for
all angular points and all its logarithmic powers. -/
theorem exists_jointLaurentEndpoint_primitive (f : E×ℝ→F) (a₀ : E)
    (hf : AnalyticAt ℝ f (a₀,0)) (m : ℤ) (j : ℕ) :
    ∃ R>0, ∃ g : ℕ→E×ℝ→F,
      (∀ k,AnalyticAt ℝ (g k) (a₀,0)) ∧
      ∀ a t,‖a-a₀‖<R → 0<t → t<R →
        HasDerivAt (fun s=>s^(m+1) • ∑ k∈Finset.range (j+2),
          Real.log s^k • g k (a,s))
          ((t^m*Real.log t^j) • f (a,t)) t := by
  obtain ⟨p,r,hp⟩ := hf
  have hr : 0<r := hp.r_pos
  obtain ⟨q,hq,hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hq0 : 0<q := by exact_mod_cast hq
  have hqp : (q:ENNReal)<p.radius := hqr.trans_le hp.r_le
  let R := (q:ℝ)/4
  have hR : 0<R := by dsimp [R]; positivity
  let g : ℕ→E×ℝ→F := fun k x=>(jointPrimitiveCoeff p m j k).sum (x-(a₀,0))
  refine ⟨R,hR,g,?_,?_⟩
  · intro k
    have hqp' : 0<(jointPrimitiveCoeff p m j k).radius :=
      (show (0:ENNReal)<(q/2:NNReal) by positivity).trans_le
        (jointPrimitiveCoeff_radius_ge p hqp m j k)
    have hA := ((jointPrimitiveCoeff p m j k).hasFPowerSeriesOnBall hqp').analyticAt
    have hsub : AnalyticAt ℝ (fun x : E×ℝ=>x-(a₀,0)) (a₀,0) :=
      analyticAt_id.sub analyticAt_const
    have he : ((a₀,0):E×ℝ)-(a₀,0)=0 := sub_self _
    rw [←he] at hA
    change AnalyticAt ℝ ((jointPrimitiveCoeff p m j k).sum ∘ (fun x : E×ℝ=>x-(a₀,0))) (a₀,0)
    exact AnalyticAt.comp (f:=fun x : E×ℝ=>x-(a₀,0)) (g:=(jointPrimitiveCoeff p m j k).sum) (x:=(a₀,0)) hA hsub
  · intro a t ha ht ht'
    have h := jointPrimitive_hasDerivAt p hq0 hqp m j (a-a₀) t ha ht ht'
    have hmem : (a-a₀,t)∈eball (0:E×ℝ) r := by
      apply eball_subset_eball hqr.le
      rw [eball_coe,mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht]
      have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
      have hR' : R<(q:ℝ) := by dsimp [R]; linarith
      exact (max_lt ha ht').trans hR'
    have hsum := (hp.hasSum hmem).tsum_eq
    have he : ((a₀,0):E×ℝ)+(a-a₀,t)=(a,t) := by ext <;> simp <;> abel
    rw [he] at hsum
    have heq : p.sum (a-a₀,t)=f (a,t) := hsum
    rw [heq] at h
    convert h using 1
    funext s
    simp [g,jointPrimitive]
end MolecularGround
