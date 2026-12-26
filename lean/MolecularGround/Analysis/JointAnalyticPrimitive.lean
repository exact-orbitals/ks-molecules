module
public import MolecularGround.Analysis.JointLaurentEndpoint
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma jointPrimitiveCoeff_no_log (p : FormalMultilinearSeries ℝ (E×ℝ) F) :
    jointPrimitiveCoeff p 0 0 1=0 := by
  funext n
  unfold jointPrimitiveCoeff jointRadialMultiplier
  have hz (q : ℕ) : LaurentLogSeries.primitiveLogCoeff (q:ℤ) 0 1=0 := by
    unfold LaurentLogSeries.primitiveLogCoeff
    have hn : (q:ℤ)≠-1 := by omega
    rw [if_neg hn]
    exact logAntiPoly_coeff_zero _ _ _ (by omega)
  simp [hz]

lemma jointPrimitive_zeroPower (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (a : E) (t : ℝ) :
    jointPrimitive p 0 0 a t=t • (jointPrimitiveCoeff p 0 0 0).sum (a,t) := by
  unfold jointPrimitive
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  simp [jointPrimitiveCoeff_no_log,FormalMultilinearSeries.sum]

/-- A jointly analytic normalized primitive at an endpoint,
without any spurious log. It vanishes on the entire radial-zero slice,
so the finite smooth-angular factors can be carried through unchanged. -/
theorem exists_jointAnalyticPrimitive (f : E×ℝ→F) (a₀ : E)
    (hf : AnalyticAt ℝ f (a₀,0)) :
    ∃ R>0,∃ g : E×ℝ→F,AnalyticAt ℝ g (a₀,0) ∧
      ∀ a t,‖a-a₀‖<R → 0<t → t<R →
        HasDerivAt (fun s=>s • g (a,s)) (f (a,t)) t := by
  obtain ⟨p,r,hp⟩ := hf
  have hr : 0<r := hp.r_pos
  obtain ⟨q,hq,hqr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr
  have hq0 : 0<q := by exact_mod_cast hq
  have hqp : (q:ENNReal)<p.radius := hqr.trans_le hp.r_le
  let R := (q:ℝ)/4
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq0
  have hR : 0<R := by dsimp [R]; positivity
  let g : E×ℝ→F := fun x=>(jointPrimitiveCoeff p 0 0 0).sum (x-(a₀,0))
  refine ⟨R,hR,g,?_,?_⟩
  · have hqp' : 0<(jointPrimitiveCoeff p 0 0 0).radius :=
      (show (0:ENNReal)<(q/2:NNReal) by positivity).trans_le
        (jointPrimitiveCoeff_radius_ge p hqp 0 0 0)
    have hA := ((jointPrimitiveCoeff p 0 0 0).hasFPowerSeriesOnBall hqp').analyticAt
    have hsub : AnalyticAt ℝ (fun x : E×ℝ=>x-(a₀,0)) (a₀,0) :=
      analyticAt_id.sub analyticAt_const
    have he : ((a₀,0):E×ℝ)-(a₀,0)=0 := sub_self _
    rw [←he] at hA
    exact AnalyticAt.comp (f:=fun x : E×ℝ=>x-(a₀,0)) (g:=(jointPrimitiveCoeff p 0 0 0).sum) (x:=(a₀,0)) hA hsub
  · intro a t ha ht ht'
    have h := jointPrimitive_hasDerivAt p hq0 hqp 0 0 (a-a₀) t ha ht ht'
    have hmem : (a-a₀,t)∈eball (0:E×ℝ) r := by
      apply eball_subset_eball hqr.le
      rw [eball_coe,mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht]
      have hR' : R<(q:ℝ) := by dsimp [R]; linarith
      exact (max_lt ha ht').trans hR'
    have hsum := (hp.hasSum hmem).tsum_eq
    have he : ((a₀,0):E×ℝ)+(a-a₀,t)=(a,t) := by ext <;> simp <;> abel
    rw [he] at hsum
    have heq : p.sum (a-a₀,t)=f (a,t) := hsum
    rw [heq] at h
    simp only [zpow_zero,pow_zero,one_mul,one_smul] at h
    convert h using 1
    funext s
    rw [jointPrimitive_zeroPower]
    simp [g]
end MolecularGround
