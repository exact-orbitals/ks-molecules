module
public import MolecularGround.Analysis.JointLaurentTerms
public import MolecularGround.Analysis.JointLaurentRadius
public import MolecularGround.Analysis.LaurentLogDifferentiation
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The analytic coefficients of a local joint Laurent-log primitive. -/
def jointPrimitiveCoeff (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (m : ℤ) (j k : ℕ) : FormalMultilinearSeries ℝ (E×ℝ) F :=
  jointRadialMultiplier p (fun q=>LaurentLogSeries.primitiveLogCoeff (m+(q:ℤ)) j k)

def jointPrimitive (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (m : ℤ) (j : ℕ) (a : E) (t : ℝ) : F :=
  t^(m+1) • ∑ k∈Finset.range (j+2),Real.log t^k • (jointPrimitiveCoeff p m j k).sum (a,t)

lemma jointPrimitiveCoeff_radius_ge (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    {r : NNReal} (hr : (r:ENNReal)<p.radius) (m : ℤ) (j k : ℕ) :
    ((r/2:NNReal):ENNReal)≤(jointPrimitiveCoeff p m j k).radius :=
  jointRadialMultiplier_radius_ge_half p hr _ (by linarith [logAntiBound_nonneg j])
    (fun q=>LaurentLogSeries.primitiveLogCoeff_abs_le _ _ _)

/-- Jointly convergent primitive terms sum to the finite log-power
combination of joint analytic coefficients on the common smaller ball. -/
lemma jointPrimitive_hasSum (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    {r : NNReal} (hr : (r:ENNReal)<p.radius) (m : ℤ) (j : ℕ) (a : E) (t : ℝ)
    (ht : 0<t) (hx : ‖(a,t)‖ < ((r/2:NNReal):ℝ)) :
    HasSum (fun n=>jointPrimitiveTerm p m j n a t) (jointPrimitive p m j a t) := by
  have hq (k : ℕ) : HasSum (fun n=>jointPrimitiveCoeff p m j k n (fun _=>(a,t)))
      ((jointPrimitiveCoeff p m j k).sum (a,t)) := by
    have hr' : 0<(r/2:NNReal) := by exact_mod_cast ((norm_nonneg _).trans_lt hx)
    have hp : 0<(jointPrimitiveCoeff p m j k).radius :=
      (show (0:ENNReal)<(r/2:NNReal) by exact_mod_cast hr').trans_le
        (jointPrimitiveCoeff_radius_ge p hr m j k)
    have hm : (a,t)∈eball (0:E×ℝ) (jointPrimitiveCoeff p m j k).radius := by
      apply eball_subset_eball (jointPrimitiveCoeff_radius_ge p hr m j k)
      rw [eball_coe,mem_ball,dist_zero_right]
      exact hx
    simpa only [zero_add] using ((jointPrimitiveCoeff p m j k).hasFPowerSeriesOnBall hp).hasSum hm
  have hs := LaurentLogSeries.hasSum_finset (Finset.range (j+2))
    (fun k n=>Real.log t^k • jointPrimitiveCoeff p m j k n (fun _=>(a,t)))
    (fun k=>Real.log t^k • (jointPrimitiveCoeff p m j k).sum (a,t))
    (fun k _=>(hq k).const_smul _)
  have hs' := hs.const_smul (t^(m+1))
  convert hs' using 1
  · funext n
    exact jointPrimitiveTerm_eq p m j n a ht
  · rfl

/-- A Laurent-log term with jointly analytic coefficient has
an exact local radial primitive of the same kind, with joint analytic
coefficients. The radius does not depend on the angular point. This is
the missing analytic stability for the characteristic induction. -/
theorem jointPrimitive_hasDerivAt (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    {r : NNReal} (hr : 0<r) (hrp : (r:ENNReal)<p.radius)
    (m : ℤ) (j : ℕ) (a : E) (t : ℝ)
    (ha : ‖a‖<(r:ℝ)/4) (ht : 0<t) (ht' : t<(r:ℝ)/4) :
    HasDerivAt (jointPrimitive p m j a)
      ((t^m*Real.log t^j) • p.sum (a,t)) t := by
  let R := (r:ℝ)/4
  have hr0 : 0<(r:ℝ) := by exact_mod_cast hr
  have hR : 0<R := by dsimp [R]; positivity
  have htR : t<R := ht' 
  let l := t/2
  let u := (t+R)/2
  have hl : 0<l := by dsimp [l]; positivity
  have hlu : l<u := by dsimp [l,u]; linarith
  have htu : u<R := by dsimp [u]; linarith
  have htl : t∈Set.Ioo l u := ⟨by dsimp [l]; linarith,by dsimp [u]; linarith⟩
  obtain ⟨C,hC,hpC⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  have hc : ContinuousOn (fun x : ℝ=>x^m*Real.log x^j) (Set.Icc l u) := by
    intro x hx
    have hx0 : 0<x := hl.trans_le hx.1
    exact (((hasDerivAt_zpow m x (Or.inl hx0.ne')).continuousAt).mul
      ((Real.hasDerivAt_log hx0.ne').continuousAt.pow j)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max 0 K
  have hM : 0≤M := le_max_left _ _
  have hnorm (x : ℝ) (hx : x∈Set.Ioo l u) : ‖(a,x)‖<R := by
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_pos (hl.trans hx.1)]
    exact max_lt ha (hx.2.trans htu)
  have hsum (x : ℝ) (hx : x∈Set.Ioo l u) :
      HasSum (fun n=>jointPrimitiveTerm p m j n a x) (jointPrimitive p m j a x) :=
    jointPrimitive_hasSum p hrp m j a x (hl.trans hx.1)
      ((hnorm x hx).trans (by dsimp [R]; push_cast; linarith))
  have hdom (n : ℕ) (x : ℝ) (hx : x∈Set.Ioo l u) :
      ‖(x^m*Real.log x^j) • p n (fun _=>(a,x))‖≤(M*C)*(1/4:ℝ)^n := by
    have hp' : ‖p n (fun _=>(a,x))‖≤‖p n‖*R^n := by
      refine (p n).le_opNorm_mul_pow_of_le ?_
      exact (pi_norm_le_iff_of_nonneg hR.le).2 (fun _=>(hnorm x hx).le)
    rw [norm_smul]
    calc
      _ ≤ M*(‖p n‖*R^n) :=
        mul_le_mul ((hK x ⟨hx.1.le,hx.2.le⟩).trans (le_max_right _ _)) hp' (norm_nonneg _) hM
      _ = M*(‖p n‖*(r:ℝ)^n)*(1/4:ℝ)^n := by dsimp [R]; rw [div_pow]; simp [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpC n) hM) (by positivity)
  have hgeo : Summable (fun n=>(M*C)*(1/4:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/4:ℝ)‖<1)).mul_left _
  have hd := hasDerivAt_tsum_of_isPreconnected hgeo isOpen_Ioo isPreconnected_Ioo
    (fun n x hx=>jointPrimitiveTerm_hasDerivAt p m j n a (hl.trans hx.1))
    hdom htl (hsum t htl).summable htl
  have hmem : (a,t)∈eball (0:E×ℝ) p.radius := by
    apply eball_subset_eball hrp.le
    rw [eball_coe,mem_ball,dist_zero_right]
    exact (hnorm t htl).trans (by dsimp [R]; linarith)
  have hp : 0<p.radius := (show (0:ENNReal)<r by exact_mod_cast hr).trans hrp
  have htarget := (((p.hasFPowerSeriesOnBall hp).hasSum hmem).const_smul
    (t^m*Real.log t^j)).tsum_eq
  simp only [zero_add] at htarget
  rw [htarget] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds htl] with x hx
  exact (hsum x hx).tsum_eq.symm

end MolecularGround
