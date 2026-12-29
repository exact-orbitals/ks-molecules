module

public import MolecularGround.Fractional.TrimerMovingTube

/-! Strong derivatives of the moving tube tests. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

private lemma derivLift {t : ℝ} {I : Set ℝ} (hi : I ∈ 𝓝 t) (hc : Convex ℝ I)
    {v : ℝ → X → ℝ} {d : ℝ → X → ℝ}
    (hv : ∀ t, IsTest (v t)) (hd : ∀ s ∈ I, ∀ y, HasDerivAt (fun r => v r y) (d s y) s)
    (hcont : Continuous (d t)) {B : X → ℝ} (hb : MemLp B 2 volume)
    (hB : ∀ s ∈ I, ∀ y, ‖d s y‖ ≤ B y) :
    ∃ W : HeatSpace, HasDerivAt (fun s => (hv s).toConfigLp ℂ) W t ∧
      W =ᵐ[volume] fun y => (d t y : ℂ) := by
  have ht := mem_of_mem_nhds hi
  let U := fun s => (hv s).toConfigLp ℂ
  have hm : MemLp (d t) 2 volume := hb.of_le hcont.aestronglyMeasurable
    (ae_of_all _ fun y => (hB _ ht y).trans (Real.le_norm_self _))
  let W : HeatSpace := hm.ofReal.toLp _
  have hw : W =ᵐ[volume] fun y => (d t y : ℂ) := hm.ofReal.coeFn_toLp
  refine ⟨W,?_,hw⟩
  let f := fun s y => _root_.slope (fun r => v r y) t s
  have hu (s) : U s =ᵐ[volume] fun y => (v s y : ℂ) := (hv s).memLp.ofReal.coeFn_toLp
  have he (s) : _root_.slope U t s - W =ᵐ[volume] fun y => ((f s y - d t y : ℝ) : ℂ) := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (U s-U t)) W,Lp.coeFn_smul (s-t)⁻¹ (U s-U t),
      Lp.coeFn_sub (U s) (U t),hw,hu s,hu t] with y hy h1 h2 h3 h4 h5
    rw [hy,Pi.sub_apply,h1,Pi.smul_apply,h2,Pi.sub_apply,h3,
      show U s y = (v s y : ℂ) from h4,show U t y = (v t y : ℂ) from h5]
    simp [f,slope_def_module,Complex.real_smul]
  have hh (s) : ‖_root_.slope U t s - W‖^2 = ∫ y, ‖f s y - d t y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae (he s) (he s)]
    simp only [real_inner_self_eq_norm_sq,Complex.norm_real]
  have hlim : Tendsto (fun s => ∫ y, ‖f s y - d t y‖^2) (𝓝[≠] t) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun s y => ‖f s y - d t y‖^2) (f := fun _ => (0:ℝ)) (l := 𝓝[≠] t)
      (fun y => 4 * ‖B y‖^2) ?_ ?_ ((hb.integrable_norm_pow two_ne_zero).const_mul _) ?_
    · simpa using h
    · refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
      simp only [f,slope_def_module]
      exact (((((hv s).smooth.continuous.sub (hv t).smooth.continuous).const_smul (s-t)⁻¹).sub
        hcont).norm.pow 2)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hi,self_mem_nhdsWithin] with s hs hn
      refine ae_of_all _ fun y => ?_
      have h1 := hc.norm_image_sub_le_of_norm_deriv_le (f := fun r => v r y)
        (fun r hr => (hd r hr y).differentiableAt)
        (fun r hr => (hd r hr y).deriv.symm ▸ hB r hr y) ht hs
      have h2 : ‖f s y‖ ≤ B y := by
        rw [show f s y = _ from slope_def_module (fun r => v r y) t s,norm_smul,norm_inv,
          inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),mul_comm]
        exact h1
      rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg ((norm_nonneg _).trans h2)]
      nlinarith [norm_sub_le (f s y) (d t y),hB _ ht y,norm_nonneg (f s y-d t y)]
    · refine ae_of_all _ fun y => ?_
      simpa [f] using ((hasDerivAt_iff_tendsto_slope.mp (hd t ht y)).sub_const (d t y)).norm.pow 2
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp_rw [← hh] at hlim
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hlim.sqrt

variable {x : X} {R T : ℝ}

def speed (P : Path x R T) (t : ℝ) (y : X) :=
  (1/2 * ((‖y-x‖^2 * (t⁻¹)^2 - 9*t⁻¹) * free x t y) - 151/100 * free x t y) *
    cut R (P.center t) y + free x t y *
    (2 * glue₁ (1-‖y-P.center t‖^2/R^2) * (R^2)⁻¹ * ⟪y-P.center t,P.velocity t⟫_ℝ)

def Path.test (P : Path x R T) (s : ℝ) : HeatSpace :=
  (wave_test x s (show 0 < R by linarith [P.radius]) P.center).toConfigLp ℂ

lemma Path.test_ae (P : Path x R T) (s : ℝ) :
    P.test s =ᵐ[volume] fun y => (wave x R P.center s y : ℂ) :=
  (wave_test x s (by linarith [P.radius] : 0 < R) P.center).memLp.ofReal.coeFn_toLp

structure Smooth (P : Path x R T) : Prop where
  vel : Continuous P.velocity
  regular : ∀ t, HasDerivAt P.center (P.velocity t) t

variable {P : Path x R T} (hP : Smooth P) {t : ℝ}

include hP

lemma speed_deriv (ht : 0 < t) (y : X) :
    HasDerivAt (fun s => wave x R P.center s y) (speed P t y) t := by
  have h := (free_time x y ht).mul (cut_time y R t (hP.regular t))
  rw [laplace_free] at h
  exact h

lemma speed_cont {p : ℝ × X} (hp : 0 < p.1) : ContinuousAt (Function.uncurry (speed P)) p := by
  have hc : Continuous P.center := continuous_iff_continuousAt.mpr (fun t => (hP.regular t).continuousAt)
  have hv := hP.vel
  have hg := continuous_glue₁
  have hh : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  have hne := hp.ne'
  change ContinuousAt (fun q : ℝ × X => speed P q.1 q.2) p
  unfold speed free profile cut window
  have hne2 : 2*p.1 ≠ 0 := by positivity
  fun_prop

lemma test_deriv (ht : 0 < t) :
    ∃ W : HeatSpace, HasDerivAt P.test W t ∧
      W =ᵐ[volume] fun y => (speed P t y : ℂ) := by
  let I := Set.Icc (t/2) (2*t)
  have hi : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hs : ∀ s ∈ I, 0 < s := fun _ h => (half_pos ht).trans_le h.1
  have hc : Continuous P.center := continuous_iff_continuousAt.mpr (fun t => (hP.regular t).continuousAt)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t/2) (b := 2*t)).exists_bound_of_continuousOn hc.continuousOn
  let K := Metric.closedBall (0:X) (C+R)
  have hk : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := t/2) (b := 2*t) |>.prod hk).exists_bound_of_continuousOn (f := Function.uncurry
    (speed P)) (fun p hp => (speed_cont hP (p := p) (hs p.1 hp.1)).continuousWithinAt)
  have hb : MemLp (K.indicator fun _ => ‖M‖) 2 volume :=
    (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).2
      (by have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hk.measure_lt_top⟩
          exact memLp_const _)
  refine derivLift hi (convex_Icc _ _) (fun s =>
    wave_test x s (show 0 < R by linarith [P.radius]) P.center)
    (d := speed P) (fun s h => speed_deriv hP (hs s h)) ?_ hb ?_
  · exact continuous_iff_continuousAt.mpr fun y =>
      (speed_cont hP (p := (t,y)) ht).comp (f := fun y => (t,y))
        (continuousAt_const.prodMk continuousAt_id)
  intro s hs' y
  by_cases hy : y ∈ K
  · rw [Set.indicator_of_mem hy]
    exact (hM (s,y) ⟨hs',hy⟩).trans (Real.le_norm_self _)
  rw [Set.indicator_of_notMem hy]
  have hd : R < ‖y-P.center s‖ := by
    by_contra! h
    apply hy
    rw [show K = Metric.closedBall (0:X) (C+R) from rfl,mem_closedBall_iff_norm,sub_zero]
    exact (norm_le_norm_sub_add y (P.center s)).trans (by linarith [hC s hs'])
  have he : 1 - ‖y-P.center s‖^2/R^2 ≤ 0 := sub_nonpos.mpr
    ((one_le_div (by nlinarith [P.radius])).mpr (pow_le_pow_left₀ (by linarith [P.radius]) hd.le 2))
  obtain ⟨h1,h2,_⟩ := glue_of_nonpos he
  simp [speed,cut,window,h1,h2]

end MolecularGround.Fractional.Trimer.Tube
