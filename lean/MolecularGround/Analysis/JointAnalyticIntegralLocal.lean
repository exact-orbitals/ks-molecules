module
public import MolecularGround.Analysis.JointAnalyticTwoSided
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Filter Topology Metric MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local parameter-dependent interval integration is jointly analytic near a radial center. -/
theorem exists_jointAnalyticIntegral_local (f : E×ℝ→F) (a₀ : E) (b : ℝ)
    (hf : AnalyticAt ℝ f (a₀,b)) :
    ∃ R>0, ∃ G : E×ℝ→F, AnalyticOnNhd ℝ G (ball (a₀,b) R) ∧
      ∀ a t,‖a-a₀‖<R → |t-b|<R →
        G (a,t)=∫ s in b..t,f (a,s) := by
  let q : E×ℝ→F := fun x=> f (x.1,x.2+b)
  have hq0 : AnalyticAt ℝ q (a₀,0) := by
    have hpath : AnalyticAt ℝ (fun x : E×ℝ=>(x.1,x.2+b)) (a₀,0) :=
      ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt _).prod
        (((ContinuousLinearMap.snd ℝ E ℝ).analyticAt _).add analyticAt_const)
    apply AnalyticAt.comp (f:=fun x : E×ℝ=>(x.1,x.2+b)) (g:=f) (x:=(a₀,0)) _ hpath
    simpa using hf
  obtain ⟨R,hR,P,hP,hPzero,hd⟩ := exists_jointAnalyticPrimitive_twoSided q a₀ hq0
  obtain ⟨S,hS,hfS⟩ := hf.exists_ball_analyticOnNhd
  let T := min R S
  have hT : 0<T := lt_min hR hS
  let G : E×ℝ→F := fun x=>P (x.1,x.2-b)
  have hmem {a : E} {t : ℝ} (ha : ‖a-a₀‖<T) (ht : |t-b|<T) : (a,t)∈ball (a₀,b) S := by
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs]
    exact (max_lt ha ht).trans_le (min_le_right _ _)
  have hPmem {a : E} {t : ℝ} (ha : ‖a-a₀‖<T) (ht : |t-b|<T) : (a,t-b)∈ball (a₀,0) R := by
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs]
    exact (max_lt ha ht).trans_le (min_le_left _ _)
  have hGa : AnalyticOnNhd ℝ G (ball (a₀,b) T) := by
    intro x hx
    rw [mem_ball,dist_eq_norm,show x-(a₀,b)=(x.1-a₀,x.2-b) by ext <;> simp,
      Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hx
    have hpath : AnalyticAt ℝ (fun p : E×ℝ=>(p.1,p.2-b)) x :=
      ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt _).prod
        (((ContinuousLinearMap.snd ℝ E ℝ).analyticAt _).sub analyticAt_const)
    exact AnalyticAt.comp (f:=fun p : E×ℝ=>(p.1,p.2-b)) (g:=P)
      (hP _ (hPmem hx.1 hx.2)) hpath
  refine ⟨T,hT,G,hGa,fun a t ha ht=>?_⟩
  have hGzero : G (a,b)=0 := by simp [G,hPzero]
  have hd' (s : ℝ) (hs : |s-b|<T) : HasDerivAt (fun v=>G (a,v)) (f (a,s)) s := by
    have hh := (hd a (s-b) (ha.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _)))
    have hpath : HasDerivAt (fun v : ℝ=>v-b) 1 s :=
      (hasDerivAt_id s).sub_const _
    have h := hh.hasFDerivAt.comp_hasDerivAt s hpath
    convert h using 1
    · rfl
    · simp [q]
  have hsub : ∀ s∈Set.uIcc b t, |s-b|<T := by
    intro s hs
    change min b t≤s ∧ s≤max b t at hs
    rw [abs_lt] at ht ⊢
    constructor
    · have h1 : b-T<min b t := lt_min (by linarith) (by linarith [ht.1])
      linarith [h1.trans_le hs.1]
    · have h2 : max b t<b+T := max_lt (by linarith) (by linarith [ht.2])
      linarith [hs.2.trans_lt h2]
  have hcont : ContinuousOn (fun v=>f (a,v)) (Set.uIcc b t) := by
    intro s hs
    exact ((hfS (a,s) (hmem ha (hsub s hs))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hI : IntervalIntegrable (fun v=>f (a,v)) volume b t := hcont.intervalIntegrable
  by_cases hbt : b≤t
  · rw [Set.uIcc_of_le hbt] at hsub
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbt
      (fun s hs=>(hd' s (hsub s hs)).continuousAt.continuousWithinAt)
      (fun s hs=>hd' s (hsub s ⟨hs.1.le,hs.2.le⟩)) hI
    rw [h,hGzero,sub_zero]
  · have htb : t≤b := le_of_not_ge hbt
    rw [Set.uIcc_comm,Set.uIcc_of_le htb] at hsub
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb
      (fun s hs=>(hd' s (hsub s hs)).continuousAt.continuousWithinAt)
      (fun s hs=>hd' s (hsub s ⟨hs.1.le,hs.2.le⟩)) hI.symm
    rw [intervalIntegral.integral_symm t b,h,hGzero,zero_sub,neg_neg]
end MolecularGround
