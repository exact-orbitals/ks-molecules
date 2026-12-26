module
public import MolecularGround.Analysis.JointAnalyticIntegralLocal
open Filter Topology Metric MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Joint analyticity of a parameter-dependent primitive on an entire
radial interval, provided the integrand is analytic on a product
neighborhood of the parameter and interval.  A local primitive patch
and connectedness of the real interval propagate the integration
constant without losing angular analyticity. -/
theorem jointAnalyticIntegral_global (f : E×ℝ→F) (a₀ : E) {δ l r t₀ : ℝ}
    (hδ : 0<δ) (ht₀ : t₀∈Set.Ioo l r)
    (hf : ∀ a,‖a-a₀‖<δ → ∀ t∈Set.Ioo l r, AnalyticAt ℝ f (a,t)) :
    ∀ t∈Set.Ioo l r, AnalyticAt ℝ (fun p : E×ℝ=>∫ s in t₀..p.2,f (p.1,s)) (a₀,t) := by
  let I := Set.Ioo l r
  let P : E×ℝ→F := fun p=>∫ s in t₀..p.2,f (p.1,s)
  have hInt (a : E) (ha : ‖a-a₀‖<δ) (x y : ℝ) (hx : x∈I) (hy : y∈I) :
      IntervalIntegrable (fun s=>f (a,s)) volume x y := by
    have hsub : Set.uIcc x y⊆I := by
      intro z hz
      change min x y≤z ∧ z≤max x y at hz
      exact ⟨(lt_min hx.1 hy.1).trans_le hz.1,hz.2.trans_lt (max_lt hx.2 hy.2)⟩
    exact (show ContinuousOn (fun s=>f (a,s)) (Set.uIcc x y) from
      fun z hz=>((hf a ha z (hsub hz)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt).intervalIntegrable
  have hlocal (b : ℝ) (hb : b∈I) :
      ∃ T>0,∃ G : E×ℝ→F, AnalyticOnNhd ℝ G (ball (a₀,b) T) ∧
        (∀ t, |t-b|<T → t∈I) ∧
        (∀ a t,‖a-a₀‖<T → |t-b|<T → P (a,t)=P (a,b)+G (a,t)) := by
    have h0 : ‖a₀-a₀‖<δ := by simpa using hδ
    obtain ⟨R,hR,G,hGa,hGeq⟩ := exists_jointAnalyticIntegral_local f a₀ b (hf a₀ h0 b hb)
    let T := min (min R δ) (min (b-l) (r-b))
    have hT : 0<T := lt_min (lt_min hR hδ) (lt_min (sub_pos.2 hb.1) (sub_pos.2 hb.2))
    have hTR : T≤R := (min_le_left _ _).trans (min_le_left _ _)
    have hTδ : T≤δ := (min_le_left _ _).trans (min_le_right _ _)
    have hTI (t : ℝ) (ht : |t-b|<T) : t∈I := by
      have ht' := abs_lt.1 ht
      have h1 : T≤b-l := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : T≤r-b := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    refine ⟨T,hT,G,hGa.mono (ball_subset_ball hTR),hTI,fun a t ha ht=>?_⟩
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hInt a (ha.trans_le hTδ) t₀ b ht₀ hb)
      (hInt a (ha.trans_le hTδ) b t hb (hTI t ht))
    rw [hGeq a t (ha.trans_le hTR) (ht.trans_le hTR)]
    exact h.symm
  have hlocaliff (b : ℝ) (hb : b∈I) :
      ∃ T>0,∀ t,|t-b|<T →
        t∈I ∧ (AnalyticAt ℝ (fun a=>P (a,b)) a₀ ↔ AnalyticAt ℝ (fun a=>P (a,t)) a₀) := by
    obtain ⟨T,hT,G,hGa,hTI,hGeq⟩ := hlocal b hb
    refine ⟨T,hT,fun t ht=>⟨hTI t ht,?_⟩⟩
    have hG : AnalyticAt ℝ (fun a=>G (a,t)) a₀ := by
      have hmem : (a₀,t)∈ball (a₀,b) T := by
        rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_self,Prod.norm_def]
        simp only [norm_zero,Real.norm_eq_abs,max_lt_iff]
        exact ⟨hT,ht⟩
      exact AnalyticAt.comp (f:=fun a : E=>(a,t)) (g:=G)
        (hGa (a₀,t) hmem) (analyticAt_id.prod analyticAt_const)
    have he : (fun a=>P (a,t)) =ᶠ[𝓝 a₀] (fun a=>P (a,b)+G (a,t)) := by
      filter_upwards [ball_mem_nhds a₀ hT] with a ha
      exact hGeq a t (by simpa only [mem_ball,dist_eq_norm] using ha) ht
    constructor
    · intro hb'
      exact (hb'.add hG).congr he.symm
    · intro ht'
      apply (ht'.sub hG).congr
      filter_upwards [he] with a ha
      change P (a,t)-G (a,t)=P (a,b)
      rw [ha,add_sub_cancel_right]
  have h₀ : AnalyticAt ℝ (fun a=>P (a,t₀)) a₀ := by
    rw [show (fun a=>P (a,t₀))=fun _=>0 by funext a; simp [P]]
    exact analyticAt_const
  have hAll : ∀ t∈I,AnalyticAt ℝ (fun a=>P (a,t)) a₀ := fun t ht=>
    (isPreconnected_Ioo.induction₂ (fun b s=>AnalyticAt ℝ (fun a=>P (a,b)) a₀ ↔ AnalyticAt ℝ (fun a=>P (a,s)) a₀)
      (fun b hb=>by
        obtain ⟨T,hT,h⟩ := hlocaliff b hb
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hT)] with s hs
        exact (h s (by simpa only [mem_ball,Real.dist_eq] using hs)).2)
      (fun _ _ _ _ _ _=>Iff.trans) (fun _ _ _ _=>Iff.symm) ht₀ ht).1 h₀
  intro t ht
  obtain ⟨T,hT,G,hGa,hTI,hGeq⟩ := hlocal t ht
  have hP : AnalyticAt ℝ (fun a=>P (a,t)) a₀ := hAll t ht
  have hG : AnalyticAt ℝ G (a₀,t) := hGa _ (mem_ball_self hT)
  have hA : AnalyticAt ℝ (fun p : E×ℝ=>P (p.1,t)+G p) (a₀,t) :=
    (AnalyticAt.comp (f:=ContinuousLinearMap.fst ℝ E ℝ) (g:=fun a=>P (a,t))
      hP ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt _)).add hG
  apply hA.congr
  filter_upwards [ball_mem_nhds (a₀,t) hT] with p hp
  rw [mem_ball,dist_eq_norm,show p-(a₀,t)=(p.1-a₀,p.2-t) by ext <;> simp,
    Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hp
  exact (hGeq p.1 p.2 hp.1 hp.2).symm
end MolecularGround
