module
public import MolecularGround.Analysis.PairSmoothAnalyticPrimitive
open Filter Topology Metric MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global real-ratio integration propagates the finite smooth-analytic
class. It uses connectedness in the ratio variable and local
integral representations, not uniform analyticity of angular data. -/
theorem smoothAnalyticIntegral_global {V : Set E} (hV : IsOpen V)
    (f : E×ℝ→ℂ) {l r t₀ : ℝ} (ht₀ : t₀∈Set.Ioo l r)
    (hf : ∀ a∈V,∀ t∈Set.Ioo l r,IsSmoothAnalyticSectionAt f a t) :
    ∀ a₀∈V,∀ t∈Set.Ioo l r,
      IsSmoothAnalyticSectionAt (fun p : E×ℝ=>∫ s in t₀..p.2,f (p.1,s)) a₀ t := by
  intro a₀ ha₀ t ht
  let I := Set.Ioo l r
  let P : E×ℝ→ℂ := fun p=>∫ s in t₀..p.2,f (p.1,s)
  obtain ⟨δ,hδ,hδV⟩ := Metric.isOpen_iff.1 hV a₀ ha₀
  have hInt (a : E) (ha : a∈V) (x y : ℝ) (hx : x∈I) (hy : y∈I) :
      IntervalIntegrable (fun s=>f (a,s)) volume x y := by
    have hsub : Set.uIcc x y⊆I := by
      intro z hz
      change min x y ≤ z ∧ z ≤ max x y at hz
      exact ⟨(lt_min hx.1 hy.1).trans_le hz.1,hz.2.trans_lt (max_lt hx.2 hy.2)⟩
    exact (show ContinuousOn (fun s=>f (a,s)) (Set.uIcc x y) from
      fun z hz=>((hf a ha z (hsub hz)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt).intervalIntegrable
  have hlocal (b : ℝ) (hb : b∈I) :
      ∃ T>0,∃ N : ℕ,∃ α : Fin N→E→ℝ,∃ G : Fin N→(E×ℝ)→ℂ,
        (∀ j,ContDiffAt ℝ ∞ (α j) a₀) ∧
        (∀ j,AnalyticOnNhd ℝ (G j) (ball (a₀,b) T)) ∧
        (∀ t,|t-b|<T → t∈I) ∧
        ∀ a t,‖a-a₀‖<T → |t-b|<T →
          P (a,t)=P (a,b)+∑ j,α j a • G j (a,t) := by
    obtain ⟨R,hR,N,α,G,hα,hGa,hGeq⟩ := (hf a₀ ha₀ b hb).local_integral
    let T := min (min R δ) (min (b-l) (r-b))
    have hT : 0<T := lt_min (lt_min hR hδ) (lt_min (sub_pos.2 hb.1) (sub_pos.2 hb.2))
    have hTR : T ≤ R := (min_le_left _ _).trans (min_le_left _ _)
    have hTδ : T ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
    have hTI (t : ℝ) (ht : |t-b|<T) : t∈I := by
      have ht' := abs_lt.1 ht
      have h1 : T ≤ b-l := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : T ≤ r-b := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    refine ⟨T,hT,N,α,G,hα,fun j=>(hGa j).mono (ball_subset_ball hTR),hTI,fun a t ha ht=>?_⟩
    have haV := hδV (by simpa only [mem_ball,dist_eq_norm] using ha.trans_le hTδ)
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hInt a haV t₀ b ht₀ hb) (hInt a haV b t hb (hTI t ht))
    rw [hGeq a t (ha.trans_le hTR) (ht.trans_le hTR)] at h
    exact h.symm
  have hlocaliff (b : ℝ) (hb : b∈I) :
      ∃ T>0,∀ s,|s-b|<T →
        s∈I ∧ (ContDiffAt ℝ ∞ (fun a=>P (a,b)) a₀ ↔ ContDiffAt ℝ ∞ (fun a=>P (a,s)) a₀) := by
    obtain ⟨T,hT,N,α,G,hα,hGa,hTI,hGeq⟩ := hlocal b hb
    refine ⟨T,hT,fun s hs=>⟨hTI s hs,?_⟩⟩
    have hG (j : Fin N) : AnalyticAt ℝ (fun a=>G j (a,s)) a₀ := by
      have hmem : (a₀,s)∈ball (a₀,b) T := by
        rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_self,Prod.norm_def]
        simp only [norm_zero,Real.norm_eq_abs,max_lt_iff]
        exact ⟨hT,hs⟩
      exact AnalyticAt.comp (f:=fun a : E=>(a,s)) (g:=G j)
        (hGa j (a₀,s) hmem) (analyticAt_id.prod analyticAt_const)
    let H := fun a=>∑ j,α j a • G j (a,s)
    have hH : ContDiffAt ℝ ∞ H a₀ := by
      have haux {ι : Type} [DecidableEq ι] (q : Finset ι) (Fj : ι→E→ℂ)
          (hFj : ∀ j∈q,ContDiffAt ℝ ∞ (Fj j) a₀) :
          ContDiffAt ℝ ∞ (fun a=>∑ j∈q,Fj j a) a₀ := by
        induction q using Finset.induction_on with
        | empty => simp; exact contDiffAt_const
        | insert j q hj ih =>
          simp only [Finset.sum_insert hj]
          exact (hFj j (Finset.mem_insert_self _ _)).add (ih fun k hk=>hFj k (Finset.mem_insert_of_mem hk))
      exact haux _ _ fun j _=>(hα j).smul (hG j).contDiffAt
    have he : (fun a=>P (a,s)) =ᶠ[𝓝 a₀] (fun a=>P (a,b)+H a) := by
      filter_upwards [ball_mem_nhds a₀ hT] with a ha
      exact hGeq a s (by simpa only [mem_ball,dist_eq_norm] using ha) hs
    constructor
    · intro hb'
      exact (hb'.add hH).congr_of_eventuallyEq he
    · intro hs'
      apply (hs'.sub hH).congr_of_eventuallyEq
      filter_upwards [he] with a ha
      change P (a,b)=P (a,s)-H a
      rw [ha,add_sub_cancel_right]
  have h₀ : ContDiffAt ℝ ∞ (fun a=>P (a,t₀)) a₀ := by
    rw [show (fun a=>P (a,t₀))=fun _=>0 by funext a; simp [P]]
    exact contDiffAt_const
  have hAll : ∀ t∈I,ContDiffAt ℝ ∞ (fun a=>P (a,t)) a₀ := fun t ht=>
    (isPreconnected_Ioo.induction₂ (fun b s=>ContDiffAt ℝ ∞ (fun a=>P (a,b)) a₀ ↔ ContDiffAt ℝ ∞ (fun a=>P (a,s)) a₀)
      (fun b hb=>by
        obtain ⟨T,hT,h⟩ := hlocaliff b hb
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hT)] with s hs
        exact (h s (by simpa only [mem_ball,Real.dist_eq] using hs)).2)
      (fun _ _ _ _ _ _=>Iff.trans) (fun _ _ _ _=>Iff.symm) ht₀ ht).1 h₀
  obtain ⟨T,hT,N,α,G,hα,hGa,hTI,hGeq⟩ := hlocal t ht
  let α' : Fin (N+1+1)→E→ℝ :=
    Fin.cases (fun a=>(P (a,t)).re) (Fin.cases (fun a=>(P (a,t)).im) α)
  let G' : Fin (N+1+1)→(E×ℝ)→ℂ :=
    Fin.cases (fun _=>1) (Fin.cases (fun _=>Complex.I) G)
  have hp := hAll t ht
  refine ⟨N+1+1,α',G',?_,?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun i=>?_) k) j
    · exact Complex.reCLM.contDiff.contDiffAt.comp a₀ hp
    · exact Complex.imCLM.contDiff.contDiffAt.comp a₀ hp
    · exact hα i
  · intro j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun i=>?_) k) j
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hGa i _ (mem_ball_self hT)
  filter_upwards [ball_mem_nhds (a₀,t) hT] with p hp
  have hp' : ‖p.1-a₀‖<T ∧ |p.2-t|<T := by
    simpa only [mem_ball,dist_eq_norm,show p-(a₀,t)=(p.1-a₀,p.2-t) by ext <;> simp,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] using hp
  change P p=_
  rw [hGeq p.1 p.2 hp'.1 hp'.2]
  simp only [Fin.sum_univ_succ,α',G',Fin.cases_zero,Fin.cases_succ]
  have hRe : (P (p.1,t)).re • (1:ℂ)+(P (p.1,t)).im • Complex.I=P (p.1,t) := by
    simpa [Complex.real_smul] using Complex.re_add_im (P (p.1,t))
  rw [←add_assoc,hRe]
end MolecularGround
