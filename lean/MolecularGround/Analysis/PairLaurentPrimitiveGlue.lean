module
public import MolecularGround.Analysis.PairLaurentPrimitiveSection
public import MolecularGround.Analysis.PairSmoothAnalyticGlobal
open Filter Topology Metric MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation at a sufficiently small positive ratio preserves all
angular derivatives, for a single finite endpoint germ. -/
lemma JointLaurentSection.exists_eval_smooth {a₀ : E} (H : JointLaurentSection E ℂ a₀) :
    ∃ R>0,∀ t,0<t → t<R → ContDiffAt ℝ ∞ (fun a=>H.eval a t) a₀ := by
  choose r hr hA using fun i : Fin H.size=>(H.analytic_at i).exists_ball_analyticOnNhd
  obtain ⟨R,hR,hrR⟩ := JointLaurentSection.finite_common_radius r hr
  refine ⟨R,hR,fun t ht htR=>?_⟩
  have hh (i : Fin H.size) : AnalyticAt ℝ (fun a=>H.analytic i (a,t)) a₀ := by
    have hm : (a₀,t)∈ball (a₀,0) (r i) := by
      rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht]
      change max ‖(0:E)‖ _ < _
      rw [norm_zero]
      exact max_lt (hr i) (htR.trans_le (hrR i))
    exact AnalyticAt.comp (f:=fun a : E=>(a,t)) (g:=H.analytic i)
      (hA i _ hm) (analyticAt_id.prod analyticAt_const)
  have hf {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι→E→ℂ)
      (h : ∀ i∈s,ContDiffAt ℝ ∞ (f i) a₀) : ContDiffAt ℝ ∞ (fun a=>∑ i∈s,f i a) a₀ := by
    induction s using Finset.induction_on with
    | empty => simp; exact contDiffAt_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
  unfold JointLaurentSection.eval
  exact hf _ _ fun i _=>((H.angular_smooth i).mul contDiffAt_const).smul (hh i).contDiffAt

/-- Adding an arbitrary smooth complex angular constant does not change
the Laurent-log character; zero power is included in the minimum. -/
def JointLaurentSection.addAngularConstant {a₀ : E} (H : JointLaurentSection E ℂ a₀)
    (c : E→ℂ) (hc : ContDiffAt ℝ ∞ c a₀) : JointLaurentSection E ℂ a₀ where
  size := H.size+1+1
  angular := Fin.cases (fun a=>(c a).re) (Fin.cases (fun a=>(c a).im) H.angular)
  angular_smooth := by
    intro i
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun j=>?_) k) i
    · exact Complex.reCLM.contDiff.contDiffAt.comp a₀ hc
    · exact Complex.imCLM.contDiff.contDiffAt.comp a₀ hc
    · exact H.angular_smooth j
  analytic := Fin.cases (fun _=>1) (Fin.cases (fun _=>Complex.I) H.analytic)
  analytic_at := by
    intro i
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun j=>?_) k) i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact H.analytic_at j
  power := Fin.cases 0 (Fin.cases 0 H.power)
  logPower := Fin.cases 0 (Fin.cases 0 H.logPower)

lemma JointLaurentSection.addAngularConstant_eval {a₀ : E} (H : JointLaurentSection E ℂ a₀)
    (c : E→ℂ) (hc : ContDiffAt ℝ ∞ c a₀) (a : E) (t : ℝ) :
    (H.addAngularConstant c hc).eval a t=H.eval a t+c a := by
  let A : Fin (H.size+1+1)→E→ℝ :=
    Fin.cases (fun a=>(c a).re) (Fin.cases (fun a=>(c a).im) H.angular)
  let P : Fin (H.size+1+1)→ℤ := Fin.cases 0 (Fin.cases 0 H.power)
  let L : Fin (H.size+1+1)→ℕ := Fin.cases 0 (Fin.cases 0 H.logPower)
  let G : Fin (H.size+1+1)→(E×ℝ)→ℂ :=
    Fin.cases (fun _=>1) (Fin.cases (fun _=>Complex.I) H.analytic)
  change (∑ i : Fin (H.size+1+1),(A i a*(t^(P i)*Real.log t^(L i))) • G i (a,t))=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [JointLaurentSection.eval,A,P,L,G,Fin.cases_zero,Fin.cases_succ,zpow_zero,pow_zero,mul_one,Complex.real_smul]
  have hc' : ((c a).re:ℂ)+((c a).im:ℂ)*Complex.I=c a := by simpa using Complex.re_add_im (c a)
  rw [←add_assoc,hc',add_comm]

lemma JointLaurentSection.addAngularConstant_power {a₀ : E} (H : JointLaurentSection E ℂ a₀)
    (c : E→ℂ) (hc : ContDiffAt ℝ ∞ c a₀) (pmin : ℤ) (hp : ∀ j,pmin≤H.power j) :
    ∀ j,min pmin 0≤(H.addAngularConstant c hc).power j := by
  intro j
  refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun i=>?_) k) j
  · exact min_le_right _ _
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (hp i)

/-- Glue a true primitive on a positive ratio interval to its endpoint
Laurent-log primitive, with a smooth angular integration
constant. The result has the exact lower power min(pmin+1,0). -/
theorem smoothLaurentPrimitive_glue {V : Set E} (hV : IsOpen V)
    {a₀ : E} (ha₀ : a₀∈V) {T : ℝ} (hT : 0<T)
    (f P : E×ℝ→ℂ) (pmin : ℤ)
    (hf : IsSmoothLaurentSectionAt f a₀ pmin)
    (hP : ∀ a∈V,∀ t∈Set.Ioo 0 T,HasDerivAt (fun s=>P (a,s)) (f (a,t)) t)
    (hPs : ∀ t∈Set.Ioo 0 T,ContDiffAt ℝ ∞ (fun a=>P (a,t)) a₀) :
    IsSmoothLaurentSectionAt P a₀ (min (pmin+1) 0) := by
  obtain ⟨G,hG,δ,hδ,heq⟩ := hf
  obtain ⟨H,hH,R,hR,hd⟩ := G.exists_primitiveSection pmin hG
  obtain ⟨S,hS,hHs⟩ := H.exists_eval_smooth
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.1 hV a₀ ha₀
  let q := min (min δ R) (min S (min r T))
  have hq : 0<q := lt_min (lt_min hδ hR) (lt_min hS (lt_min hr hT))
  have hqδ : q≤δ := (min_le_left _ _).trans (min_le_left _ _)
  have hqR : q≤R := (min_le_left _ _).trans (min_le_right _ _)
  have hqS : q≤S := (min_le_right _ _).trans (min_le_left _ _)
  have hqr : q≤r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqT : q≤T := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let t₁ := q/2
  have ht₁ : 0<t₁ := by dsimp [t₁]; positivity
  have ht₁q : t₁<q := by dsimp [t₁]; linarith
  let c := fun a=>P (a,t₁)-H.eval a t₁
  have hc : ContDiffAt ℝ ∞ c a₀ :=
    (hPs t₁ ⟨ht₁,ht₁q.trans_le hqT⟩).sub (hHs t₁ ht₁ (ht₁q.trans_le hqS))
  refine ⟨H.addAngularConstant c hc,H.addAngularConstant_power c hc (pmin+1) hH,q,hq,fun a t ha ht htq=>?_⟩
  have haV := hrV (by simpa only [mem_ball,dist_eq_norm] using ha.trans_le hqr)
  let F := fun s=>P (a,s)-H.eval a s
  have hdF (s : ℝ) (hs : s∈Set.Ioo 0 q) : HasDerivAt F 0 s := by
    have h1 := hP a haV s ⟨hs.1,hs.2.trans_le hqT⟩
    have h2 := hd a s (ha.trans_le hqR) hs.1 (hs.2.trans_le hqR)
    rw [←heq a s (ha.trans_le hqδ) hs.1 (hs.2.trans_le hqδ)] at h2
    have hh := h1.sub h2
    change HasDerivAt F _ s at hh
    simpa only [sub_self] using hh
  have hDc : DifferentiableOn ℝ F (Set.Ioo 0 q) :=
    fun s hs=>(hdF s hs).differentiableAt.differentiableWithinAt
  have hz : ∀ s∈Set.Ioo 0 q,deriv F s=0 := fun s hs=>(hdF s hs).deriv
  have he : F t=F t₁ :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hDc hz ⟨ht,htq⟩ ⟨ht₁,ht₁q⟩
  rw [H.addAngularConstant_eval]
  change P (a,t)-H.eval a t=c a at he
  exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)

end MolecularGround
