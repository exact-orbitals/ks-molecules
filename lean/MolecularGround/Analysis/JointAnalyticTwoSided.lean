module
public import MolecularGround.Analysis.JointAnalyticPrimitive
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
open Filter Topology Metric
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Radial derivative of a joint function. -/
def jointRadialDeriv (f : E×ℝ→F) (p : E×ℝ) : F := fderiv ℝ f p (0,1)

lemma jointRadialDeriv_analyticAt {f : E×ℝ→F} {p : E×ℝ}
    (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (jointRadialDeriv f) p := by
  let ev := ContinuousLinearMap.apply ℝ F ((0,1):E×ℝ)
  exact (ev.analyticAt _).comp hf.fderiv

lemma jointRadialDeriv_hasDerivAt {f : E×ℝ→F} {a : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (a,t)) :
    HasDerivAt (fun s=>f (a,s)) (jointRadialDeriv f (a,t)) t := by
  have hpath : HasDerivAt (fun s : ℝ=>(a,s)) (0,1) t :=
    (hasDerivAt_const t a).prodMk (hasDerivAt_id t)
  exact hf.hasFDerivAt.comp_hasDerivAt t hpath

/-- An analytic local primitive on both sides of the center. The
one-sided convergent construction supplies the identity on the positive
half, and the analytic uniqueness theorem extends it across the
whole joint ball. -/
theorem exists_jointAnalyticPrimitive_twoSided (f : E×ℝ→F) (a₀ : E)
    (hf : AnalyticAt ℝ f (a₀,0)) :
    ∃ R>0,∃ P : E×ℝ→F,
      AnalyticOnNhd ℝ P (ball (a₀,0) R) ∧
      (∀ a,P (a,0)=0) ∧
      ∀ a t,‖a-a₀‖<R → |t|<R →
        HasDerivAt (fun s=>P (a,s)) (f (a,t)) t := by
  obtain ⟨R,hR,g,hg,hd⟩ := exists_jointAnalyticPrimitive f a₀ hf
  let P : E×ℝ→F := fun p=>p.2 • g p
  have hP : AnalyticAt ℝ P (a₀,0) :=
    ((ContinuousLinearMap.snd ℝ E ℝ).analyticAt _).smul hg
  obtain ⟨r,hr,hPr⟩ := hP.exists_ball_analyticOnNhd
  obtain ⟨s,hs,hfs⟩ := hf.exists_ball_analyticOnNhd
  let T := min R (min r s)
  have hT : 0<T := lt_min hR (lt_min hr hs)
  let V : Set (E×ℝ) := ball (a₀,0) T
  have hVr : V⊆ball (a₀,0) r := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hVs : V⊆ball (a₀,0) s := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hPV : AnalyticOnNhd ℝ P V := hPr.mono hVr
  have hfV : AnalyticOnNhd ℝ f V := hfs.mono hVs
  have hD : AnalyticOnNhd ℝ (jointRadialDeriv P) V := fun p hp=>jointRadialDeriv_analyticAt (hPV p hp)
  have hmem (a : E) (t : ℝ) (ha : ‖a-a₀‖<T) (ht : |t|<T) : (a,t)∈V := by
    change dist ((a,t):E×ℝ) (a₀,0)<T
    rw [dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt ha ht
  have hpos : (a₀,T/2)∈V := hmem a₀ _ (by simpa using hT)
    (by rw [abs_of_nonneg (by positivity)]; exact half_lt_self hT)
  have hloc : jointRadialDeriv P =ᶠ[𝓝 (a₀,T/2)] f := by
    have h1 : ∀ᶠ p : E×ℝ in 𝓝 (a₀,T/2),p∈V := isOpen_ball.mem_nhds hpos
    have h2 : ∀ᶠ p : E×ℝ in 𝓝 (a₀,T/2),0<p.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds (show 0<T/2 by positivity))
    filter_upwards [h1,h2] with p hp hpos'
    have hdist : ‖p.1-a₀‖<T ∧ |p.2|<T := by
      change dist p (a₀,0)<T at hp
      rw [dist_eq_norm,show p-(a₀,0)=(p.1-a₀,p.2) by ext <;> simp,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hp
      exact hp
    have hValues := hd p.1 p.2 (hdist.1.trans_le (min_le_left _ _)) hpos'
      ((abs_of_pos hpos' ▸ hdist.2).trans_le (min_le_left _ _))
    have hf' := jointRadialDeriv_hasDerivAt (hPV p hp).differentiableAt
    exact hf'.unique hValues
  have heq : Set.EqOn (jointRadialDeriv P) f V :=
    hD.eqOn_of_preconnected_of_eventuallyEq hfV (convex_ball _ _).isPreconnected hpos hloc
  refine ⟨T,hT,P,hPV,fun a=>by simp [P],fun a t ha ht=>?_⟩
  have h := jointRadialDeriv_hasDerivAt (hPV (a,t) (hmem a t ha ht)).differentiableAt
  rw [heq (hmem a t ha ht)] at h
  exact h
end MolecularGround
