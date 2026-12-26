module
public import MolecularGround.Analysis.PairAdmissibleSection
public import MolecularGround.Analysis.JointAnalyticIntegralLocal
open Filter Topology Metric MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Interior finite smooth-analytic section has a jointly
continuous representative. -/
lemma IsSmoothAnalyticSectionAt.continuousAt {f : E×ℝ→F} {a : E} {t : ℝ}
    (hf : IsSmoothAnalyticSectionAt f a t) : ContinuousAt f (a,t) := by
  obtain ⟨N,α,g,hα,hg,he⟩ := hf
  apply ContinuousAt.congr _ he.symm
  have hs {ι : Type} [DecidableEq ι] (s : Finset ι) (h : ι→E×ℝ→F)
      (hc : ∀ j∈s,ContinuousAt (h j) (a,t)) : ContinuousAt (fun p=>∑ j∈s,h j p) (a,t) := by
    induction s using Finset.induction_on with
    | empty => simp; exact continuousAt_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hc j (Finset.mem_insert_self _ _)).add (ih fun k hk=>hc k (Finset.mem_insert_of_mem hk))
  exact hs _ _ fun j _=>((hα j).continuousAt.comp continuous_fst.continuousAt).smul (hg j).continuousAt

/-- The integral across an ordinary point of the ratio. The integration constant is a smooth function
of the parameters. -/
theorem IsSmoothAnalyticSectionAt.local_integral {f : E×ℝ→F} {a₀ : E} {b : ℝ}
    (hf : IsSmoothAnalyticSectionAt f a₀ b) :
    ∃ R>0,∃ N : ℕ,∃ α : Fin N→E→ℝ,∃ g : Fin N→(E×ℝ)→F,
      (∀ j,ContDiffAt ℝ ∞ (α j) a₀) ∧
      (∀ j,AnalyticOnNhd ℝ (g j) (ball (a₀,b) R)) ∧
      ∀ a t,‖a-a₀‖<R → |t-b|<R →
        (∫ s in b..t,f (a,s))=∑ j,α j a • g j (a,t) := by
  obtain ⟨N,α,h,hα,hh,he⟩ := hf
  obtain ⟨δ,hδ,heδ⟩ := Metric.mem_nhds_iff.1 he
  choose r hr g hg hgi using fun j : Fin N=>exists_jointAnalyticIntegral_local (h j) a₀ b (hh j)
  choose s hs hhs using fun j : Fin N=>(hh j).exists_ball_analyticOnNhd
  obtain ⟨S,hS,hSr⟩ := JointLaurentSection.finite_common_radius (fun j=>min (r j) (s j))
    (fun j=>lt_min (hr j) (hs j))
  let R := min δ S
  have hR : 0<R := lt_min hδ hS
  have hr' (j : Fin N) : R≤r j := (min_le_right _ _).trans ((hSr j).trans (min_le_left _ _))
  have hs' (j : Fin N) : R ≤ s j := (min_le_right _ _).trans ((hSr j).trans (min_le_right _ _))
  refine ⟨R,hR,N,α,g,hα,fun j=>(hg j).mono (ball_subset_ball (hr' j)),fun a t ha ht=>?_⟩
  have hsub (v : ℝ) (hv : v∈Set.uIcc b t) : |v-b|<R := by
    change min b t ≤ v ∧ v ≤ max b t at hv
    rw [abs_lt] at ht ⊢
    constructor
    · have h1 : b-R < min b t := lt_min (by linarith) (by linarith [ht.1])
      linarith [h1.trans_le hv.1]
    · have h2 : max b t < b+R := max_lt (by linarith) (by linarith [ht.2])
      linarith [hv.2.trans_lt h2]
  have hmem (v : ℝ) (hv : v∈Set.uIcc b t) {q : ℝ} (hq : R≤q) :
      (a,v)∈ball (a₀,b) q := by
    rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,Prod.norm_def,Real.norm_eq_abs]
    exact (max_lt ha (hsub v hv)).trans_le hq
  have heq : Set.EqOn (fun v=>f (a,v)) (fun v=>∑ j,α j a • h j (a,v)) (Set.uIcc b t) :=
    fun v hv=>heδ (hmem v hv (min_le_left _ _))
  have hInt (j : Fin N) : IntervalIntegrable (fun v=>h j (a,v)) volume b t := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    exact ((hhs j (a,v) (hmem v hv (hs' j))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  rw [intervalIntegral.integral_congr heq,intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_smul,←hgi j a t (ha.trans_le (hr' j)) (ht.trans_le (hr' j))]
  · intro j _
    exact (hInt j).smul _

end MolecularGround
