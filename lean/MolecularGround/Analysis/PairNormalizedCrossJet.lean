module
public import MolecularGround.Analysis.PairCrossJetAngle
open Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Normalizing a nonzero Euclidean vector is analytic on its natural
domain. This is essential since the projected recurrence was derived
at unit directions and is differentiated on an open cone. -/
lemma analyticAt_invNorm_euclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (hx : x≠0) :
    AnalyticAt ℝ (fun y : EuclideanSpace ℝ ι=>‖y‖⁻¹) x := by
  let q (y : EuclideanSpace ℝ ι) := ∑ i, (y i)^2
  have hq (y : EuclideanSpace ℝ ι) : q y=‖y‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold q
    exact Finset.sum_congr rfl fun i _=>by rw [Real.norm_eq_abs,sq_abs]
  have hqpos : 0<q x := by rw [hq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hx)
  have ha : AnalyticAt ℝ q x := by
    unfold q
    convert (Finset.analyticAt_sum Finset.univ fun i _=>((EuclideanSpace.proj i : EuclideanSpace ℝ ι→L[ℝ]ℝ).analyticAt x).pow 2) using 1
    funext y
    simp
  have hlog : AnalyticAt ℝ (fun y=>Real.log (q y)) x :=
    ((analyticAt_id : AnalyticAt ℝ (fun t : ℝ=>t) (q x)).log hqpos).comp ha
  have hexp := (hlog.mul (analyticAt_const (v:=(-1/2:ℝ)))).rexp
  apply hexp.congr
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hqpos)] with y hy
  have hn : 0<‖y‖ := by
    rw [hq] at hy
    exact lt_of_le_of_ne (norm_nonneg _) (fun he=>by rw [←he,zero_pow (by decide)] at hy; exact (lt_irrefl _ hy))
  change Real.exp (Real.log (q y)*(-1/2))=‖y‖⁻¹
  rw [hq,Real.log_pow]
  push_cast
  rw [show 2*Real.log ‖y‖*(-1/2:ℝ)= -Real.log ‖y‖ by ring,Real.exp_neg,Real.exp_log hn]

def pairUnit {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ‖x‖⁻¹ • x

lemma pairUnit_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (hx : x≠0) :
    ‖pairUnit x‖=1 := by
  rw [pairUnit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma pairUnit_eq_self {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (hx : ‖x‖=1) :
    pairUnit x=x := by simp [pairUnit,hx]

lemma pairUnit_analyticAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (hx : x≠0) :
    AnalyticAt ℝ pairUnit x :=
  (analyticAt_invNorm_euclidean x hx).smul analyticAt_id

/-- Exact normalized cross interaction; it is the real analytic
composition of the physical joint cross kernel with unit directions. -/
def pairCrossNormalizedJoint {m : ℕ} (a : (Config m×Config 1)×ℝ) : ℝ :=
  pairCrossJoint ((pairUnit a.1.1,pairUnit a.1.2),a.2)

def pairCrossNormalizedDomain (m : ℕ) : Set ((Config m×Config 1)×ℝ) :=
  {a | a.1.1≠0 ∧ a.1.2≠0 ∧ ((pairUnit a.1.1,pairUnit a.1.2),a.2)∈pairCrossNoncollision m}

lemma pairCrossNormalizedMap_analyticAt {m : ℕ} (a : (Config m×Config 1)×ℝ)
    (hx : a.1.1≠0) (hu : a.1.2≠0) :
    AnalyticAt ℝ (fun b : (Config m×Config 1)×ℝ=>((pairUnit b.1.1,pairUnit b.1.2),b.2)) a := by
  let L₁ := (ContinuousLinearMap.fst ℝ (Config m) (Config 1)).comp
    (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ)
  let L₂ := (ContinuousLinearMap.snd ℝ (Config m) (Config 1)).comp
    (ContinuousLinearMap.fst ℝ (Config m×Config 1) ℝ)
  have h₁ : AnalyticAt ℝ (fun b : (Config m×Config 1)×ℝ=>pairUnit b.1.1) a :=
    AnalyticAt.comp (f:=L₁) (g:=pairUnit) (pairUnit_analyticAt a.1.1 hx) (L₁.analyticAt a)
  have h₂ : AnalyticAt ℝ (fun b : (Config m×Config 1)×ℝ=>pairUnit b.1.2) a :=
    AnalyticAt.comp (f:=L₂) (g:=pairUnit) (pairUnit_analyticAt a.1.2 hu) (L₂.analyticAt a)
  have ht := (ContinuousLinearMap.snd ℝ (Config m×Config 1) ℝ).analyticAt a
  exact (h₁.prod h₂).prod ht

lemma pairCrossNormalizedDomain_open (m : ℕ) : IsOpen (pairCrossNormalizedDomain m) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hc := (pairCrossNormalizedMap_analyticAt a ha.1 ha.2.1).continuousAt
  have hnear := hc.eventually ((pairCrossNoncollision_open m).mem_nhds ha.2.2)
  have hx : ∀ᶠ b : (Config m×Config 1)×ℝ in 𝓝 a,b.1.1≠0 :=
    (continuous_fst.comp continuous_fst).continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds ha.1)
  have hu : ∀ᶠ b : (Config m×Config 1)×ℝ in 𝓝 a,b.1.2≠0 :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually (isClosed_singleton.isOpen_compl.mem_nhds ha.2.1)
  filter_upwards [hx,hu,hnear] with b hb hu hc using ⟨hb,hu,hc⟩

lemma pairCrossNormalizedJoint_analyticAt {m : ℕ} {a : (Config m×Config 1)×ℝ}
    (ha : a∈pairCrossNormalizedDomain m) :
    AnalyticAt ℝ pairCrossNormalizedJoint a :=
  AnalyticAt.comp (f:=fun b : (Config m×Config 1)×ℝ=>((pairUnit b.1.1,pairUnit b.1.2),b.2)) (g:=pairCrossJoint) (pairCrossJoint_analyticAt ha.2.2) (pairCrossNormalizedMap_analyticAt a ha.1 ha.2.1)

end MolecularGround
