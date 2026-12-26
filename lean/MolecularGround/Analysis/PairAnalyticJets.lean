module
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import MolecularGround.Analysis.PairCrossJointAnalytic
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative in a fixed real direction. Directional words allow
separate angular and ratio jets without imposing analytic dependence
on the original angular coefficient data. -/
def directionalDerivative (v : E) (f : E→ℝ) (x : E) : ℝ :=
  fderiv ℝ f x v

def directionalWord : List E → (E→ℝ) → E→ℝ
  | [], f => f
  | v::w, f => directionalDerivative v (directionalWord w f)

lemma analyticAt_directionalDerivative {f : E→ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (v : E) :
    AnalyticAt ℝ (directionalDerivative v f) x := by
  let T : (E→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact (T.analyticAt _).comp hf.fderiv

lemma analyticAt_directionalWord {f : E→ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (w : List E) :
    AnalyticAt ℝ (directionalWord w f) x := by
  induction w with
  | nil=>exact hf
  | cons v w ih=>exact analyticAt_directionalDerivative ih v

lemma directionalDerivative_comm {f : E→ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (v w : E) :
    directionalDerivative v (directionalDerivative w f) x =
      directionalDerivative w (directionalDerivative v f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := hf.fderiv.differentiableAt
  have h (v w : E) : directionalDerivative v (directionalDerivative w f) x =
      fderiv ℝ (fderiv ℝ f) x v w := by
    unfold directionalDerivative
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h,h]
  exact (hf.contDiffAt (n:=2) |>.isSymmSndFDerivAt (by simp)) _ _

lemma directionalWord_congrOn {f g : E→ℝ} {U : Set E}
    (hU : IsOpen U) (h : Set.EqOn f g U) (w : List E) :
    Set.EqOn (directionalWord w f) (directionalWord w g) U := by
  induction w with
  | nil=> exact h
  | cons v w ih=>
    intro x hx
    have he : directionalWord w f =ᶠ[𝓝 x] directionalWord w g := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    simp only [directionalWord,directionalDerivative,he.fderiv_eq]

/-- Fixed angular and radial directions commute on any analytic patch.
The result concerns derivatives, not formal symbols. -/
lemma directionalWord_commute {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x)
    (w : List E) (v : E) :
    Set.EqOn (directionalWord w (directionalDerivative v f))
      (directionalDerivative v (directionalWord w f)) U := by
  induction w with
  | nil=>intro x hx; rfl
  | cons a w ih=>
    intro x hx
    have he := directionalWord_congrOn hU ih [a] hx
    change directionalDerivative a (directionalWord w (directionalDerivative v f)) x =
      directionalDerivative a (directionalDerivative v (directionalWord w f)) x at he
    change _=directionalDerivative v (directionalDerivative a (directionalWord w f)) x
    exact he.trans (directionalDerivative_comm (analyticAt_directionalWord (hf x hx) w) a v)

/-- Any fixed derivative jet of an analytic potential, restricted to a
line in its radius variable, has a convergent power series. -/
lemma analyticAt_directionalWord_line {f : E→ℝ} {x v : E}
    (hf : AnalyticAt ℝ f x) (w : List E) :
    AnalyticAt ℝ (fun t : ℝ=>directionalWord w f (x+t•v)) 0 := by
  have hpath : AnalyticAt ℝ (fun t : ℝ=>x+t•v) 0 :=
    analyticAt_const.add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).analyticAt _)
  have hword : AnalyticAt ℝ (directionalWord w f) (x+(0:ℝ)•v) := by simpa using analyticAt_directionalWord hf w
  exact AnalyticAt.comp (f:=fun t : ℝ=>x+t•v) (g:=directionalWord w f) (x:=0) hword hpath

end MolecularGround
