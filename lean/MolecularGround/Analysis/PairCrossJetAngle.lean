module
public import MolecularGround.Analysis.PairCrossJet
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma radialTaylorCoeff_analyticAt {f : E→ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x) {x : E} (hx : x∈U)
    (v : E) (n : ℕ) :
    AnalyticAt ℝ (radialTaylorCoeff v f n) x := by
  have ha : AnalyticAt ℝ (fun y=>(n.factorial:ℝ)⁻¹*directionalWord (List.replicate n v) f y) x :=
    analyticAt_const.mul (analyticAt_directionalWord (hf x hx) (List.replicate n v))
  apply ha.congr
  filter_upwards [hU.mem_nhds hx] with y hy
  unfold radialTaylorCoeff
  have he := iteratedDeriv_line_eq_directionalWord hU hf y v n 0 (by simpa using hy)
  rw [he,zero_smul,add_zero,div_eq_mul_inv,mul_comm]

lemma directionalDerivative_comp_clm {f : F→ℝ} (L : E→L[ℝ]F) (v : E) {x : E}
    (hf : DifferentiableAt ℝ f (L x)) :
    directionalDerivative v (fun y=>f (L y)) x = directionalDerivative (L v) f (L x) := by
  unfold directionalDerivative
  have h := hf.hasFDerivAt.comp x L.hasFDerivAt
  change fderiv ℝ (f ∘ L) x v=_
  rw [h.fderiv]
  rfl

/-- Pulling back a derivative word through a linear embedding pulls back
the directions themselves, on an analytic patch. -/
lemma directionalWord_comp_clm {f : F→ℝ} {U : Set F}
    (hU : IsOpen U) (hf : ∀ x∈U,AnalyticAt ℝ f x)
    (L : E→L[ℝ]F) (w : List E) :
    Set.EqOn (directionalWord w (fun y=>f (L y)))
      (fun y=>directionalWord (w.map L) f (L y)) (L ⁻¹' U) := by
  induction w with
  | nil=>intro x hx; rfl
  | cons v w ih=>
    intro x hx
    have he := directionalWord_congrOn (hU.preimage L.continuous) ih [v] hx
    change directionalDerivative v (directionalWord w (fun y=>f (L y))) x =
      directionalDerivative v (fun y=>directionalWord (w.map L) f (L y)) x at he
    rw [directionalWord,List.map_cons,directionalWord,he,directionalDerivative_comp_clm L v
      (analyticAt_directionalWord (hf (L x) hx) (w.map L)).differentiableAt]

def pairAngleEmbed (m : ℕ) : (Config m×Config 1)→L[ℝ]((Config m×Config 1)×ℝ) :=
  (ContinuousLinearMap.id ℝ _).prod 0

lemma pairAngleEmbed_apply (m : ℕ) (a : Config m×Config 1) :
    pairAngleEmbed m a=(a,0) := rfl

end MolecularGround
