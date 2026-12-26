module
public import MolecularGround.Analysis.PairEndpointTag
public import MolecularGround.Analysis.PairEndpointExpressionZero
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

def freeze (G : PairEndpointExpression E a₀) : PairEndpointExpression ℝ (0:ℝ) :=
  ofIndex (ι:=Fin G.size) (fun j _=>G.angular j a₀) (fun j p=>G.analytic j (a₀,p.2))
    G.power G.logPower G.tauPower (fun _=>contDiffAt_const)
    (fun j=>(G.analytic_at j).comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl)

lemma eval_freeze (G : PairEndpointExpression E a₀) (x u τ l : ℝ) :
    G.freeze.eval x u τ l=G.eval a₀ u τ l := by
  rw [freeze,eval_ofIndex]
  rfl

/-- Vanishing at a single fixed direction suffices for simultaneous
log translation at that direction. In particular no angular
extension of the physical unit-direction weak equation is assumed. -/
theorem zero_fixed_direction (G : PairEndpointExpression E a₀)
    (hz : ∃ R>0,∀ u,0<u → u<R → ∀ τ,G.eval a₀ u τ (Real.log u)=0) :
    ∃ R>0,∀ u,0<u → u<R → ∀ τ l,G.eval a₀ u τ l=0 := by
  obtain ⟨R,hR,h⟩ := hz
  obtain ⟨S,hS,he⟩ := G.freeze.zero_both_logs ⟨R,hR,fun a u _ hu hur τ=>by
    rw [eval_freeze]; exact h u hu hur τ⟩
  refine ⟨S,hS,fun u hu huS τ l=>?_⟩
  rw [←G.eval_freeze 0]
  exact he 0 u (by simpa using hS) hu huS τ l

end MolecularGround.PairEndpointExpression
