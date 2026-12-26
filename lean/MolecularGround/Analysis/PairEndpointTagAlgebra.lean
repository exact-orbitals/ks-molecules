module
public import MolecularGround.Analysis.PairEndpointMatches
public import MolecularGround.Analysis.PairTagForm
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

def outerLog {a₀ : Config m × Config 1} : PairEndpointExpression 𝓐 a₀ := (monomial 0 0 1).sub (monomial 0 1 0)

lemma eval_outerLog {a₀ : Config m × Config 1} (a : 𝓐) (u τ l : ℝ) : (outerLog (a₀:=a₀)).eval a u τ l = (τ-l:ℝ) := by
  simp [outerLog,eval_sub,eval_monomial]

def innerLog {a₀ : Config m × Config 1} (T : ℝ) (hT : 0<T) : PairEndpointExpression 𝓐 a₀ :=
  outerLog.add (analyticFactor (fun p=> (Real.log (T*(1-p.2)):ℂ)) (by
    apply (Complex.ofRealCLM.analyticAt _).comp
    apply analyticAt_log_comp
    · exact analyticAt_const.mul (analyticAt_const.sub analyticAt_snd)
    · simpa using hT))

lemma eval_innerLog {a₀ : Config m × Config 1} (T : ℝ) (hT : 0<T) (a : 𝓐) (u τ l : ℝ) :
    (innerLog (a₀:=a₀) T hT).eval a u τ l = (τ-l+Real.log (T*(1-u)):ℝ) := by
  simp [innerLog,eval_add,eval_outerLog,eval_analyticFactor]

lemma shifted_outerLog {a₀ : Config m × Config 1} {D d : ℝ} (hD : 0<D) (hd : 0<d) (p : 𝓐×ℝ) (τ lam : ℝ) :
    (outerLog (a₀:=a₀)).shifted lam p τ =
      (pairCharacteristicOuterLog D d τ (d/D*(1-p.2)):ℂ) := by
  rw [shifted,eval_outerLog,pairCharacteristicOuterLog]
  rw [show 1-D*(d/D*(1-p.2))/d=p.2 by field_simp;ring]
  push_cast
  ring

lemma shifted_innerLog {a₀ : Config m × Config 1} {D d : ℝ} (hD : 0<D) (hd : 0<d) (p : 𝓐×ℝ) (τ lam : ℝ) :
    (innerLog (a₀:=a₀) (d/D) (div_pos hd hD)).shifted lam p τ =
      (pairCharacteristicInnerLog D d τ (d/D*(1-p.2)):ℂ) := by
  rw [shifted,eval_innerLog,pairCharacteristicInnerLog,pairCharacteristicOuterLog]
  rw [show 1-D*(d/D*(1-p.2))/d=p.2 by field_simp;ring]
  push_cast
  ring

def affine {a₀ : Config m × Config 1} (L : PairEndpointExpression 𝓐 a₀) (f g : 𝓐→ℝ) (hf : ContDiffAt ℝ ∞ f a₀) (hg : ContDiffAt ℝ ∞ g a₀) : PairEndpointExpression 𝓐 a₀ :=
  (angularFactor f hf).sub (L.mul (angularFactor g hg))

lemma eval_affine {a₀ : Config m × Config 1} (L : PairEndpointExpression 𝓐 a₀) (f g : 𝓐→ℝ) (hf : ContDiffAt ℝ ∞ f a₀) (hg : ContDiffAt ℝ ∞ g a₀)
    (a : 𝓐) {u : ℝ} (hu : u≠0) (τ l : ℝ) :
    (affine L f g hf hg).eval a u τ l = (f a:ℂ)-L.eval a u τ l*(g a:ℂ) := by
  simp [affine,eval_sub,eval_mul,hu,eval_angularFactor]

def differentialCorrection {a₀ : Config m × Config 1} {ι : Type*} [Fintype ι] (G : PairEndpointExpression 𝓐 a₀) (D d : ℝ)
    (ha : a₀∈pairNonparallel m) (v : ι→𝓐) (A B : ι→PairEndpointExpression 𝓐 a₀) : PairEndpointExpression 𝓐 a₀ :=
  (sum fun e=> (((G.directionalExpr D d ha (v e)).directionalExpr D d ha (v e)).add
    (((A e).constMul 2).mul (G.directionalExpr D d ha (v e)))).add
    (((B e).add ((A e).mul (A e))).mul G)).constMul (1/2)

lemma eval_differentialCorrection {a₀ : Config m × Config 1} {ι : Type*} [Fintype ι] (G : PairEndpointExpression 𝓐 a₀) (D d : ℝ)
    (ha : a₀∈pairNonparallel m) (v : ι→𝓐) (A B : ι→PairEndpointExpression 𝓐 a₀)
    (a : 𝓐) {u : ℝ} (hu : u≠0) (τ l : ℝ) :
    (differentialCorrection G D d ha v A B).eval a u τ l =
      (1/2:ℂ)*∑ e, (((G.directionalExpr D d ha (v e)).directionalExpr D d ha (v e)).eval a u τ l+
      2*(A e).eval a u τ l*(G.directionalExpr D d ha (v e)).eval a u τ l +
      ((B e).eval a u τ l+(A e).eval a u τ l*(A e).eval a u τ l)*G.eval a u τ l) := by
  simp [differentialCorrection,eval_constMul,eval_sum,eval_add,eval_mul,hu]

end MolecularGround.PairEndpointExpression
