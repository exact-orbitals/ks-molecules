module
public import MolecularGround.Analysis.PairEndpointExpression
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a₀ : E}

def sum {ι : Type*} [Fintype ι] (G : ι→PairEndpointExpression E a₀) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Σ i,Fin (G i).size) (fun j=>(G j.1).angular j.2)
    (fun j=>(G j.1).analytic j.2) (fun j=>(G j.1).power j.2)
    (fun j=>(G j.1).logPower j.2) (fun j=>(G j.1).tauPower j.2)
    (fun j=>(G j.1).angular_smooth j.2) (fun j=>(G j.1).analytic_at j.2)

lemma eval_sum {ι : Type*} [Fintype ι] (G : ι→PairEndpointExpression E a₀)
    (a : E) (u τ l : ℝ) : (sum G).eval a u τ l=∑ j,(G j).eval a u τ l := by
  rw [sum,eval_ofIndex,Fintype.sum_sigma]
  rfl

def constMul (G : PairEndpointExpression E a₀) (c : ℂ) :
    PairEndpointExpression E a₀ :=
  ⟨G.toJointLaurentSection.constMulSection c,G.tauPower⟩

lemma eval_constMul (G : PairEndpointExpression E a₀) (c : ℂ) (a : E) (u τ l : ℝ) :
    (G.constMul c).eval a u τ l=c*G.eval a u τ l := by
  simp only [eval,constMul,JointLaurentSection.constMulSection,Finset.mul_sum,Complex.real_smul]
  exact Finset.sum_congr rfl fun _ _=>by ring

def mul (G H : PairEndpointExpression E a₀) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Fin G.size × Fin H.size)
    (fun j a=>G.angular j.1 a*H.angular j.2 a)
    (fun j p=>G.analytic j.1 p*H.analytic j.2 p)
    (fun j=>G.power j.1+H.power j.2)
    (fun j=>G.logPower j.1+H.logPower j.2)
    (fun j=>G.tauPower j.1+H.tauPower j.2)
    (fun j=>(G.angular_smooth j.1).mul (H.angular_smooth j.2))
    (fun j=>(G.analytic_at j.1).mul (H.analytic_at j.2))

lemma eval_mul (G H : PairEndpointExpression E a₀) (a : E) {u : ℝ} (hu : u≠0) (τ l : ℝ) :
    (G.mul H).eval a u τ l=G.eval a u τ l*H.eval a u τ l := by
  rw [mul,eval_ofIndex,Fintype.sum_prod_type,eval,eval,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by simp only [zpow_add₀ hu,pow_add,Complex.real_smul,Complex.ofReal_mul]; ring

/-- Smooth real angular factor times a jointly analytic complex
function and independent monomials. -/
def term (α : E→ℝ) (h : E×ℝ→ℂ) (n : ℤ) (k p : ℕ)
    (hα : ContDiffAt ℝ ∞ α a₀) (hh : AnalyticAt ℝ h (a₀,0)) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Unit) (fun _=>α) (fun _=>h) (fun _=>n) (fun _=>k) (fun _=>p)
    (fun _=>hα) (fun _=>hh)

lemma eval_term (α : E→ℝ) (h : E×ℝ→ℂ) (n : ℤ) (k p : ℕ)
    (hα : ContDiffAt ℝ ∞ α a₀) (hh : AnalyticAt ℝ h (a₀,0)) (a : E) (u τ l : ℝ) :
    (term α h n k p hα hh).eval a u τ l=(α a*(u^n*l^k*τ^p)) • h (a,u) := by
  rw [term,eval_ofIndex]
  simp

def angularFactor (f : E→ℝ) (hf : ContDiffAt ℝ ∞ f a₀) : PairEndpointExpression E a₀ :=
  term f (fun _=>1) 0 0 0 hf analyticAt_const

lemma eval_angularFactor (f : E→ℝ) (hf : ContDiffAt ℝ ∞ f a₀) (a : E) (u τ l : ℝ) :
    (angularFactor f hf).eval a u τ l=(f a:ℂ) := by
  rw [angularFactor,eval_term]
  simp [Complex.real_smul]

def analyticFactor (f : E×ℝ→ℂ) (hf : AnalyticAt ℝ f (a₀,0)) : PairEndpointExpression E a₀ :=
  term (fun _=>1) f 0 0 0 contDiffAt_const hf

lemma eval_analyticFactor (f : E×ℝ→ℂ) (hf : AnalyticAt ℝ f (a₀,0)) (a : E) (u τ l : ℝ) :
    (analyticFactor f hf).eval a u τ l=f (a,u) := by
  rw [analyticFactor,eval_term]
  simp

def monomial (n : ℤ) (k p : ℕ) : PairEndpointExpression E a₀ :=
  term (fun _=>1) (fun _=>1) n k p contDiffAt_const analyticAt_const

lemma eval_monomial (n : ℤ) (k p : ℕ) (a : E) (u τ l : ℝ) :
    (monomial (a₀:=a₀) n k p).eval a u τ l=((u^n*l^k*τ^p:ℝ):ℂ) := by
  rw [monomial,eval_term]
  simp [Complex.real_smul]

end PairEndpointExpression
end MolecularGround
