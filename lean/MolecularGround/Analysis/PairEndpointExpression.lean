module
public import MolecularGround.Analysis.PairRightShiftCoherence
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One finite endpoint expression, with independent outer
characteristic logarithm and endpoint logarithm. -/
structure PairEndpointExpression (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a₀ : E) extends JointLaurentSection E ℂ a₀ where
  tauPower : Fin size→ℕ

namespace PairEndpointExpression
variable {a₀ : E}

def eval (G : PairEndpointExpression E a₀) (a : E) (u τ l : ℝ) : ℂ :=
  ∑ j : Fin G.size,(G.angular j a*(u^G.power j*l^G.logPower j*τ^G.tauPower j)) • G.analytic j (a,u)

def ofIndex {ι : Type*} [Fintype ι] (α : ι→E→ℝ) (h : ι→E×ℝ→ℂ)
    (n : ι→ℤ) (k p : ι→ℕ)
    (hα : ∀ i,ContDiffAt ℝ ∞ (α i) a₀) (hh : ∀ i,AnalyticAt ℝ (h i) (a₀,0)) :
    PairEndpointExpression E a₀ :=
  let e := (Fintype.equivFin ι).symm
  ⟨JointLaurentSection.ofIndex α h n k hα hh,fun j=>p (e j)⟩

lemma eval_ofIndex {ι : Type*} [Fintype ι] (α : ι→E→ℝ) (h : ι→E×ℝ→ℂ)
    (n : ι→ℤ) (k p : ι→ℕ)
    (hα : ∀ i,ContDiffAt ℝ ∞ (α i) a₀) (hh : ∀ i,AnalyticAt ℝ (h i) (a₀,0))
    (a : E) (u τ l : ℝ) :
    (ofIndex α h n k p hα hh).eval a u τ l =
      ∑ j,(α j a*(u^n j*l^k j*τ^p j)) • h j (a,u) := by
  unfold eval ofIndex JointLaurentSection.ofIndex
  exact ((Fintype.equivFin ι).symm.sum_comp fun j=>(α j a*(u^n j*l^k j*τ^p j)) • h j (a,u))

/-- Convert a finite family of characteristic-log coefficients to
one finite expression. -/
def ofChart {A : ℕ} (G : Fin (A+1)→JointLaurentSection E ℂ a₀) :
    PairEndpointExpression E a₀ :=
  ofIndex (ι:=Σ j,Fin (G j).size) (fun j=>(G j.1).angular j.2)
    (fun j=>(G j.1).analytic j.2) (fun j=>(G j.1).power j.2)
    (fun j=>(G j.1).logPower j.2) (fun j=>j.1.val)
    (fun j=>(G j.1).angular_smooth j.2) (fun j=>(G j.1).analytic_at j.2)

lemma eval_ofChart {A : ℕ} (G : Fin (A+1)→JointLaurentSection E ℂ a₀)
    (a : E) (u τ l : ℝ) :
    (ofChart G).eval a u τ l=∑ j,τ^j.val • (G j).evalWithLog a u l := by
  rw [ofChart,eval_ofIndex,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [JointLaurentSection.evalWithLog,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _=>by rw [smul_smul]; ring_nf

/-- Freeze the free characteristic log and use the ordinary Laurent
germ machinery for the independent endpoint log. -/
def fixedTau (G : PairEndpointExpression E a₀) (τ : ℝ) :
    JointLaurentSection E ℂ a₀ :=
  ⟨G.size,G.angular,G.angular_smooth,fun j p=>τ^G.tauPower j • G.analytic j p,
    fun j=>(show AnalyticAt ℝ (fun _ : E×ℝ=>τ^G.tauPower j) (a₀,0) from analyticAt_const).smul
      (G.analytic_at j),G.power,G.logPower⟩

lemma eval_fixedTau (G : PairEndpointExpression E a₀) (a : E) (u τ l : ℝ) :
    (G.fixedTau τ).evalWithLog a u l=G.eval a u τ l := by
  simp only [JointLaurentSection.evalWithLog,fixedTau,eval]
  exact Finset.sum_congr rfl fun j _=>by rw [smul_smul,mul_assoc]

/-- The exact normalized simultaneous shift. -/
def shifted (G : PairEndpointExpression E a₀) (lam : ℝ) (p : E×ℝ) (τ : ℝ) : ℂ :=
    G.eval p.1 p.2 (τ+lam) (Real.log p.2+lam)

lemma shifted_ofChart {A : ℕ} (G : Fin (A+1)→JointLaurentSection E ℂ a₀)
    (a : E) (u τ lam : ℝ) : (ofChart G).shifted lam (a,u) τ=twoLogShift G a u τ lam := by
  exact eval_ofChart G a u (τ+lam) (Real.log u+lam)

/-- Equality of the branch of two finite expressions preserves
the independent logs for each angle and every finite log value. -/
theorem zero_independent (G : PairEndpointExpression E a₀)
    (he : ∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ τ,G.eval a u τ (Real.log u)=0) :
    ∀ τ : ℝ,∃ R>0,∀ a u,‖a-a₀‖<R → 0<u → u<R → ∀ l,G.eval a u τ l=0 := by
  intro τ
  obtain ⟨R,hR,h⟩ := he
  have hz : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),(G.fixedTau τ).eval p.1 p.2=0 := by
    have hb : ∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a₀,0),p∈ball (a₀,0) R :=
      nhdsWithin_le_nhds (ball_mem_nhds _ hR)
    filter_upwards [hb,self_mem_nhdsWithin] with p hp hp0
    have hp' : max ‖p.1-a₀‖ |p.2|<R := by
      rw [mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs] at hp
      exact hp
    have hu := (max_lt_iff.1 hp').2
    rw [abs_of_pos hp0] at hu
    change (G.fixedTau τ).evalWithLog p.1 p.2 (Real.log p.2)=0
    rw [eval_fixedTau]
    exact h p.1 p.2 (max_lt_iff.1 hp').1 hp0 hu τ
  obtain ⟨r,hr,hz⟩ := (G.fixedTau τ).zero_shift hz
  exact ⟨r,hr,fun a u ha hu hur l=>by rw [←eval_fixedTau]; exact hz a u ha hu hur l⟩

end PairEndpointExpression
end MolecularGround
