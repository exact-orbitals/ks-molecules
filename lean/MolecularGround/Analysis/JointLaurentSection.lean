module
public import MolecularGround.Analysis.JointLaurentEndpoint
public import Mathlib.Analysis.Calculus.ContDiff.Basic
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A finite Laurent-log germ with angular-only smooth factors and
joint analytic coefficient functions. Keeping the smooth factors
separate avoids demanding analyticity of the free angular data. -/
structure JointLaurentSection (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a₀ : E) where
  size : ℕ
  angular : Fin size→E→ℝ
  angular_smooth : ∀ i,ContDiffAt ℝ ∞ (angular i) a₀
  analytic : Fin size→(E×ℝ)→F
  analytic_at : ∀ i, AnalyticAt ℝ (analytic i) (a₀,0)
  power : Fin size→ℤ
  logPower : Fin size→ℕ

namespace JointLaurentSection
variable {a₀ : E}
def eval (G : JointLaurentSection E F a₀) (a : E) (t : ℝ) : F :=
  ∑ i : Fin G.size,
    (G.angular i a*(t^G.power i*Real.log t^G.logPower i)) • G.analytic i (a,t)

/-- Choose one positive radius for a finite family. -/
lemma finite_common_radius {ι : Type*} [Fintype ι] (r : ι→ℝ) (hr : ∀ i,0<r i) :
    ∃ R>0,∀ i,R≤r i := by
  classical
  have h (s : Finset ι) : ∃ R>0,∀ i∈s,R≤r i := by
    induction s using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | insert i s hi ih=>
      obtain ⟨R,hR,h⟩ := ih
      refine ⟨min R (r i),lt_min hR (hr i),fun k hk=>?_⟩
      rw [Finset.mem_insert] at hk
      rcases hk with rfl|hk
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h k hk)
  obtain ⟨R,hR,h⟩ := h Finset.univ
  exact ⟨R,hR,fun i=>h i (by simp)⟩

/-- Local primitive for the complete finite smooth-times-analytic
Laurent-log section. Extra logarithmic powers occur precisely through
the existing scalar resonance formula; no angular regularity is lost. -/
theorem exists_primitive (G : JointLaurentSection E F a₀) :
    ∃ R>0,∃ g : (i : Fin G.size)→ℕ→E×ℝ→F,
      (∀ i k,AnalyticAt ℝ (g i k) (a₀,0)) ∧
      ∀ a t,‖a-a₀‖<R → 0<t → t<R →
        HasDerivAt
          (fun s=>∑ i : Fin G.size, G.angular i a •
            (s^(G.power i+1) • ∑ k∈Finset.range (G.logPower i+2),
              Real.log s^k • g i k (a,s))) (G.eval a t) t := by
  choose r hr g hg hd using fun i : Fin G.size =>
    exists_jointLaurentEndpoint_primitive (G.analytic i) a₀ (G.analytic_at i) (G.power i) (G.logPower i)
  obtain ⟨R,hR,hRr⟩ := finite_common_radius r hr
  refine ⟨R,hR,g,hg,fun a t ha ht ht' =>?_⟩
  have hh (i : Fin G.size) := (hd i a t (ha.trans_le (hRr i)) ht (ht'.trans_le (hRr i))).const_smul (G.angular i a)
  have h := HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin G.size))) (fun i _=>hh i)
  simpa only [eval,Pi.smul_apply,smul_smul] using h
end JointLaurentSection
end MolecularGround
