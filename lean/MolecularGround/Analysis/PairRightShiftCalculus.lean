module
public import MolecularGround.Analysis.PairRightShiftGerm
public import MolecularGround.Analysis.PairAdmissibleLocal
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace JointLaurentSection
variable {a₀ : E}

def ofIndex {ι : Type*} [Fintype ι] (α : ι→E→ℝ) (h : ι→E×ℝ→ℂ)
    (n : ι→ℤ) (k : ι→ℕ)
    (hα : ∀ i,ContDiffAt ℝ ∞ (α i) a₀) (hh : ∀ i,AnalyticAt ℝ (h i) (a₀,0)) :
    JointLaurentSection E ℂ a₀ :=
  let e := (Fintype.equivFin ι).symm
  ⟨Fintype.card ι,fun j=>α (e j),fun j=>hα _,fun j=>h (e j),fun j=>hh _,
    fun j=>n (e j),fun j=>k (e j)⟩

lemma evalWithLog_ofIndex {ι : Type*} [Fintype ι] (α : ι→E→ℝ) (h : ι→E×ℝ→ℂ)
    (n : ι→ℤ) (k : ι→ℕ)
    (hα : ∀ i,ContDiffAt ℝ ∞ (α i) a₀) (hh : ∀ i,AnalyticAt ℝ (h i) (a₀,0))
    (a : E) (u l : ℝ) :
    (ofIndex α h n k hα hh).evalWithLog a u l =
      ∑ j,(α j a*(u^n j*l^k j)) • h j (a,u) := by
  unfold evalWithLog ofIndex
  exact ((Fintype.equivFin ι).symm.sum_comp fun j=>(α j a*(u^n j*l^k j)) • h j (a,u))

end JointLaurentSection
end MolecularGround
