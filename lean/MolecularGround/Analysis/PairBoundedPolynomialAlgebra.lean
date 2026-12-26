module
public import MolecularGround.Analysis.PairRightLogBoundAlgebra
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} {T : ℝ}
namespace IsPairBoundedAdmissiblePolynomial
variable {f g : E×ℝ→ℝ→F} {q r : ℤ}

/-- Build a bounded τ polynomial from any finite indexing set. -/
lemma of_fintype {ι : Type*} [Fintype ι] {n : ι→ℕ} {g : ι→E×ℝ→F} {M : ℕ}
    (hg : ∀ i,IsPairAdmissibleRatio V T (g i) q ∧ HasRightLogBound V T (g i) M)
    (hf : ∀ a∈V,∀ t∈Ioo 0 T,∀ τ : ℝ,f (a,t) τ=∑ i,τ^n i • g i (a,t)) :
    IsPairBoundedAdmissiblePolynomial V T f q := by
  let e (i : ι) : Fin (Finset.univ.sup n+1) :=
    ⟨n i,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  classical
  refine ⟨_,M,fun j p=>∑ i : {i // e i=j},g i p,
    fun j=>⟨IsPairAdmissibleRatio.sum fun i=>(hg i).1,HasRightLogBound.sum fun i=>(hg i).2⟩,
    fun a ha t ht τ=>?_⟩
  rw [hf a ha t ht,←Fintype.sum_fiberwise e]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [show n i=j from congrArg Fin.val i.2]

lemma sum {ι : Type*} [Fintype ι] {f : ι→E×ℝ→ℝ→F}
    (hf : ∀ j,IsPairBoundedAdmissiblePolynomial V T (f j) q) :
    IsPairBoundedAdmissiblePolynomial V T (fun p τ=>∑ j,f j p τ) q := by
  choose K M g hg he using hf
  let L := Finset.univ.sup M
  refine of_fintype (ι:=Σ i,Fin (K i+1)) (n:=fun j=>j.2) (g:=fun j=>g j.1 j.2)
    (M:=L) (fun j=>⟨(hg _ _).1,(hg _ _).2.mono (Finset.le_sup (Finset.mem_univ j.1))⟩)
    fun a ha t ht τ=>?_ 
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _=>he i a ha t ht τ

end IsPairBoundedAdmissiblePolynomial
end MolecularGround
