module
public import MolecularGround.Analysis.PairRightShiftCharts
public import MolecularGround.Analysis.PairAdmissibleAlgebra
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact coefficient of λ^k when the free characteristic log is
translated by λ, before any fractional phase multiplier. -/
def pairTauShiftCoeff {A : ℕ} (g : Fin (A+1)→E×ℝ→ℂ) (k : ℕ)
    (p : E×ℝ) (τ : ℝ) : ℂ :=
  ∑ j, (((j.val.choose k:ℝ)*τ^(j.val-k)) : ℝ) • g j p

theorem pairTauShiftCoeff_sum {A : ℕ} (g : Fin (A+1)→E×ℝ→ℂ) (p : E×ℝ) (τ lam : ℝ) :
    ∑ k : Fin (A+1),lam^k.val • pairTauShiftCoeff g k.val p τ =
      ∑ j : Fin (A+1),(τ+lam)^j.val • g j p := by
  simp only [pairTauShiftCoeff,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>lam^k*((j.val.choose k:ℝ)*τ^(j.val-k)))]
  conv_rhs => rw [add_comm τ lam,add_pow]
  have hsub : Finset.range (j.val+1)⊆Finset.range (A+1) :=
    Finset.range_mono j.isLt
  calc
    _ = ∑ k∈Finset.range (j.val+1),lam^k*((j.val.choose k:ℝ)*τ^(j.val-k)) := by
      symm
      refine Finset.sum_subset hsub ?_
      intro k _ hk
      have hlt : j.val<k := by
        by_contra! h
        exact hk (Finset.mem_range.2 (by omega))
      simp [Nat.choose_eq_zero_of_lt hlt]
    _ = _ := Finset.sum_congr rfl fun k _=>by ring

theorem pairTauShiftCoeff_admissible {A : ℕ} {V : Set E} {T : ℝ}
    {g : Fin (A+1)→E×ℝ→ℂ} {q : ℤ}
    (hg : ∀ j,IsPairAdmissibleRatio V T (g j) q) (k : ℕ) :
    IsPairAdmissiblePolynomial V T (pairTauShiftCoeff g k) q := by
  apply IsPairAdmissiblePolynomial.of_fintype
    (n:=fun j : Fin (A+1)=>j.val-k) (g:=fun j p=>(j.val.choose k:ℝ) • g j p)
    (fun j=>(hg j).const_smul _)
  intro a ha t ht τ
  unfold pairTauShiftCoeff
  exact Finset.sum_congr rfl fun j _=>by rw [smul_smul,mul_comm]

lemma pairTauShiftCoeff_zero {A : ℕ} (g : Fin (A+1)→E×ℝ→ℂ) (p : E×ℝ) (τ : ℝ) :
    pairTauShiftCoeff g 0 p τ=∑ j,τ^j.val • g j p := by
  simp [pairTauShiftCoeff]

end MolecularGround
