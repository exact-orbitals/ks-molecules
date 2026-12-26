module
public import MolecularGround.Analysis.PairSystemIndices
public import MolecularGround.Analysis.ConeWeakestRate
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

lemma space_memLp (A : PairConeInitial mol D L C) (j : ℕ) (a : Fin (A.F j).size) :
    MemLp ((A.F j).space a) 2 volume := by
  obtain ⟨w,hw,hH⟩ := (A.regular j).weight
  obtain ⟨_,g,l,h2,_⟩ := hH a
  exact h2.hasH1Gradient.memLp

lemma space_marginalRate_pos (A : PairConeInitial mol D L C) (j : ℕ) (a : Fin (A.F j).size) :
    0 < marginalRate ((A.F j).space a) := by
  obtain ⟨w,hw,hH⟩ := (A.regular j).weight
  exact marginalRate_positive_of_weight hw (A.space_memLp j a) (hH a).1

/-- The weakest rate of a rebased coefficient is attained at a basis
element if finite. Empty bases are handled explicitly. -/
theorem EvaluationBasis.exists_basisRate {A : PairConeInitial mol D L C} (B : EvaluationBasis A) (j : ℕ) :
    ∃ W : LogCoefficient.WeakestRate (A.F j) C,
      (∀ a, W.d ≤ marginalRate ((A.F j).space a)) ∧
      (W.d≠⊤ → ∃ a, marginalRate ((A.F j).space a)=W.d) := by
  classical
  rcases isEmpty_or_nonempty (Fin (A.F j).size) with h | h
  · let W : LogCoefficient.WeakestRate (A.F j) C :=
      ⟨⊤,by simp,fun t ht hlt l X hX => by rw [funext ((A.F j).value_eq l X)];simp,
        fun h => False.elim (h rfl)⟩
    exact ⟨W,fun a => isEmptyElim a,fun h => False.elim (h rfl)⟩
  · obtain ⟨a,ha⟩ := Finite.exists_min (fun b : Fin (A.F j).size => marginalRate ((A.F j).space b))
    let d := marginalRate ((A.F j).space a)
    let W : LogCoefficient.WeakestRate (A.F j) C :=
      ⟨d,A.space_marginalRate_pos j a,fun t ht hlt l X hX => by
        have he : (A.F j).value l X=∑ b, ((A.F j).factor l X b) • (A.F j).space b := by
          funext y
          rw [(A.F j).value_eq]
          simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        rw [he]
        change (∑ b, (A.F j).factor l X b • (A.F j).space b)∈marginalSpace t
        exact (marginalSpace t).sum_mem (fun b _=>
          (marginalSpace t).smul_mem _ (memLp_marginal_of_lt_rate ht
            (A.space_memLp j b) (hlt.trans_le (ha b)))),
      fun hfin => by
        refine ⟨B.logarithm j a,B.direction j a,B.mem j a,?_,?_⟩
        · rw [← B.value j a]
          exact fun hz => hfin (LogCoefficient.marginalRate_eq_top_of_ae_zero hz)
        · rw [← B.value j a]⟩
    exact ⟨W,ha,fun _ => ⟨a,rfl⟩⟩

end PairConeInitial
end MolecularGround
