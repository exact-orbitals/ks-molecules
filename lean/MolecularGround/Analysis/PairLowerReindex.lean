module
public import MolecularGround.Analysis.PairShiftedTransport
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- At fixed second order i, the lower-order forcing comprises
exactly i inner and at most i outer terms, regardless of the first index
n. This eliminates the growing index range before derivative estimates. -/
theorem SecondExpansion.shiftedLower_reindex (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      E.shiftedLower i n l₀ l X U y = (E.unitAmplitude l l₀ X U)⁻¹ •
       ((∑ k∈Finset.range i, A.amplitude (slow.index+n) l X •
          mol.tagOperator slow.rate (i+1-k) (pos y)
            (E.reconstructedTerm (slow.index+n) (slow.index+k) l l₀ X y) U) +
        ∑ a∈Finset.range i, if a+2 ≤ n then
          mol.tagOperator D (a+2) (pos y)
            (E.doubleOuterFunction (slow.index+n-(a+2)) (slow.index+i+1-(a+2)) l l₀ X U y) X else 0) := by
  let r := slow.index
  let j := r+n
  let J := r+i+1
  have hi := ae_all_iff.2 (fun s : Fin r=>E.innerOperator_zero j s (J-s)
    (Or.inr s.isLt) l l₀ X hU)
  have ho (k : Fin (j-1)) : ∀ᵐ y : Config 1, (if j-k.val≤J then
      mol.tagOperator D (j-k.val) (pos y) (E.doubleOuterFunction k.val (J-(j-k.val)) l l₀ X U y) X else 0)=
      (if j-k.val≤J ∧ r≤k.val ∧ r≤J-(j-k.val) then
      mol.tagOperator D (j-k.val) (pos y) (E.doubleOuterFunction k.val (J-(j-k.val)) l l₀ X U y) X else 0) := by
    by_cases h : j-k.val≤J
    · by_cases h' : r≤k.val ∧ r≤J-(j-k.val)
      · simp [h,h']
      · have hz : k.val<r ∨ J-(j-k.val)<r := by omega
        simpa only [if_pos h,if_neg (show ¬(j-k.val≤J ∧ r≤k.val ∧ r≤J-(j-k.val)) from fun hh=>h' hh.2)] using
          E.outerOperator_zero k.val (J-(j-k.val)) (j-k.val) hz l l₀ X hU
    · simp [h]
  filter_upwards [hi,ae_all_iff.2 ho] with y hy hz
  unfold shiftedLower
  change (E.unitAmplitude l l₀ X U)⁻¹ • (_+_) = _
  congr 1
  congr 1
  · have he : J-1=r+i := by omega
    rw [he,Finset.sum_range_add]
    have hzero : (∑ s∈Finset.range r, A.amplitude j l X •
       mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U)=0 :=
      Finset.sum_eq_zero fun s hs=>by rw [hy ⟨s,Finset.mem_range.1 hs⟩,smul_zero]
    rw [hzero,zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show J-(r+k)=i+1-k by omega]
  · let f (a : ℕ) := if a+2 ≤ n ∧ a < i then
        mol.tagOperator D (a+2) (pos y) (E.doubleOuterFunction (j-(a+2)) (J-(a+2)) l l₀ X U y) X else 0
    have he : (∑ k∈Finset.range (j-1),if j-k≤J then
        mol.tagOperator D (j-k) (pos y) (E.doubleOuterFunction k (J-(j-k)) l l₀ X U y) X else 0)=
        ∑ a∈Finset.range (j-1),f a := by
      rw [←Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro a ha
      have hlt := Finset.mem_range.1 ha
      have hk : j-1-1-a<j-1 := by omega
      have hp : j-(j-1-1-a)=a+2 := by omega
      have hk' : j-1-1-a=j-(a+2) := by omega
      rw [hz ⟨j-1-1-a,hk⟩]
      dsimp only [Fin.val_mk]
      change (if j-(j-1-1-a)≤J ∧ r≤j-1-1-a ∧ r≤J-(j-(j-1-1-a)) then
        mol.tagOperator D (j-(j-1-1-a)) (pos y)
          (E.doubleOuterFunction (j-1-1-a) (J-(j-(j-1-1-a))) l l₀ X U y) X else 0)=f a
      rw [hp,hk']
      unfold f
      have hcond : (a+2 ≤ J ∧ r≤j-(a+2) ∧ r≤J-(a+2)) ↔ a+2 ≤ n ∧ a < i := by omega
      by_cases hh : a+2 ≤ n ∧ a < i
      · simp only [if_pos hh,if_pos (hcond.mpr hh)]
      · simp only [if_neg hh,if_neg (fun h=>hh (hcond.mp h))]
    rw [he]
    have hsum : (∑ a∈Finset.range (j-1),f a)=∑ a∈Finset.range i,f a := by
      rcases le_total (j-1) i with hsmall|hlarge
      · apply Finset.sum_subset (Finset.range_mono hsmall)
        intro a ha hn
        have hge : j-1≤a := by by_contra! hh; exact hn (Finset.mem_range.2 hh)
        unfold f
        rw [if_neg (by omega : ¬(a+2 ≤ n ∧ a < i))]
      · symm
        apply Finset.sum_subset (Finset.range_mono hlarge)
        intro a ha hn
        have hge : i≤a := by by_contra! hh; exact hn (Finset.mem_range.2 hh)
        unfold f
        rw [if_neg (by omega : ¬(a+2 ≤ n ∧ a < i))]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [f,Finset.mem_range.1 ha,and_true,j,J,r]

end PairConeInitial
end MolecularGround
