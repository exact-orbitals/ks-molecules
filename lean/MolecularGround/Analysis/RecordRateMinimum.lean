module
public import MolecularGround.Statements.Shared
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- In a linearly ordered sequence, if every strict record low belongs to a finite set,
the sequence attains its overall minimum. Equal rates do not cause extra records. -/
theorem exists_minimum_of_finite_strict_records {α : Type*} [LinearOrder α]
    (a : ℕ→α) {S : Set α} (hS : S.Finite)
    (hrec : ∀ j, (∀ i < j, a j < a i) → a j ∈ S) :
    ∃ j₀, ∀ j, a j₀ ≤ a j := by
  classical
  let T := S ∩ Set.range a
  have hT : T.Finite := hS.subset Set.inter_subset_left
  have hzero : a 0 ∈ S := hrec 0 (fun i hi => (Nat.not_lt_zero _ hi).elim)
  have hne : T.Nonempty := ⟨a 0,hzero,⟨0,rfl⟩⟩
  let A := hT.toFinset
  have hA : A.Nonempty := by obtain ⟨x,hx⟩ := hne; exact ⟨x,hT.mem_toFinset.2 hx⟩
  let b := A.min' hA
  have hb : b∈T := hT.mem_toFinset.1 (A.min'_mem hA)
  have hmin (x : α) (hx : x∈T) : b≤x := A.min'_le x (hT.mem_toFinset.2 hx)
  obtain ⟨j₀,hj₀⟩ := hb.2
  refine ⟨j₀,fun j => ?_⟩
  rw [hj₀]
  by_contra! hlt
  have hex : ∃ j, a j < b := ⟨j,hlt⟩
  let k := Nat.find hex
  have hk : a k < b := Nat.find_spec hex
  have hrec' : ∀ i < k, a k < a i := by
    intro i hi
    have hni : ¬ a i < b := Nat.find_min hex hi
    exact hk.trans_le (le_of_not_gt hni)
  have hks : a k ∈ T := ⟨hrec k hrec',⟨k,rfl⟩⟩
  exact (not_le_of_gt hk) (hmin _ hks)

/-- The least of the coefficient rates, which may be infinite, is attained if every rate that is
strictly smaller than all rates before it comes from a negative level. There are finitely many
levels below a negative number (`OneElectronLevels`). -/
theorem exists_slowest_record_rate (levels : OneElectronLevels) (mol : Molecule)
    (L c : ℝ) (hc : c < 0) (d : ℕ→ℝ≥0∞)
    (hrec : ∀ j, (∀ i < j, d j < d i) →
      d j ≠ ⊤ ∧ L+1/2*(d j).toReal^2 ≤ c ∧
      ∃ u, IsBoundState mol (L+1/2*(d j).toReal^2) u) :
    ∃ j₀, ∀ j, d j₀ ≤ d j := by
  let S : Set ℝ := {b | b≤c ∧ ∃ u, IsBoundState mol b u}
  have hS : S.Finite := (levels mol).1 c hc
  let T := (fun b : ℝ => ENNReal.ofReal (Real.sqrt (2*(b-L)))) '' S
  refine exists_minimum_of_finite_strict_records d (S:=T) (hS.image (fun b : ℝ => ENNReal.ofReal (Real.sqrt (2*(b-L))))) (fun j hj => ?_)
  obtain ⟨hd,hbd,hlevel⟩ := hrec j hj
  let b := L+1/2*(d j).toReal^2
  refine ⟨b,⟨hbd,hlevel⟩,?_⟩
  have he : 2*(b-L) = (d j).toReal^2 := by dsimp [b]; ring
  change ENNReal.ofReal (Real.sqrt (2*(b-L))) = d j
  rw [he,Real.sqrt_sq ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hd]

end MolecularGround
