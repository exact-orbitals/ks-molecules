module
public import MolecularGround.Analysis.PairShiftedCoeff
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Shifted radial transport at total order i, first coefficient index n.
This is the coefficient of the characteristic transport (6), before projection. -/
def SecondExpansion.shiftedTransport (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
    slow.rate • ((n-(i:ℝ)) • E.doubleCoeff i n l₀ l X U y+
      E.shiftedInnerDeriv i n l₀ l X U y) +
    (if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • E.doubleCoeff i (n-1) l₀ l X U y+
      E.shiftedOuterDeriv i (n-1) l₀ l X U y) else 0) +
    ∑ k∈Finset.range (n-1), (∑ ν : Fin m,multipole (n-k-1) (pos X ν) (pos U 0)) •
      E.doubleCoeff i k l₀ l X U y

/-- The remainder at total order i depends only on lower second orders
(the later division by the common amplitude is scalar). -/
def SecondExpansion.shiftedLower (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  let j := slow.index+n
  let J := slow.index+i+1
  (E.unitAmplitude l l₀ X U)⁻¹ •
    ((∑ s∈Finset.range (J-1), A.amplitude j l X •
      mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
     ∑ k∈Finset.range (j-1),if j-k≤J then
      mol.tagOperator D (j-k) (pos y) (E.doubleOuterFunction k (J-(j-k)) l l₀ X U y) X else 0)

lemma SecondExpansion.cross_shift (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      (∑ k∈Finset.range (slow.index+n-1),
        (∑ ν : Fin m,multipole (slow.index+n-k-1) (pos X ν) (pos U 0)) •
          E.rawCoeff k (slow.index+i) l l₀ X U y) =
      ∑ k∈Finset.range (n-1), (∑ ν : Fin m,multipole (n-k-1) (pos X ν) (pos U 0)) •
        E.doubleCoeff i k l₀ l X U y := by
  have hz := ae_all_iff.2 (fun k : Fin slow.index=>E.rawCoeff_ae_zero k (slow.index+i) (Or.inl k.isLt))
  filter_upwards [hz] with y hy
  by_cases hn : n=0
  · subst n
    simp only [Nat.add_zero,Nat.zero_sub,Finset.range_zero,Finset.sum_empty]
    exact Finset.sum_eq_zero fun k hk=>by
      have h : k<slow.index := by have := Finset.mem_range.1 hk; omega
      rw [hy ⟨k,h⟩ l l₀ X U hU,smul_zero]
  · have he : slow.index+n-1=slow.index+(n-1) := by omega
    let f := fun k : ℕ=>(∑ ν : Fin m,multipole (slow.index+n-k-1) (pos X ν) (pos U 0)) •
      E.rawCoeff k (slow.index+i) l l₀ X U y
    change ∑ k∈Finset.range (slow.index+n-1),f k=_
    rw [he,Finset.sum_range_add]
    have hz0 : ∑ k∈Finset.range slow.index,f k=0 := Finset.sum_eq_zero fun k hk=>by
      unfold f
      rw [hy ⟨k,Finset.mem_range.1 hk⟩ l l₀ X U hU,smul_zero]
    rw [hz0,zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    unfold f
    rw [show slow.index+n-(slow.index+k)-1=n-k-1 by omega,E.rawCoeff_doubleCoeff]

lemma SecondExpansion.outer_shift (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      (if 0<slow.index+n then D • ((-((slow.index+n-1:ℕ):ℝ)) • E.rawCoeff (slow.index+n-1) (slow.index+i) l l₀ X U y+
        E.outerLogDeriv (slow.index+n-1) (slow.index+i) l l₀ X U y) else 0)=
      (if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • E.doubleCoeff i (n-1) l₀ l X U y+
        E.shiftedOuterDeriv i (n-1) l₀ l X U y) else 0) := by
  by_cases hn : 0<n
  · have he : slow.index+n-1=slow.index+(n-1) := by omega
    filter_upwards with y
    simp only [if_pos hn,if_pos (show 0<slow.index+n by omega),he,
      E.rawCoeff_doubleCoeff,shiftedOuterDeriv]
  · have hn0 : n=0 := by omega
    subst n
    by_cases hr : 0<slow.index
    · have h : slow.index-1<slow.index := by omega
      filter_upwards [E.rawCoeff_ae_zero (slow.index-1) (slow.index+i) (Or.inl h),
        E.outerLogDeriv_ae_zero (slow.index-1) (slow.index+i) (Or.inl h)] with y hy hz
      simp [hr,hy l l₀ X U hU,hz l l₀ X U hU]
    · simp [hr]

/-- Exact shifted coefficient equation, with the early (zero) coefficients
removed by almost-everywhere identities. -/
theorem SecondExpansion.shiftedTransport_eq_source (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (i n : ℕ) (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1,
      -E.bidegreeSource (slow.index+n) (slow.index+i+1) l l₀ X U y =
      E.unitAmplitude l l₀ X U • (E.shiftedTransport i n l₀ l X U y+
        E.shiftedLower i n l₀ l X U y) := by
  have ha := E.unitAmplitude_pos l l₀ X U
  filter_upwards [E.cross_shift i n l₀ l X hU',E.outer_shift i n l₀ l X hU'] with y hy hz
  rw [E.bidegreeSource_unitTransport hD hC hm _ _ (by omega) l l₀ hX hU hX' hU' y]
  simp only [Nat.add_sub_cancel,hy,hz,E.rawCoeff_doubleCoeff,shiftedTransport,shiftedLower,
    shiftedInnerDeriv]
  push_cast
  rw [show (slow.index:ℝ)+n-((slow.index:ℝ)+i)=n-i by ring]
  simp only [smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

end PairConeInitial
end MolecularGround
