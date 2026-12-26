module
public import MolecularGround.Analysis.PairSector
public import MolecularGround.Analysis.PairLevelAtRate
public import MolecularGround.Analysis.FiniteSpanWitness
public import MolecularGround.Analysis.LeadingCoefficient
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {m n : ℕ}

/-- The selected first expansion is in one spatial exchange sector for the two
remaining electrons; every value preserves the zero of the initial eigenvector. -/
structure PairConeInitial (mol : Molecule) (D L : ℝ) (C : Set (Config m)) where
  F : ℕ → LogCoefficient m 2
  phase : ℂ
  phase_norm : ‖phase‖=1
  regular : ∀ j, (F j).IsRegular C
  equation : SolvesFormally mol 2 D L C (fun _ : Unit => 0) (fun _ => ∅)
    (fun _ _ _ _ _ => 0) (fun _ => F)
  zero : ∀ j k p, VanishesWhen k 0 ((F j).space p)
  exchange : ∀ j k, ∀ᵐ y, (F j).space k (permute (Equiv.swap (0:Fin 2) 1) y) =
    phase*(F j).space k y
  first_localized : ∀ X ∈ C, IsLocalizedSolution mol L ((F 0).value 0 X)
  first_logfree : ∀ X ∈ C, ∀ l, (F 0).value l X = (F 0).value 0 X
  first_nonzero : ∃ X ∈ C, ¬ (F 0).value 0 X =ᵐ[volume] 0

theorem exists_pairConeInitial {mol : Molecule} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m 2} {C : Set (Config m)}
    (escape : EscapeExists) (ion : IonAtInfinity) (expand : ConeExpansion)
    (h : IsLocalizedEigenvector mol E Ψ) (hz : VanishesAt 0 Ψ) (he : IsEscape Ψ e D C) :
    Nonempty (PairConeInitial mol D (E+1/2*D^2) C) := by
  let L := E+1/2*D^2
  let U := pairSector e Ψ
  have hsys := he.pairConeSystem escape ion h
  obtain ⟨F,hreg,hsolve,hzero,hperm,hlead,hdecay,_hrel⟩ :=
    expand mol n m 2 e D L C (Spins n × Bool) (fun _ => 0) (fun _ => ∅)
      (fun _ _ _ _ _ => 0) U hsys
  have hn : ∃ i, ¬ (F i 0).IsZeroOn C := by
    by_contra! hn
    have hall : ∀ i s, (F i s).IsZeroOn C := fun i =>
      ((hsolve.leading he.rate_pos he.leaving_pos hreg he.cone Set.Subset.rfl i (by simp)).2.2) (hn i)
    have hfast := (hdecay C Set.Subset.rfl he.cone 0).mp (fun i _ s => hall i s)
    exact he.not_all_pairSector_faster (fun i => hfast i (by simp))
  obtain ⟨i,hi⟩ := hn
  have hlead' := (hlead i (by simp)).2
  have hm : ∃ X∈C, ¬ (F i 0).value 0 X =ᵐ[volume] 0 := by
    by_contra! hzero'
    apply hi
    intro l X hX
    rw [(hlead' X hX).2 l]
    exact hzero' X hX
  refine ⟨⟨F i,if i.2 then (-1:ℂ) else 1,by cases i.2 <;> norm_num,
    hreg i,?_,?_,?_,fun X hX => (hlead' X hX).1,fun X hX => (hlead' X hX).2,hm⟩⟩
  · intro _ J l η hη X hX
    simpa only [Finset.sum_empty,sub_zero] using hsolve i J l η hη X hX
  · intro j k p
    exact hzero i k 0 (pairSector_vanishes h hz i (e (.inr k))) j p
  · intro j k
    exact hperm i (Equiv.swap 0 1) _ (pairSector_exchange h.antisymmetric i) j k

namespace PairConeInitial
variable {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

lemma value_exchange (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ) (X : Config m) :
    ∀ᵐ y, (A.F j).value l X (permute (Equiv.swap (0:Fin 2) 1) y) =
      A.phase*(A.F j).value l X y := by
  filter_upwards [ae_all_iff.2 (A.exchange j)] with y hy
  simp only [LogCoefficient.value,hy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
  ring

lemma exists_initial_level (A : PairConeInitial mol D L C) (escape : EscapeExists)
    (ion : IonAtInfinity) (complete : NoCompleteEscape) (hmol : 0 < mol.numNuclei) :
    ∃ X ∈ C, ∃ d>0, marginalRate ((A.F 0).value 0 X) = ENNReal.ofReal d ∧
       L+1/2*d^2<0 ∧ ∃ u, IsBoundState mol (L+1/2*d^2) u := by
  obtain ⟨X,hX,hn⟩ := A.first_nonzero
  exact ⟨X,hX,pair_level_at_rate escape ion complete hmol (A.first_localized X hX)
    hn (A.value_exchange 0 0 X)⟩

end PairConeInitial
end MolecularGround
