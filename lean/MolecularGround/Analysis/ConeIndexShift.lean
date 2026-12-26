module
public import MolecularGround.Analysis.LeadingCoefficient
open MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- Transport of the sources up to a finite order removes every coefficient before the first
surviving grade. Induction on the order, and for each order on the grade. -/
theorem zero_before_first_surviving_grade {m q : ℕ} {ι : Type}
    {grade : ι → ℕ} {lower : ι → Finset ι} {F : ι → ℕ → LogCoefficient m q} {C : Set (Config m)}
    (hgrade : ∀ i, ∀ i' ∈ lower i, grade i' < grade i)
    (r : ℕ)
    (hfast : ∀ i, grade i < r → ∀ s, (F i s).IsZeroOn C)
    (first_truncated : ∀ i J,
      (∀ s < J, (F i s).IsZeroOn C) →
      (∀ i' ∈ lower i, ∀ s ≤ J, (F i' s).IsZeroOn C) →
      J ≠ grade i → (F i J).IsZeroOn C) :
    ∀ J < r, ∀ i, (F i J).IsZeroOn C := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J hJ =>
    intro hJr
    have hgrade' : ∀ k, ∀ i, grade i=k → (F i J).IsZeroOn C := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k hk =>
        intro i hi
        by_cases hlow : grade i < r
        · exact hfast i hlow J
        · refine first_truncated i J (fun s hs => hJ s hs (hs.trans hJr) i)
            (fun i' hi' s hs => ?_) (by omega)
          rcases lt_or_eq_of_le hs with hs|rfl
          · exact hJ s hs (hs.trans hJr) i'
          · exact hk (grade i') (by simpa [hi] using hgrade i i' hi') i' rfl
    intro i
    exact hgrade' (grade i) i rfl

/-- The first surviving grade, from transport of the sources up to a finite order. -/
theorem SolvesFormally.zero_before_grade {m q : ℕ} {ι : Type} {mol : Molecule}
    {D L : ℝ} {C : Set (Config m)} {grade : ι → ℕ} {lower : ι → Finset ι}
    {S : ι → ι → ℕ → Config m → Config q → ℂ} {F : ι → ℕ → LogCoefficient m q}
    (h : SolvesFormally mol q D L C grade lower S F) (hD : 0 < D) (hm : 1 ≤ m)
    (hF : ∀ i s, (F i s).IsRegular C) (hC : IsDirectionCone C)
    (hgrade : ∀ i, ∀ i' ∈ lower i, grade i' < grade i) (r : ℕ)
    (hfast : ∀ i, grade i < r → ∀ s, (F i s).IsZeroOn C) :
    ∀ J < r,∀ i,(F i J).IsZeroOn C :=
  zero_before_first_surviving_grade hgrade r hfast
    (fun i J hJ hi hne l X hX => (h.coefficient hD hm hF hC Set.Subset.rfl i hi hJ hX).2.1 hne l)

end MolecularGround
