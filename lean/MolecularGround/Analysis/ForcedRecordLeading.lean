module
public import MolecularGround.Analysis.PairEscapeWeights
public import MolecularGround.Analysis.LeadingCoefficient
public import MolecularGround.Analysis.PairConeInitial
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- The first grade whose rate cannot be improved has a nonzero leading coefficient. All lower
grades vanish. -/
theorem exists_nonzeroLeading_of_fast_below
    {mol : Molecule} {n m q : ℕ} {e : Division n m q}
    {D L : ℝ} {C : Set (Config m)} {ι : Type}
    {grade : ι  →  ℕ} {lower : ι  →  Finset ι}
    {S : ι  →  ι  →  ℕ  →  Config m  →  Config q  →  ℂ}
    {u : ι  →  Config n  →  ℂ}
    (expand : ConeExpansion) (hsys : IsConeSystem mol e D L C grade lower S u)
    {r : ℕ} {i₀ : ι} (hi₀ : grade i₀=r)
    (hfast : ∀ i, grade i < r  →  HasFasterDecay e D C (u i))
    (hslow : ¬ HasFasterDecay e D C (u i₀)) :
    ∃ F : ι  →  ℕ  →  LogCoefficient m q,
      (∀ i s, (F i s).IsRegular C) ∧
      SolvesFormally mol q D L C grade lower S F ∧
      (∀ i, grade i < r  →  ∀ s, (F i s).IsZeroOn C) ∧
      ∃ i, grade i=r ∧ ∃ X ∈ C,
        IsLocalizedSolution mol L ((F i r).value 0 X) ∧ ¬ (F i r).value 0 X =ᵐ[volume] 0 := by
  obtain ⟨F,hreg,hsolve,hzero,hex,hlead,hdecay,_hrel⟩ := expand mol n m q e D L C ι grade lower S u hsys
  have hvanish : ∀ i, grade i < r  →  ∀ s, (F i s).IsZeroOn C := by
    intro i hi
    exact ((hdecay C Set.Subset.rfl hsys.cone (grade i)).mpr
      (fun k hk => hfast k (hk.trans_lt hi))) i le_rfl
  refine ⟨F,hreg,hsolve,hvanish,?_⟩
  by_contra! hn
  have hvanish_eq : ∀ i, grade i=r  →  ∀ s, (F i s).IsZeroOn C := by
    intro i hi
    have hlower : ∀ i', grade i' < grade i  →  ∀ s, (F i' s).IsZeroOn C := by
      intro i' hi'
      exact hvanish i' (by omega)
    have hleadi := (hlead i hlower).2
    have hleading_zero : (F i (grade i)).IsZeroOn C := by
      intro l X hX
      have hloc := hleadi X hX
      have hz := hn i hi X hX
      rw [← hi] at hz
      rw [hloc.2 l]
      exact hz hloc.1
    exact ((hsolve.leading hsys.rate_pos hsys.leaving_pos hreg hsys.cone Set.Subset.rfl i
      (fun i' hi' => hlower i' (hsys.grade_lt i i' hi'))).2.2) hleading_zero
  have hall : ∀ i, grade i ≤ r  →  ∀ s, (F i s).IsZeroOn C := by
    intro i hi s
    by_cases he : grade i=r
    · exact hvanish_eq i he s
    · exact hvanish i (lt_of_le_of_ne hi he) s
  exact hslow (((hdecay C Set.Subset.rfl hsys.cone r).mp hall) i₀ hi₀.le)

/-- If the second removal has a finite rate that is strictly smaller than all rates before it, this
rate belongs to a level of one electron. The lower grades may have sources. Only their better
decay is used. -/
theorem forced_record_level
    {mol : Molecule} {d b : ℝ} {ι : Type}
    {grade : ι  →  ℕ} {lower : ι  →  Finset ι}
    {S : ι  →  ι  →  ℕ  →  Config 1  →  Config 1  →  ℂ}
    {u : ι  →  Config 2  →  ℂ}
    (expand : ConeExpansion) (hsys : IsConeSystem mol pairDivision d b ({0}ᶜ:Set (Config 1)) grade lower S u)
    {r : ℕ} {i₀ : ι} (hi₀ : grade i₀=r)
    (hfast : ∀ i, grade i < r  →  HasFasterDecay pairDivision d ({0}ᶜ:Set (Config 1)) (u i))
    (hu : MemLp (u i₀) 2 volume)
    (hrate : marginalRate (u i₀)=ENNReal.ofReal d) :
    ∃ v, IsBoundState mol b v := by
  have hslow : ¬ HasFasterDecay pairDivision d ({0}ᶜ:Set (Config 1)) (u i₀) := by
    intro hf
    obtain ⟨c,hc,hm⟩ := hf.exists_better_marginal hu
    have hle := marginalRate_le_of_mem (show 0≤d+c by linarith [hsys.rate_pos]) hm
    rw [hrate] at hle
    have hlt : ENNReal.ofReal d < ENNReal.ofReal (d+c) :=
      (ENNReal.ofReal_lt_ofReal_iff (show 0 < d+c by linarith [hsys.rate_pos])).2 (by linarith)
    exact (not_lt_of_ge hle) hlt
  obtain ⟨F,hreg,heq,hvanish,i,hi,X,hX,hloc,hne⟩ :=
    exists_nonzeroLeading_of_fast_below expand hsys hi₀ hfast hslow
  obtain ⟨v,hv,-⟩ := hloc.to_boundState hne
  exact ⟨v,hv⟩

end MolecularGround
