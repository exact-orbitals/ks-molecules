module
public import MolecularGround.Analysis.PairFullSystem
public import MolecularGround.Analysis.PairRecordMinimum
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C}

/-- The second expansion at the earliest globally weakest rate. All
coefficient orders below r vanish, not only the lower-grade expansions.
Every remaining coefficient keeps the zero trace of the pair. -/
structure SecondExpansion (B : EvaluationBasis A) (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    (slow : Slowest A W) where
  F : A.FullIndex → ℕ → LogCoefficient 1 1
  regular : ∀ i s, (F i s).IsRegular ({0}ᶜ : Set (Config 1))
  equation : SolvesFormally mol 1 slow.rate (L+1/2*slow.rate^2)
    ({0}ᶜ : Set (Config 1)) (fun i : A.FullIndex => i.1) A.fullLower B.fullFactor F
  zero : ∀ i s t, VanishesWhen 0 0 ((F i s).space t)
  grade_zero : ∀ i, i.1 < slow.index → ∀ s, (F i s).IsZeroOn ({0}ᶜ:Set (Config 1))
  order_zero : ∀ s < slow.index, ∀ i, (F i s).IsZeroOn ({0}ᶜ:Set (Config 1))
  leading : ∀ i, i.1=slow.index → ∀ X∈({0}ᶜ:Set (Config 1)),
    IsLocalizedSolution mol (L+1/2*slow.rate^2) ((F i slow.index).value 0 X) ∧
      ∀ l, (F i slow.index).value l X=(F i slow.index).value 0 X
  relations : RespectsRelations pairDivision (tagExponent mol 1 slow.rate) ({0}ᶜ : Set (Config 1))
    (fun i : A.FullIndex => i.1) (fun i => (A.F i.1).space i.2) F
  nonzero : ∃ i, i.1=slow.index ∧ ∃ X∈({0}ᶜ:Set (Config 1)),
    ¬ (F i slow.index).value 0 X =ᵐ[volume] 0

theorem EvaluationBasis.exists_secondExpansion (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    (hwitness : ∀ j, (W j).d≠⊤ → ∃ a, marginalRate ((A.F j).space a)=(W j).d)
    (expand : ConeExpansion) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hd₀eq : (W 0).d=ENNReal.ofReal d₀) (hL₀ : L+d₀^2/2 < 0)
    (slow : Slowest A W) : Nonempty (SecondExpansion B W slow) := by
  classical
  let d := slow.rate
  let r := slow.index
  let C₁ : Set (Config 1) := {0}ᶜ
  have hd : 0 < d := slow.rate_pos
  have hde : ENNReal.ofReal d=(W r).d := slow.rate_eq.symm
  have hrate : ∀ j, ENNReal.ofReal d ≤ (W j).d := fun j => by rw [hde]; exact slow.all_rates j
  have hL : L+d^2/2 < 0 := by linarith [slow.level_neg]
  have hsys := B.isConeSystem_full hC hm W hd hL hrate
  have hfast : ∀ i : A.FullIndex, i.1 < r →
      HasFasterDecay pairDivision d C₁ ((A.F i.1).space i.2) := by
    by_cases hr : r=0
    · intro i hi
      omega
    · have hr' : 0 < r := Nat.pos_of_ne_zero hr
      obtain ⟨d',hdd',hrate'⟩ := exists_rate_above_finite hd.le
        (fun i : Fin r => (W i).d) (fun i => by rw [hde]; exact slow.strict_before i i.isLt)
      have h0 : ENNReal.ofReal d'≤ENNReal.ofReal d₀ := by
        rw [← hd₀eq]
        exact hrate' ⟨0,hr'⟩
      have hd'₀ := (ENNReal.ofReal_le_ofReal_iff hd₀.le).1 h0
      have hL' : L+d'^2/2 < 0 := by nlinarith [pow_le_pow_left₀ (hd.trans hdd').le hd'₀ 2]
      have hfast' := B.fast_before hC hm hd hdd' hL' W (R:=r) hr'
        (fun i hi => hrate' ⟨i,hi⟩)
      intro i hi
      exact hfast' ⟨⟨i.1,hi.trans (Nat.lt_succ_self _)⟩,i.2⟩ hi
  obtain ⟨F,hreg,hsolve,hzero,hperm,hlead,hdecay,hrel⟩ :=
    expand mol 2 1 1 pairDivision d (L+1/2*d^2) C₁ A.FullIndex
      (fun i=>i.1) A.fullLower B.fullFactor (fun i=>(A.F i.1).space i.2) hsys
  have hvanish : ∀ i : A.FullIndex, i.1 < r → ∀ s,(F i s).IsZeroOn C₁ := by
    intro i hi
    exact ((hdecay C₁ Set.Subset.rfl isDirectionCone_single i.1).mpr
      (fun j hj => hfast j (hj.trans_lt hi))) i le_rfl
  have horder : ∀ s < r,∀ i,(F i s).IsZeroOn C₁ :=
    hsolve.zero_before_grade hd (by decide) hreg isDirectionCone_single
      (fun i i' hi'=>A.mem_fullLower.1 hi') r hvanish
  have hlead' (i : A.FullIndex) (hi : i.1=r) (X : Config 1) (hX : X∈C₁) :
      IsLocalizedSolution mol (L+1/2*d^2) ((F i r).value 0 X) ∧
        ∀ l,(F i r).value l X=(F i r).value 0 X := by
    rw [← hi]
    exact (hlead i (fun j hj => hvanish j (by omega))).2 X hX
  have hnonzero : ∃ i : A.FullIndex,i.1=r ∧ ∃ X∈C₁,¬ (F i r).value 0 X =ᵐ[volume] 0 := by
    by_contra! hn
    have hz : ∀ i : A.FullIndex, i.1=r → ∀ s,(F i s).IsZeroOn C₁ := by
      intro i hi
      have hlo : ∀ i'∈A.fullLower i,∀ s,(F i' s).IsZeroOn C₁ :=
        fun i' hi' => hvanish i' (by have h := A.mem_fullLower.1 hi'; omega)
      apply ((hsolve.leading hd (by decide) hreg isDirectionCone_single Set.Subset.rfl i hlo).2.2)
      intro l X hX
      rw [hi,(hlead' i hi X hX).2 l]
      exact hn i hi X hX
    have hall : ∀ i : A.FullIndex, i.1 ≤ r → ∀ s,(F i s).IsZeroOn C₁ := by
      intro i hi
      rcases lt_or_eq_of_le hi with hi|hi
      · exact hvanish i hi
      · exact hz i hi
    obtain ⟨a,ha⟩ := hwitness r (by rw [←hde]; exact ENNReal.ofReal_ne_top)
    let i₀ : A.FullIndex := ⟨r,a⟩
    have hf := ((hdecay C₁ Set.Subset.rfl isDirectionCone_single r).mp hall) i₀ le_rfl
    obtain ⟨c,hc,hW⟩ := hf.exists_better_marginal (A.space_memLp r a)
    have h := marginalRate_le_of_mem (show 0 ≤ d+c by linarith) hW
    change ENNReal.ofReal (d+c) ≤ marginalRate ((A.F r).space a) at h
    rw [ha,←hde] at h
    exact (not_lt_of_ge h) ((ENNReal.ofReal_lt_ofReal_iff (show 0 < d+c by linarith)).2 (by linarith))
  exact ⟨⟨F,hreg,hsolve,fun i s t => hzero i 0 0 (A.zero i.1 1 i.2) s t,
    hvanish,horder,hlead',hrel,hnonzero⟩⟩

end PairConeInitial
end MolecularGround
