module
public import MolecularGround.Analysis.PairConeInitial
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace LogCoefficient

variable {m : ℕ}

/-- If a function vanishes almost everywhere then every finite exponential
weight is admissible. -/
lemma marginalRate_eq_top_of_ae_zero {w : Config 2  →  ℂ}
    (hw : w =ᵐ[volume] 0) : marginalRate w = ⊤ := by
  apply top_unique
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro s hs
  have hmem : MemLp (fun x => Real.exp (s.toReal*‖pos x 0‖) • w x) 2 volume :=
    (MemLp.zero' : MemLp (fun _ : Config 2 => (0:ℂ)) 2 volume).ae_eq
      (hw.mono fun x hx => by simp [hx])
  have h := marginalRate_le_of_mem ENNReal.toReal_nonneg hmem
  rwa [ENNReal.ofReal_toReal hs.ne] at h

/-- The weakest rate among values of one regular coefficient. An
infinite rate need not be attained (the coefficient may be identically zero).
Every finite weakest rate has a nonzero witnessing evaluation. -/
structure WeakestRate (F : LogCoefficient m 2) (C : Set (Config m)) where
  d : ℝ≥0∞
  positive : 0 < d
  admitted : ∀ t, 0 ≤ t  →  ENNReal.ofReal t < d  →  ∀ l X, X ∈ C  → 
    MemLp (fun y => Real.exp (t*‖pos y 0‖) • F.value l X y) 2 volume
  witness : d ≠ ⊤  →  ∃ l X, X ∈ C ∧ ¬ F.value l X =ᵐ[volume] 0 ∧ marginalRate (F.value l X)=d

namespace WeakestRate

variable {F : LogCoefficient m 2} {C : Set (Config m)}

lemma le_marginalRate (A : WeakestRate F C) {l : ℝ} {X : Config m} (hX : X ∈ C) :
    A.d ≤ marginalRate (F.value l X) := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  have hrfin := ne_top_of_lt hr
  have hlt : ENNReal.ofReal r.toReal < A.d := by rwa [ENNReal.ofReal_toReal hrfin]
  have hm := A.admitted r.toReal ENNReal.toReal_nonneg hlt l X hX
  have h := marginalRate_le_of_mem ENNReal.toReal_nonneg hm
  rwa [ENNReal.ofReal_toReal hrfin] at h

end WeakestRate
end LogCoefficient

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- At order zero the weakest rate is finite and comes from one of the negative
one-electron levels, rather than merely being bounded by such a rate. -/
theorem weakest_initial_level (A : PairConeInitial mol D L C)
    (W : LogCoefficient.WeakestRate (A.F 0) C)
    (escape : EscapeExists) (ion : IonAtInfinity) (complete : NoCompleteEscape)
    (hmol : 0 < mol.numNuclei) :
    W.d ≠ ⊤ ∧ ∃ d>0, W.d=ENNReal.ofReal d ∧ L+1/2*d^2<0 ∧
      ∃ u, IsBoundState mol (L+1/2*d^2) u := by
  obtain ⟨X,hX,d,hd,hR,hL,u,hu⟩ := A.exists_initial_level escape ion complete hmol
  have hle := W.le_marginalRate (l:=0) hX
  rw [hR] at hle
  have hfinite : W.d ≠ ⊤ := fun hz => by
    rw [hz] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  obtain ⟨l,Y,hY,hne,hR'⟩ := W.witness hfinite
  rw [A.first_logfree Y hY l] at hne hR'
  obtain ⟨d',hd',hRate,hL',u',hu'⟩ := pair_level_at_rate escape ion complete hmol
    (A.first_localized Y hY) hne (A.value_exchange 0 0 Y)
  exact ⟨hfinite,d',hd',hR'.symm.trans hRate,hL',u',hu'⟩

end PairConeInitial
end MolecularGround
