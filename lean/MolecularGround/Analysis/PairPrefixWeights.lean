module
public import MolecularGround.Analysis.PairBasisRates
public import MolecularGround.Analysis.PairSourceBounds
public import MolecularGround.Analysis.JointWeightMono
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
open ExteriorWeight
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)} {A : PairConeInitial mol D L C}

def EvaluationBasis.coefficientSource (B : EvaluationBasis A) (j : ℕ)
    (a : Fin (A.F j).size) : Config 2 → ℂ :=
  A.sourceAt j (B.logarithm j a) (B.direction j a)

/-- For a finite prefix whose marginal rates are all at least d, the
polynomial source induction produces a common positive second weight.
The second margin is uniform for all first rates t < d. -/
theorem EvaluationBasis.exists_prefix_weights (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C)
    {d : ℝ} (hd : 0 < d) (hL : L+d^2/2 < 0) :
    ∀ R : ℕ, (∀ j ≤ R, ENNReal.ofReal d ≤ (W j).d) →
      ∃ β>0, ∀ j ≤ R, ∀ a : Fin (A.F j).size,
        SolvesWithSource mol L ((A.F j).space a) (B.coefficientSource j a) ∧
        ∀ t, 0 ≤ t → t < d → MemLp (fun y => jointWeight t β y • (A.F j).space a y) 2 volume := by
  intro R
  induction R using Nat.strong_induction_on with
  | _ R hR =>
    intro hrate
    have hprev : ∃ b>0, ∀ j < R, ∀ a : Fin (A.F j).size,
        SolvesWithSource mol L ((A.F j).space a) (B.coefficientSource j a) ∧
        ∀ t, 0 ≤ t → t < d → MemLp (fun y => jointWeight t b y • (A.F j).space a y) 2 volume := by
      cases R with
      | zero => exact ⟨1,one_pos,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | succ n =>
        obtain ⟨b,hb,hB⟩ := hR n (Nat.lt_succ_self n) (fun j hj => hrate j (hj.trans (Nat.le_succ _)))
        exact ⟨b,hb,fun j hj => hB j (Nat.le_of_lt_succ hj)⟩
    obtain ⟨b,hb,hB⟩ := hprev
    have hnew (a : Fin (A.F R).size) : ∃ β>0,
        SolvesWithSource mol L ((A.F R).space a) (B.coefficientSource R a) ∧
        ∀ t, 0 ≤ t → t < d → MemLp (fun y => jointWeight t β y • (A.F R).space a y) 2 volume := by
      let l := B.logarithm R a
      let X := B.direction R a
      have hX : X∈C := B.mem R a
      have hpoly := A.sourceAt_isPolynomial hC hm R l hX
      have hsrc : ∀ t, 0 ≤ t → t < d →
          MemLp (fun y => jointWeight t (b/2) y • A.sourceAt R l X y) 2 volume :=
        hpoly.memLp_below hd hb (fun i _ => A.space_memLp i.1 i.2)
          (fun i _ t ht htd => (hB i.1 i.1.isLt i.2).2 t ht htd)
      have hf := memLp_of_jointWeight (show 0 ≤ (0:ℝ) from le_rfl) (by positivity) (hsrc 0 le_rfl hd)
      have hsol := A.solvesWithSource_at hC hm R l hX hf
      obtain ⟨g,Δu,hu,hr⟩ := A.exists_h2_source_at hC hm R l hX hf
      have hu_eq : (A.F R).space a=(A.F R).value l X := B.value R a
      rw [← hu_eq] at hsol hu hr
      have hmar : ∀ t, 0 ≤ t → t < d →
          MemLp (fun y => Real.exp (t*‖pos y 0‖) • (A.F R).space a y) 2 volume := by
        intro t ht htd
        rw [hu_eq]
        exact (W R).admitted t ht
          (((ENNReal.ofReal_lt_ofReal_iff hd).2 htd).trans_le (hrate R le_rfl)) l X hX
      have hres : ∀ t, 0 ≤ t → t < d →
          MemLp (fun y => jointWeight t (b/2) y • mol.shifted L ((A.F R).space a) Δu y) 2 volume :=
        fun t ht htd => (hsrc t ht htd).ae_eq (hr.symm.mono fun y hy => by rw [hy])
      obtain ⟨β,hβ,hβu⟩ := exists_secondWeight mol hd (show 0 < b/2 by positivity) hL
        hu A.phase_norm (A.exchange R a) hmar hres
      exact ⟨β,hβ,hsol,fun t ht htd => (hβu t ht htd).1⟩
    choose β hβ hβu using hnew
    obtain ⟨βnew,hβnew,hβnew_le⟩ := exists_pos_forall_le hβ
    let βall := min b βnew
    have hβall : 0 < βall := lt_min hb hβnew
    refine ⟨βall,hβall,fun j hj a => ?_⟩
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact ⟨(hB j hj a).1,fun t ht htd => memLp_jointWeight_mono le_rfl (min_le_left _ _)
        ((hB j hj a).2 t ht htd)⟩
    · exact ⟨(hβu a).1,fun t ht htd => memLp_jointWeight_mono le_rfl
        ((min_le_right _ _).trans (hβnew_le a)) ((hβu a).2 t ht htd)⟩

end PairConeInitial
end MolecularGround
