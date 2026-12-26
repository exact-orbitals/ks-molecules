module
public import MolecularGround.Analysis.PairSecondRemoval
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
open ExteriorWeight
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)} {A : PairConeInitial mol D L C}

/-- All evaluations of the first outer coefficient have the same weak
source as the corresponding sum of basis-source values. This
is an equality of physical source functions, not of formal expansions. -/
theorem EvaluationBasis.sourceAt_eq_basisSource (B : EvaluationBasis A)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (W : ∀ j, LogCoefficient.WeakestRate (A.F j) C) {d : ℝ} (hd : 0 < d)
    (hL : L+d^2/2 < 0) (hrate : ∀ j, ENNReal.ofReal d ≤ (W j).d)
    (j : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) :
    A.sourceAt j l X =ᵐ[volume] fun y => ∑ a, (A.F j).factor l X a * B.coefficientSource j a y := by
  classical
  obtain ⟨β,hβ,hW⟩ := B.exists_prefix_weights hC hm W hd hL j (fun i _=>hrate i)
  have hsrc (l' : ℝ) (X' : Config m) (hX' : X'∈C) :
      MemLp (A.sourceAt j l' X') 2 volume := by
    have hp := A.sourceAt_isPolynomial hC hm j l' hX'
    have hw := hp.memLp_below hd hβ (fun i _=>A.space_memLp i.1 i.2)
      (fun i _ t ht htd => (hW i.1 i.1.isLt.le i.2).2 t ht htd) 0 le_rfl hd
    exact memLp_of_jointWeight le_rfl (by positivity) hw
  have hs := A.solvesWithSource_at hC hm j l hX (hsrc l X hX)
  let f := fun y=>∑ a, (A.F j).factor l X a * B.coefficientSource j a y
  have hf : MemLp f 2 volume := memLp_finsetSum _ fun a _=>
    (hsrc _ _ (B.mem j a)).const_mul _
  have hsub : MemLp (fun y=>A.sourceAt j l X y-f y) 2 volume :=
    (hsrc l X hX).sub hf
  have hzero : (fun y=>A.sourceAt j l X y-f y) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hsub.locallyIntegrable one_le_two)
    intro η hη hcompact
    have htest : IsTest η := ⟨hη,hcompact⟩
    have hηL := memLp_hamiltonian (mol:=mol) (L:=L) htest
    have hleft (a : Fin (A.F j).size) := (hW j le_rfl a).1.equation η htest
    have htestL : IsTest η := htest
    have heq : ∫ y,(η y) • f y = ∫ y,(mol.hamiltonian η y-L*η y) • (A.F j).value l X y := by
      rw [show (fun y=>η y • f y)=(fun y=>∑ a, (A.F j).factor l X a * (η y • B.coefficientSource j a y)) by
        funext y
        dsimp [f]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring]
      rw [integral_finsetSum]
      · rw [show (fun y => (mol.hamiltonian η y-L*η y) • (A.F j).value l X y) =
          (fun y=>∑ a, (A.F j).factor l X a * ((mol.hamiltonian η y-L*η y) • (A.F j).space a y)) by
            funext y
            rw [(A.F j).value_eq,Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            simp [Complex.real_smul]; ring]
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro a ha
          rw [integral_const_mul,integral_const_mul,hleft a]
        · intro a ha
          exact (L2Limit.integrable_smul hηL (A.space_memLp j a)).const_mul _
      · intro a ha
        exact (L2Limit.integrable_smul htest.memLp (hsrc _ _ (B.mem j a))).const_mul _
    simp only [smul_sub]
    rw [integral_sub (L2Limit.integrable_smul htest.memLp (hsrc l X hX))
      (L2Limit.integrable_smul htest.memLp hf),← hs.equation η htest,heq,sub_self]
  filter_upwards [hzero] with y hy
  exact sub_eq_zero.1 hy

end PairConeInitial
end MolecularGround
