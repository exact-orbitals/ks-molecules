module
public import MolecularGround.Analysis.PairShiftedWeak
public import MolecularGround.Analysis.PairBoundedVector
public import MolecularGround.Analysis.PairTagProjectedSum
open MeasureTheory Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround.PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- An arbitrary scalar L² test of a bounded coordinate
continuation equals the sum of its true projected log series. -/
theorem SecondExpansion.projected_coordinate_sum (E : SecondExpansion B W slow)
    (i : ℕ) {N : ℕ} (w : Fin N→R3→ℂ) (hw : ∀ j,MemLp (w j) 2 volume)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    {V : Set (Config m×Config 1)} (F : Fin N→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hc : ∀ j,HasPairExpansion V D slow.rate (F j) (fun n a=>E.shiftedLogPoly (w j) i n a.1 a.2))
    {a : Config m×Config 1} (ha : a∈V)
    (hco : ∀ n l₀ l,(E.doubleCoeff i n l₀ l a.1 a.2 ∘ oneConfig)=ᵐ[volume]
      fun y=>∑ j,pairLogEval l₀ l (E.shiftedLogPoly (w j) i n a.1 a.2) • w j y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ τ,
      HasSum (fun n=>pairCharacteristicTerm D slow.rate τ (fun n=>E.shiftedLogPoly φ i n a.1 a.2) n t)
        (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) •
          ∑ j,(∫ y,inner ℂ (φ y) (w j y))*F j (a,t) τ) := by
  have hC := eventually_all.2 (fun j : Fin N=>(hc j).eventually_hasSum ha)
  filter_upwards [hC] with t ht τ
  let z := fun j=>(∫ y,inner ℂ (φ y) (w j y))
  have hsum := LaurentLogSeries.hasSum_finset Finset.univ
    (fun j n=>z j * pairCharacteristicTerm D slow.rate τ (fun n=>E.shiftedLogPoly (w j) i n a.1 a.2) n t)
    (fun j=>z j * (Real.exp (pairPhaseResidue D slow.rate a*Real.log (1-D*t/slow.rate)) • F j (a,t) τ))
    (fun j _=>by simpa only [pairCharacteristicTerm,Complex.real_smul,Complex.ofReal_pow] using (ht j τ).mul_left (z j))
  convert hsum using 1
  · funext n
    unfold pairCharacteristicTerm
    dsimp only

    rw [E.shiftedLogPoly_coordinates i n w hw φ hφ a.1 a.2 (hco n)]
    simp only [pairCharacteristicTerm,pairLogEval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by ring
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _=>by simp only [Complex.real_smul];ring

end MolecularGround.PairConeInitial
