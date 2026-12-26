module
public import MolecularGround.Analysis.PairCrossGenerating
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The projected characteristic ODE with the physical
Coulomb kernel in its zeroth-order coefficient. This is the exact
equation (6) for the convergent germ, with no extra assumptions. -/
theorem SecondExpansion.exists_physicalCharacteristicODE (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) (i : ℕ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (hU : U∈({0}ᶜ:Set (Config 1))) :
    ∃ g : ℕ→PairLogPolynomial,
      (∀ n l₀ l,pairLogEval l₀ l (g n)=
        -(∫ y,inner ℂ (φ y) (E.shiftedLower i n l₀ l (pairUnit X) (pairUnit U) (oneConfig y)))) ∧
      ∃ R>0, ∀ τ t,0<t → t<R →
        let c := fun n=>E.shiftedLogPoly φ i n X U
        let d := slow.rate
        let Q := pairCrossCoulomb (pairUnit X) (pairUnit U)
        ((d-D*t)*t) • deriv (pairCharacteristicSum D d τ c) t+
          (t*(Q t-Q 0)-D*t*(slow.index:ℕ)-d*(i:ℕ)) •
            pairCharacteristicSum D d τ c t=pairCharacteristicSum D d τ g t := by
  obtain ⟨g,hg,R,hR,hode⟩ := E.exists_characteristicODE hD hC hm levels inverse hφ i hX hU
  have hX0 := (hC.isOpenCone hm).ne_zero X hX
  have hXu : pairUnit X∈C := hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX0)) _ hX
  obtain ⟨S,hS,hcross⟩ := exists_pairCrossGenerating_eq X U (hC.separated _ hXu).1
  refine ⟨g,hg,min R S,lt_min hR hS,fun τ t ht htRS=>?_⟩
  have hh := hode τ t ht (htRS.trans_le (min_le_left _ _))
  dsimp only at hh ⊢
  have hx := hcross t ht (htRS.trans_le (min_le_right _ _))
  rw [pow_two,mul_assoc,hx] at hh
  simpa only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast] using hh
end PairConeInitial
end MolecularGround
