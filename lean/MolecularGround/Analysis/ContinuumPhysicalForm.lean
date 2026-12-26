module

public import MolecularGround.Analysis.ContinuumPotentialMultiplier
public import MolecularGround.Analysis.ContinuumPhysicalContourCoefficients

/-! The real Coulomb form as a bounded form on `H¹`, and its correction on the exterior of a contour.
The potential of the nuclei is a bounded multiplier by Hardy's inequality. The correction has
bounded Cartesian coefficients and is zero near the nuclei. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuumRealCoulombForm (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2) (E : ℂ) : H →L[ℂ] H :=
  (1/2:ℂ) • (∑ i : Fin 3, (J (some i)).adjoint ∘L J (some i)) -
    (J none).adjoint ∘L W - E • ((J none).adjoint ∘L J none)

/-- The real Coulomb form with a complex energy, on a Hilbert space with the first jet of `H¹`. -/
theorem continuumRealCoulombForm_pairing (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (E : ℂ) (u v : H) :
    inner ℂ u (continuumRealCoulombForm J W E v) =
      (1/2:ℂ)*(∑ i : Fin 3,∫ x, inner ℂ (J (some i) u x) (J (some i) v x)) -
        (∫ x, inner ℂ (J none u x) (mol.potential x • J none v x)) -
        E*(∫ x,inner ℂ (J none u x) (J none v x)) := by
  unfold continuumRealCoulombForm
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,inner_smul_right,
    inner_sub_right,inner_sum,ContinuousLinearMap.adjoint_inner_right]
  have hpot : inner ℂ (J none u) (W v) =
      ∫ x,inner ℂ (J none u x) (mol.potential x • J none v x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW v] with x hx
    rw [hx]
  simp_rw [hpot,L2.inner_def]

def continuumTotalContourForm (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2) (E : ℂ) (A : ContinuumBoundedCoefficients) :
    H →L[ℂ] H :=
  continuumRealCoulombForm J W E + continuumCoefficientOperator J A

/-- Exact integral representation of physical real form plus bounded Cartesian
jet correction. For the contour correction A use the exterior matrix
in ContinuumPhysicalContourCoefficients. -/
theorem continuumTotalContourForm_pairing
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) :
    inner ℂ u (continuumTotalContourForm J W E A v) =
      (1/2:ℂ)*(∑ i : Fin 3,∫ x, inner ℂ (J (some i) u x) (J (some i) v x)) -
        (∫ x, inner ℂ (J none u x) (mol.potential x • J none v x)) -
        E*(∫ x,inner ℂ (J none u x) (J none v x)) +
        ∑ i,∑ j,∫ x,inner ℂ (J i u x) (A.value i j x * J j v x) := by
  unfold continuumTotalContourForm
  rw [ContinuousLinearMap.add_apply,inner_add_right,
    continuumRealCoulombForm_pairing J W mol hW E u v,
    continuumCoefficientOperator_pairing J A u v]

end Generic

end MolecularGround
