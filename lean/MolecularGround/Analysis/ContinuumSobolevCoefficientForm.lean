module

public import MolecularGround.Analysis.SobolevSpace
public import MolecularGround.Analysis.ContinuumBoundedMultiplier

/-! A bounded matrix of Cartesian coefficients gives a bounded form on `H¹` through the values and
gradients. The integral identity below describes the form. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

abbrev ContinuumH1 := sobolevSpace ℂ
abbrev ContinuumJetIndex := Option (Fin 3)

/-- The first jet of a physical Sobolev vector, with value and Cartesian derivatives. -/
def continuumH1Jet : ContinuumJetIndex → (ContinuumH1 →L[ℂ] ContinuumL2)
  | none => sobolevEmbedding ℂ
  | some i => PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => ContinuumL2) i ∘L
    WithLp.sndL 2 ℂ ContinuumL2 (PiLp 2 fun _ : Fin 3 => ContinuumL2) ∘L
      (sobolevSpace ℂ).subtypeL

structure ContinuumBoundedCoefficients where
  value : ContinuumJetIndex → ContinuumJetIndex → R3 → ℂ
  bound : ContinuumJetIndex → ContinuumJetIndex → ℝ
  nonneg : ∀ i j, 0 ≤ bound i j
  measurable : ∀ i j, Measurable (value i j)
  norm_le : ∀ i j x, ‖value i j x‖ ≤ bound i j

def ContinuumBoundedCoefficients.multiplier (A : ContinuumBoundedCoefficients)
    (i j : ContinuumJetIndex) : ContinuumL2 →L[ℂ] ContinuumL2 :=
  continuumBoundedMultiplier (A.value i j) (A.bound i j) (A.nonneg i j)
    (A.measurable i j) (A.norm_le i j)

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuumCoefficientOperator (E : ContinuumJetIndex → (H →L[ℂ] ContinuumL2))
    (A : ContinuumBoundedCoefficients) : H →L[ℂ] H :=
  ∑ i, ∑ j, (E i).adjoint ∘L A.multiplier i j ∘L E j

theorem continuumCoefficientOperator_pairing (E : ContinuumJetIndex → (H →L[ℂ] ContinuumL2))
    (A : ContinuumBoundedCoefficients) (u v : H) :
    inner ℂ u (continuumCoefficientOperator E A v) =
      ∑ i, ∑ j, ∫ x, inner ℂ (E i u x) (A.value i j x * E j v x) := by
  unfold continuumCoefficientOperator
  simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuumBoundedMultiplier_ae (A.value i j) (A.bound i j)
    (A.nonneg i j) (A.measurable i j) (A.norm_le i j) (E j v)] with x hx
  change ((A.multiplier i j) (E j v)) x = A.value i j x*(E j v) x at hx
  rw [hx]

end General

end MolecularGround
