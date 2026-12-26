module

public import MolecularGround.Analysis.ContinuumFredholmReduction
public import MolecularGround.Analysis.ContinuumBoundedResolvent

/-! Bounded inverse transfer from a real coercive shifted form to the
nonreal physical energy form via I−AB / I−BA. This is the operator-theoretic
base point for the physical contour deformation. -/

open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Resolvent invertibility on the full form dual, not only L² sources,
provided the shifted real form is invertible and its L² inverse is the given B. -/
theorem continuumFormResolvent_isUnit (T : V →L[ℂ] V) (hT : IsUnit T)
    (J : V →L[ℂ] H) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : B=J ∘L (Ring.inverse T) ∘L J.adjoint)
    (w : ℂ) (hw : w.im≠0) :
    IsUnit (T-w • (J.adjoint ∘L J)) := by
  let A : H →L[ℂ] V := w • ((Ring.inverse T) ∘L J.adjoint)
  have hf : T-w • (J.adjoint ∘L J) = T * (1-A.comp J) := by
    ext1 u
    change T u-w • J.adjoint (J u) = T (u-A (J u))
    rw [map_sub]
    change T u-w • J.adjoint (J u) = T u-T (w • (Ring.inverse T) (J.adjoint (J u)))
    rw [map_smul]
    have hi := congrArg (fun L : V →L[ℂ] V => L (J.adjoint (J u))) (Ring.mul_inverse_cancel _ hT)
    change T ((Ring.inverse T) (J.adjoint (J u))) = J.adjoint (J u) at hi
    rw [hi]
  have hAJ : J.comp A = w • B := by
    ext1 u
    change J (w • (Ring.inverse T) (J.adjoint u)) = w • B u
    rw [map_smul,h]
    rfl
  have hden : IsUnit (1-J.comp A) := by
    rw [hAJ]
    change IsUnit (continuumDenominator B w)
    exact ContinuousLinearMap.isUnit_iff_bijective.2 (continuumDenominator_bijective B hB w hw)
  rw [hf,hT.mul_left_iff]
  exact (continuum_one_sub_comp_isUnit_iff A J).2 hden

end MolecularGround
