module

public import Mathlib

/-! # Finite-dimensional Schur reduction for a compact perturbation

The I−AB / I−BA equivalence is proved directly for operators between different
Hilbert spaces. The fixed finite-dimensional range of a compact compression
can therefore be used for a determinant test. -/

@[expose] public noncomputable section

namespace MolecularGround

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem continuum_one_sub_comp_bijective (A : V →L[ℂ] H) (B : H →L[ℂ] V)
    (h : Function.Bijective (ContinuousLinearMap.id ℂ V - B.comp A)) :
    Function.Bijective (ContinuousLinearMap.id ℂ H - A.comp B) := by
  constructor
  · intro x y hxy
    change x-A (B x) = y-A (B y) at hxy
    have hb := congrArg B hxy
    rw [map_sub,map_sub] at hb
    have hb' := h.1 (show (ContinuousLinearMap.id ℂ V - B.comp A) (B x) =
      (ContinuousLinearMap.id ℂ V - B.comp A) (B y) from hb)
    rw [hb'] at hxy
    exact sub_left_inj.mp hxy
  · intro y
    obtain ⟨v,hv⟩ := h.2 (B y)
    change v-B (A v) = B y at hv
    refine ⟨y+A v, ?_⟩
    change y+A v - A (B (y+A v)) = y
    rw [map_add]
    have hh : v = B y+B (A v) := sub_eq_iff_eq_add.1 hv
    rw [← hh]
    abel

theorem continuum_one_sub_comp_isUnit_iff (A : V →L[ℂ] H) (B : H →L[ℂ] V) :
    IsUnit (1 - A.comp B) ↔ IsUnit (1 - B.comp A) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨continuum_one_sub_comp_bijective B A, continuum_one_sub_comp_bijective A B⟩


/-- A sufficiently close finite-dimensional factor J C of K reduces invertibility
of I−K to invertibility on the compressed space V. The analytic Fredholm proof
can keep V fixed and use the analytic Neumann inverse of the small-error part. -/
theorem continuum_fredholm_schur (K : H →L[ℂ] H) (J : V →L[ℂ] H) (C : H →L[ℂ] V)
    (U : (H →L[ℂ] H)ˣ) (hU : (U : H →L[ℂ] H) = 1 - (K - J.comp C)) :
    IsUnit (1-K) ↔ IsUnit (1-C.comp ((↑U⁻¹ : H →L[ℂ] H).comp J)) := by
  let R : H →L[ℂ] H := ↑U⁻¹
  let A := R.comp J
  have hUinv : (U : H →L[ℂ] H) * R = 1 := U.mul_inv
  have hfact : (1-K) = (U : H →L[ℂ] H) * (1-A.comp C) := by
    apply ContinuousLinearMap.ext
    intro x
    change x-K x = (U : H →L[ℂ] H) (x-R (J (C x)))
    rw [map_sub]
    have h := congrArg (fun T : H →L[ℂ] H => T (J (C x))) hUinv
    change (U : H →L[ℂ] H) (R (J (C x))) = J (C x) at h
    rw [h,hU]
    change x-K x = x - (K x-J (C x)) - J (C x)
    abel
  rw [hfact, U.isUnit.mul_left_iff]
  exact continuum_one_sub_comp_isUnit_iff A C


/-- Woodbury inverse for the finite-dimensional Schur reduction, with
bounded inverses on both Hilbert spaces. -/
theorem continuum_fredholm_inverse (K : H →L[ℂ] H) (J : V →L[ℂ] H) (C : H →L[ℂ] V)
    (U : (H →L[ℂ] H)ˣ) (hU : (U : H →L[ℂ] H) = 1 - (K - J.comp C))
    (W : (V →L[ℂ] V)ˣ)
    (hW : (W : V →L[ℂ] V) = 1 - C.comp ((↑U⁻¹ : H →L[ℂ] H).comp J)) :
    Ring.inverse (1-K) =
      (↑U⁻¹ : H →L[ℂ] H) +
      ((↑U⁻¹ : H →L[ℂ] H).comp J).comp
        ((↑W⁻¹ : V →L[ℂ] V).comp (C.comp (↑U⁻¹ : H →L[ℂ] H))) := by
  let R : H →L[ℂ] H := ↑U⁻¹
  let A := R.comp J
  let S : V →L[ℂ] V := ↑W⁻¹
  let X := R + A.comp (S.comp (C.comp R))
  have hUR : (U : H →L[ℂ] H) * R = 1 := U.mul_inv
  have hWS : (W : V →L[ℂ] V) * S = 1 := W.mul_inv
  have hunit : IsUnit (1-K) := (continuum_fredholm_schur K J C U hU).2 (hW ▸ W.isUnit)
  have hX : (1-K)*X = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change R x + A (S (C (R x))) - K (R x + A (S (C (R x)))) = x
    have hR := congrArg (fun T : H →L[ℂ] H => T x) hUR
    change (U : H →L[ℂ] H) (R x) = x at hR
    rw [hU] at hR
    change R x - (K (R x)-J (C (R x))) = x at hR
    let v := S (C (R x))
    have hv := congrArg (fun T : V →L[ℂ] V => T (C (R x))) hWS
    change (W : V →L[ℂ] V) v = C (R x) at hv
    rw [hW] at hv
    change v - C (A v) = C (R x) at hv
    have hA := congrArg (fun T : H →L[ℂ] H => T (J v)) hUR
    change (U : H →L[ℂ] H) (A v) = J v at hA
    rw [hU] at hA
    change A v - (K (A v)-J (C (A v))) = J v at hA
    have hJ := congrArg J hv
    rw [map_sub] at hJ
    change R x+A v-K (R x+A v)=x
    rw [map_add]
    calc
      R x+A v-(K (R x)+K (A v)) =
        (R x-(K (R x)-J (C (R x))))+(A v-(K (A v)-J (C (A v))))-
          (J (C (R x))+J (C (A v))) := by abel
      _ = x+J v-(J (C (R x))+J (C (A v))) := by rw [hR,hA]
      _ = x := by rw [sub_eq_iff_eq_add.1 hJ]; abel
  calc
    Ring.inverse (1-K) = Ring.inverse (1-K) * ((1-K)*X) := by rw [hX,mul_one]
    _ = X := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hunit,one_mul]

end MolecularGround
