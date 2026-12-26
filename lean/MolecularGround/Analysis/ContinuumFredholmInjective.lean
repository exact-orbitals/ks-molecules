module
public import MolecularGround.Analysis.ContinuumFredholmLocal
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fredholm alternative for a compact perturbation, by a finite-dimensional compression. -/
theorem continuum_compact_injective_isUnit (K : H→L[ℂ] H) (hK : IsCompactOperator K)
    (hInj : Function.Injective (1-K : H→L[ℂ] H)) : IsUnit (1-K : H→L[ℂ] H) := by
  obtain ⟨P,⟨V,hV,hP⟩,_,hApprox⟩ := continuum_compact_projection_approx K hK (1/2) (by norm_num)
  letI : FiniteDimensional ℂ V := hV
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let p := P.codRestrict V hP
  let J := V.subtypeL
  let C := p.comp K
  have hJC : J.comp C=P.comp K := by ext x; rfl
  have hSmall : ‖K-J.comp C‖<1 := by rw [hJC];exact hApprox.trans_lt (by norm_num)
  let U := Units.oneSub (K-J.comp C) hSmall
  let A : V→L[ℂ] H := (↑U⁻¹ : H→L[ℂ] H).comp J
  have hFact : (1-K : H→L[ℂ] H)=(U : H→L[ℂ] H)*(1-A.comp C) := by
    apply ContinuousLinearMap.ext
    intro x
    change x-K x=(U:H→L[ℂ] H) (x-(↑U⁻¹:H→L[ℂ] H) (J (C x)))
    rw [map_sub]
    have h := congrArg (fun T : H→L[ℂ] H=>T (J (C x))) U.mul_inv
    change (U:H→L[ℂ] H) ((↑U⁻¹:H→L[ℂ] H) (J (C x)))=J (C x) at h
    rw [h]
    change x-K x=(x-(K x-J (C x)))-J (C x)
    abel
  have hD (z : V) (hz : (1-C.comp A : V→L[ℂ] V) z=0) : z=0 := by
    have hz' : z=C (A z) := sub_eq_zero.mp hz
    have hx : (1-K : H→L[ℂ] H) (A z)=0 := by
      rw [hFact]
      change (U:H→L[ℂ] H) (A z-A (C (A z)))=0
      rw [←hz',sub_self,map_zero]
    have hx0 : A z=0 := hInj (by rw [hx,map_zero])
    rw [hz',hx0,map_zero]
  have hDinj : Function.Injective (1-C.comp A : V→L[ℂ] V) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hD
    rw [map_sub,hxy,sub_self]
  have hDu : IsUnit (1-C.comp A : V→L[ℂ] V) := by
    apply (continuum_det_nonzero_isUnit _).2
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 hDinj)
  exact (continuum_fredholm_schur K J C U rfl).2 hDu

theorem continuum_preconditioned_injective_isUnit (T Q K : H→L[ℂ] H)
    (hQ : IsUnit Q) (hK : IsCompactOperator K) (hU : IsUnit (Q*T+K))
    (hInj : Function.Injective T) : IsUnit T := by
  let U := Q*T+K
  let R := Ring.inverse U
  let C := R*K
  have hC : IsCompactOperator C := hK.clm_comp R
  have hR : IsUnit R := by
    change IsUnit (Ring.inverse (Q*T+K))
    rw [←hU.unit_spec]
    rw [Ring.inverse_unit]
    exact hU.unit⁻¹.isUnit
  have hFact : (1-C : H→L[ℂ] H)=R*Q*T := by
    have hr : R*U=1 := Ring.inverse_mul_cancel _ hU
    unfold C U at *
    calc
      1-R*K=(R*(Q*T+K))-R*K := by rw [←hr]
      _ = R*Q*T := by rw [mul_add,mul_assoc,add_sub_cancel_right]
  have h : Function.Injective (1-C : H→L[ℂ] H) := by
    rw [hFact]
    exact ((ContinuousLinearMap.isUnit_iff_bijective.1 hR).1.comp (ContinuousLinearMap.isUnit_iff_bijective.1 hQ).1).comp hInj
  have hU' := continuum_compact_injective_isUnit C hC h
  rw [hFact, (hR.mul hQ).mul_left_iff] at hU'
  exact hU'

end MolecularGround
