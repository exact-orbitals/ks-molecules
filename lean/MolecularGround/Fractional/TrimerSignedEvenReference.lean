module

public import MolecularGround.Fractional.TrimerSignedReferenceError

/-! Stability of the signed even angular profile under perturbations of
the three actual projected ionic coefficients. -/

open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The centered signed coefficient model for the even ionic reference. -/
def evenSiteCoefficient (i : Fin 3) : ℝ := if i = 0 then 1 else -(1 / 2)

/-- Projection-coefficient errors act on the exact common-gauge leading
carrier, with bounds for both the remainder and its transverse derivative. -/
theorem signedLeading_evenCoefficient_error {D κ r ζ ξ L a η : ℝ}
    (hD : 0 < D) (hη : 0 ≤ η) (c : Fin 3 → ℝ)
    (hU : ∀ i, |referenceProjection D (EquilateralTrimer.centeredVertices D i) ξ ζ| ≤ L)
    (hc : ∀ i, |c i - a * evenSiteCoefficient i| ≤ η) :
    let sites := EquilateralTrimer.centeredVertices D
    let T := Real.exp (-κ * (D ^ 2 / r) / 6)
    let P := fun t => T * ∑ i, c i * Real.exp (κ * referenceProjection D (sites i) t ζ)
    let P₀ := fun t => (T * a) * signedEvenReference κ ζ t
    let K := 3 * T * Real.exp (|κ| * L) * η
    |P ξ - P₀ ξ| ≤ K ∧ |deriv P ξ - deriv P₀ ξ| ≤ |κ| * K := by
  intro sites T P P₀ K
  let G := fun i t => Real.exp (κ * referenceProjection D (sites i) t ζ)
  let d := fun i => c i - a * evenSiteCoefficient i
  let m := fun i => κ * (sites i 0 / D)
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hEq (t : ℝ) : P t = P₀ t + ∑ i, (T * d i) * G i t := by
    have hRef := centeredVertex_evenReference hD.ne' κ t ζ
    dsimp only at hRef
    simp only [P,P₀,d,G,Fin.sum_univ_three]
    rw [← hRef]
    norm_num [evenSiteCoefficient]
    ring
  have hG (i : Fin 3) : G i ξ ≤ Real.exp (|κ| * L) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)
  have hm (i : Fin 3) : |m i| ≤ |κ| := by
    have hGeom := (centeredVertex_geometry D i).2
    have hs : ‖sites i‖ ≤ D := (sq_le_sq₀ (norm_nonneg (sites i)) hD.le).1
      (by change ‖EquilateralTrimer.centeredVertices D i‖ ^ 2 ≤ _; nlinarith [hGeom,sq_nonneg D])
    have hi : |sites i 0 / D| ≤ 1 := by
      rw [abs_div,abs_of_pos hD,div_le_iff₀ hD,one_mul,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans hs
    rw [show m i = κ * (sites i 0 / D) from rfl,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hi
  have hGderiv (i : Fin 3) : HasDerivAt (G i) (G i ξ * m i) ξ := by
    have h : HasDerivAt (fun t => referenceProjection D (sites i) t ζ) (sites i 0 / D) ξ := by
      simpa [referenceProjection] using
        ((((hasDerivAt_id ξ).const_mul (sites i 0)).add_const (sites i 1 * ζ)).div_const D)
    exact (h.const_mul κ).exp
  have hP₀ := (signedEvenReference_deriv κ ζ ξ).const_mul (T * a)
  have hd : HasDerivAt (fun t => ∑ i, (T * d i) * G i t)
      (∑ i, (T * d i) * (G i ξ * m i)) ξ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hGderiv i).const_mul (T * d i)
  have hP := (hP₀.add hd).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  constructor
  · rw [hEq,add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, (T * η) * Real.exp (|κ| * L) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i) ht) (hG i)
          (Real.exp_pos _).le (by positivity)
      _ = K := by simp [K,nsmul_eq_mul]; ring
  · rw [hP.deriv,hP₀.deriv,add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, (T * η) * (Real.exp (|κ| * L) * |κ|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have he : |(T * d i) * (G i ξ * m i)| =
            (T * |d i|) * (G i ξ * |m i|) := by
          simp only [abs_mul,abs_of_nonneg ht]
          exact congrArg (fun q => (T * |d i|) * (q * |m i|))
            (abs_of_pos (Real.exp_pos _))
        rw [he]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hc i) ht)
          (mul_le_mul (hG i) (hm i) (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity : 0 ≤ G i ξ * |m i|) (by positivity)
      _ = |κ| * K := by simp [K,nsmul_eq_mul]; ring

end MolecularGround.Fractional.ReciprocalCrossing
