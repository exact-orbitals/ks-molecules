module

public import MolecularGround.Fractional.TrimerReferenceCarrier
public import MolecularGround.Fractional.TrimerNearestBarrierLaplacian

/-! A finite signed reference sum retains the per-site transverse
derivative accuracy of its radial carrier factorization. -/

open Filter Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The exact signed sum in the common radial gauge approximates its
leading profile in both value and transverse derivative. -/
theorem signedReference_error_and_derivative {D κ p r ζ ξ L : ℝ}
    (hD : 0 < D) (hr : D ^ 2 ≤ r) (hL : 0 ≤ L) (hLarge : 4 * (L + 1 / 6) ≤ r)
    (hChart : chartPoint r ξ ζ ∈ chartSource D)
    (c : Fin 3 → ℝ)
    (hU : ∀ i, |referenceProjection D (EquilateralTrimer.centeredVertices D i) ξ ζ| ≤ L) :
    let sites := EquilateralTrimer.centeredVertices D
    let T := Real.exp (-κ * (D ^ 2 / r) / 6)
    let Q := fun t => ∑ i, c i * radialSiteWeight κ p
      (referenceDistance D r ζ (sites i) t) / carrierWeight κ p r
    let P := fun t => T * ∑ i, c i * Real.exp (κ * referenceProjection D (sites i) t ζ)
    let A := (2 * |κ| * (L + 1 / 6) ^ 2 + 4 * |p| * (L + 1 / 6)) / r
    let B := 4 * (|κ| * (L + 1 / 6) + |p|) / r
    let K := T * Real.exp (|κ| * L) * Real.exp A * (∑ i, |c i|)
    |Q ξ - P ξ| ≤ K * A ∧ DifferentiableAt ℝ Q ξ ∧
      |deriv Q ξ - deriv P ξ| ≤ K * (|κ| * A + B) := by
  intro sites T Q P A B K
  have hr0 : 0 < r := (by positivity : 0 < D ^ 2).trans_le hr
  let U := fun i t => referenceProjection D (sites i) t ζ
  let W := fun i t => referenceCarrierCorrection D κ p r ζ (sites i) t
  let G := fun i t => Real.exp (κ * U i t)
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hGeom (i : Fin 3) : sites i 2 = 0 ∧ ‖sites i‖ ^ 2 = D ^ 2 / 3 :=
    centeredVertex_geometry D i
  have hsite (i : Fin 3) : |sites i 0 / D| ≤ 1 := by
    rw [abs_div,abs_of_pos hD,div_le_iff₀ hD,one_mul,← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ?_
    exact (sq_le_sq₀ (norm_nonneg (sites i)) hD.le).1 (by nlinarith [(hGeom i).2,sq_nonneg D])
  have hW (i : Fin 3) := referenceCarrierCorrection_bounds (κ := κ) (p := p) hD hr
    (hGeom i).1 (hGeom i).2 hChart hL (hU i) hLarge
  choose δ hδ hδB using fun i => (hW i).2
  have hW0 (i : Fin 3) : |W i ξ - 1| ≤ Real.exp A * A := (hW i).1
  have hδ0 (i : Fin 3) : |δ i| ≤ Real.exp A * B := by
    refine (hδB i).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    dsimp [B]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    have hp : 0 ≤ |κ| * (L + 1 / 6) + |p| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (hsite i) hp]
  have hG (i : Fin 3) : G i ξ ≤ Real.exp (|κ| * L) := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)
  have hGd (i : Fin 3) : HasDerivAt (G i) (G i ξ * (κ * (sites i 0 / D))) ξ := by
    have hu : HasDerivAt (U i) (sites i 0 / D) ξ := by
      have h := (((hasDerivAt_id ξ).const_mul (sites i 0)).add_const (sites i 1 * ζ)).div_const D
      simpa [U,referenceProjection] using h
    exact (hu.const_mul κ).exp
  let P' := fun t => ∑ i, (T * c i) * G i t
  let E := fun t => ∑ i, (T * c i) * (G i t * (W i t - 1))
  have hPP : P' = P := by
    funext t
    simp only [P',P,G,U,Finset.mul_sum]
    congr 1
    ext i
    ring
  have hNear : Q =ᶠ[𝓝 ξ] fun t => P' t + E t := by
    have hchartC : Continuous (fun t => chartPoint r t ζ) := by
      unfold chartPoint
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop
    have hρ (i : Fin 3) : ContinuousAt (referenceDistance D r ζ (sites i)) ξ := by
      unfold referenceDistance
      exact ((((crossingChart_continuous D).comp hchartC).continuousAt).sub continuousAt_const).norm
    have hρ0 (i : Fin 3) : 0 < referenceDistance D r ζ (sites i) ξ := by
      have hU' := (le_abs_self _).trans (hU i)
      have hLr : 0 < r - 2 * referenceProjection D (sites i) ξ ζ := by linarith
      have hQ := referenceDistance_sq hD (hGeom i).1 (hGeom i).2 hChart
      have hp := mul_pos hr0 hLr
      by_contra! h
      have hz : referenceDistance D r ζ (sites i) ξ = 0 :=
        le_antisymm h (norm_nonneg _)
      rw [hz] at hQ
      nlinarith [sq_nonneg D]
    have hpos : ∀ᶠ t in 𝓝 ξ, ∀ i, 0 < referenceDistance D r ζ (sites i) t :=
      Filter.eventually_all.2 fun i => tendsto_const_nhds.eventually_lt (hρ i) (hρ0 i)
    filter_upwards [hpos] with t ht'
    simp only [Q,P',E,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have H := referenceCarrier_factor (κ := κ) (p := p) (site := sites i) hr0 (ht' i)
    rw [mul_div_assoc,radialSiteWeight_eq_carrier (ht' i),H]
    dsimp [T,G,U,W]
    ring
  let a := fun i => T * c i
  let d := fun i => G i ξ * (κ * (sites i 0 / D))
  have hPd : HasDerivAt P' (∑ i, a i * d i) ξ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hGd i).const_mul (a i)
  have hEd : HasDerivAt E (∑ i, a i * (d i * (W i ξ - 1) + G i ξ * δ i)) ξ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hGd i).mul ((hδ i).sub_const 1)).const_mul (a i)
  have hQd := (hPd.add hEd).congr_of_eventuallyEq hNear
  refine ⟨?_,hQd.differentiableAt,?_⟩
  · rw [hNear.eq_of_nhds, ← hPP, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, |c i| * (T * Real.exp (|κ| * L) * Real.exp A * A) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul (hG i) (hW0 i) (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity : 0 ≤ T * |c i|)).trans_eq (by ring)
      _ = K * A := by dsimp [K]; rw [← Finset.sum_mul]; ring
  · rw [hQd.deriv, ← hPP, hPd.deriv, add_sub_cancel_left]
    have hd (i : Fin 3) : |d i| ≤ Real.exp (|κ| * L) * |κ| := by
      dsimp [d]
      rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (hG i) (mul_le_of_le_one_right (abs_nonneg _) (hsite i))
        (by positivity) (Real.exp_pos _).le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, |c i| * (T * Real.exp (|κ| * L) * Real.exp A * (|κ| * A + B)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_mul,abs_of_nonneg ht]
        refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ T * |c i|)).trans ?_
        have hGabs : |G i ξ| = G i ξ := abs_of_pos (Real.exp_pos _)
        have habs : |d i * (W i ξ - 1)| + |G i ξ * δ i| =
            |d i| * |W i ξ - 1| + G i ξ * |δ i| :=
          congrArg₂ (· + ·) (abs_mul _ _) ((abs_mul _ _).trans (congrArg (· * |δ i|) hGabs))
        rw [habs]
        have hbound := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul (hd i) (hW0 i) (abs_nonneg _) (by positivity))
            (mul_le_mul (hG i) (hδ0 i) (abs_nonneg _) (Real.exp_pos _).le))
          (by positivity : 0 ≤ T * |c i|)
        have he : T * |c i| *
              (Real.exp (|κ| * L) * |κ| * (Real.exp A * A) +
                Real.exp (|κ| * L) * (Real.exp A * B)) =
            |c i| * (T * Real.exp (|κ| * L) * Real.exp A * (|κ| * A + B)) := by ring
        exact hbound.trans_eq he
      _ = K * (|κ| * A + B) := by dsimp [K]; rw [← Finset.sum_mul]; ring

end MolecularGround.Fractional.ReciprocalCrossing
