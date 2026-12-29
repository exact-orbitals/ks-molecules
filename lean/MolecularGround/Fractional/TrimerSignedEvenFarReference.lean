module

public import MolecularGround.Fractional.TrimerSignedEvenChart
public import MolecularGround.Fractional.TrimerSignedEvenReference

/-! The exact finite reference differs from its even angular profile
by a separation-independent inverse-radius value and slope error. -/

open Set

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

theorem signedEvenReference_farError {D κ r ζ ξ a : ℝ}
    (hD : 3 ≤ D) (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) (hr : 2 * D ^ 2 ≤ r)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (ha : |a| ≤ 1) :
    let p := κ⁻¹ - 1
    let sites := EquilateralTrimer.centeredVertices D
    let T := Real.exp (-κ * (D ^ 2 / r) / 6)
    let Q := fun t => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
      (referenceDistance D r ζ (sites i) t) / carrierWeight κ p r
    let P := fun t => (T * a) * signedEvenReference κ ζ t
    let C := 720 * Real.exp 106
    |Q ξ - P ξ| ≤ C / r ∧ DifferentiableAt ℝ Q ξ ∧ |deriv Q ξ - deriv P ξ| ≤ C / r := by
  intro p sites T Q P C
  let c : Fin 3 → ℝ := fun i => a * evenSiteCoefficient i
  let U := fun i t => referenceProjection D (sites i) t ζ
  let P' := fun t => T * ∑ i, c i * Real.exp (κ * U i t)
  let A := (2 * |κ| * (3 + 1 / 6) ^ 2 + 4 * |p| * (3 + 1 / 6)) / r
  let B := 4 * (|κ| * (3 + 1 / 6) + |p|) / r
  let K := T * Real.exp (|κ| * 3) * Real.exp A * (∑ i, |c i|)
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := by nlinarith
  have hr1 : 1 ≤ r := by nlinarith
  obtain ⟨hSrc,hLarge,-,-,-,hU⟩ := signedEvenRectangle_chart hD hr hξ hζ
  have h1 : |Q ξ - P' ξ| ≤ K * A ∧ DifferentiableAt ℝ Q ξ ∧
      |deriv Q ξ - deriv P' ξ| ≤ K * (|κ| * A + B) :=
    signedReference_error_and_derivative hD0 (by nlinarith) (by norm_num) hLarge hSrc c hU
  have he : P' = P := by
    funext t
    have hRef := centeredVertex_evenReference hD0.ne' κ t ζ
    dsimp only at hRef
    simp only [P',P,U,c,Fin.sum_univ_three,← hRef]
    norm_num [evenSiteCoefficient]
    ring
  rw [he] at h1
  have hk0 : 0 ≤ κ := by linarith [hκ.1]
  have hk : |κ| ≤ 2 := by rw [abs_of_nonneg hk0]; exact hκ.2
  have hp : |p| ≤ 1 := signedEvenRectangle_power hκ
  have hAT : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hA : A ≤ 100 / r := by
    dsimp [A]
    apply div_le_div_of_nonneg_right _ hr0.le
    nlinarith [hk,hp]
  have hB : B ≤ 40 / r := by
    dsimp [B]
    apply div_le_div_of_nonneg_right _ hr0.le
    nlinarith [hk,hp]
  have hA100 : A ≤ 100 := hA.trans (div_le_self (by norm_num) hr1)
  have hT : T ≤ 1 := by
    dsimp only [T]
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have hn : 0 ≤ κ * (D ^ 2 / r) := by positivity
    linarith
  have hc (i : Fin 3) : |c i| ≤ 1 := by
    change |a * evenSiteCoefficient i| ≤ 1
    rw [abs_mul]
    have hi : |evenSiteCoefficient i| ≤ 1 := by fin_cases i <;> norm_num [evenSiteCoefficient]
    exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans ha
  have hsum : ∑ i, |c i| ≤ 3 := by
    simpa using (Finset.sum_le_sum fun i _ => hc i : (∑ i, |c i|) ≤ ∑ _i : Fin 3, (1 : ℝ))
  have hK : K ≤ 3 * Real.exp 106 := by
    have hExp : Real.exp (|κ| * 3) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by linarith)
    have H := mul_le_mul (mul_le_mul hT hExp (Real.exp_pos _).le (by norm_num))
      (Real.exp_le_exp.mpr hA100) (Real.exp_pos _).le (by positivity : 0 ≤ 1 * Real.exp 6)
    have H' := mul_le_mul H hsum (Finset.sum_nonneg fun i _ => abs_nonneg (c i))
      (by positivity : 0 ≤ 1 * Real.exp 6 * Real.exp 100)
    dsimp [K]
    convert H' using 1
    rw [one_mul,← Real.exp_add]
    norm_num
    ring
  have hAB : |κ| * A + B ≤ 240 / r := by
    have H := mul_le_mul hk hA hAT (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [H,hB,show 2 * (100 / r) + 40 / r = 240 / r by ring]
  have hA' : A ≤ 240 / r := hA.trans (div_le_div_of_nonneg_right (by norm_num) hr0.le)
  have hd (b : ℝ) (hb : 0 ≤ b) (hbl : b ≤ 240 / r) : K * b ≤ C / r := by
    refine (mul_le_mul hK hbl hb (by positivity)).trans_eq ?_
    dsimp [C]
    ring
  exact ⟨h1.1.trans (hd A hAT hA'),h1.2.1,h1.2.2.trans (hd _ (by positivity) hAB)⟩

end MolecularGround.Fractional.ReciprocalCrossing
