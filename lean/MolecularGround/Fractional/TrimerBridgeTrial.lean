module

public import MolecularGround.Fractional.TrimerBridgeGram
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A finite-rank trial with the overlap used in the reviewed trimer
bridge comparison. -/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

abbrev BridgeTrialSpace := EuclideanSpace ℝ (Fin 3 ⊕ Unit)

/-- Three unit vectors with common off-diagonal overlap `c`. -/
def bridgeTrialSite (c : ℝ) (i : Fin 3) : BridgeTrialSpace :=
  √(1 - c) • EuclideanSpace.single (Sum.inl i) 1 +
    √c • EuclideanSpace.single (Sum.inr ()) 1

/-- Exact Gram entries of the trial site frame. -/
theorem inner_bridgeTrialSite {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (i j : Fin 3) :
    ⟪bridgeTrialSite c i, bridgeTrialSite c j⟫_ℝ = if i = j then 1 else c := by
  classical
  have hSingle (k l : Fin 3 ⊕ Unit) :
      ⟪(EuclideanSpace.single k 1 : BridgeTrialSpace), EuclideanSpace.single l 1⟫_ℝ =
        if k = l then 1 else 0 := by
    simp_rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  simp only [bridgeTrialSite, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hSingle]
  by_cases hij : i = j
  · subst j
    simp [← sq, Real.sq_sqrt (sub_nonneg.mpr h1), Real.sq_sqrt h0]
  · simp [hij, ← sq, Real.sq_sqrt h0]

private theorem bridgeTrial_sum_norm_sq {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (a : Fin 3 → ℝ) :
    ‖∑ i, a i • bridgeTrialSite c i‖ ^ 2 =
      (1 - c) * ∑ i, a i ^ 2 + c * (∑ i, a i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_bridgeTrialSite h0 h1]
  norm_num
  ring

/-- The frame contraction is bounded by `1+2c`, equal to 1.98 at the
reviewed overlap 0.49. -/
theorem bridgeTrial_discreteGram_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (z : BridgeTrialSpace) :
    ∑ i, ⟪z, bridgeTrialSite c i⟫_ℝ ^ 2 ≤ (1 + 2 * c) * ‖z‖ ^ 2 := by
  let a : Fin 3 → ℝ := fun i => ⟪z, bridgeTrialSite c i⟫_ℝ
  let A : ℝ := ∑ i, a i ^ 2
  let B : BridgeTrialSpace := ∑ i, a i • bridgeTrialSite c i
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : (∑ i, a i) ^ 2 ≤ 3 * A := by
    simp only [A, Fin.sum_univ_three]
    nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 1 - a 2), sq_nonneg (a 2 - a 0)]
  have hB : ‖B‖ ^ 2 ≤ (1 + 2 * c) * A := by
    rw [show B = ∑ i, a i • bridgeTrialSite c i from rfl, bridgeTrial_sum_norm_sq h0 h1]
    change (1 - c) * A + c * (∑ i, a i) ^ 2 ≤ (1 + 2 * c) * A
    nlinarith [mul_le_mul_of_nonneg_left hsum h0]
  have hinner : ⟪z, B⟫_ℝ = A := by
    change ⟪z, ∑ i, a i • bridgeTrialSite c i⟫_ℝ = ∑ i, a i ^ 2
    simp only [inner_sum, real_inner_smul_right, a, pow_two]
  have hC : A ≤ ‖z‖ * ‖B‖ := hinner ▸ real_inner_le_norm z B
  change A ≤ (1 + 2 * c) * ‖z‖ ^ 2
  by_cases hAz : A = 0
  · rw [hAz]
    positivity
  have hsq : A ^ 2 ≤ ‖z‖ ^ 2 * ((1 + 2 * c) * A) := by
    calc
      _ ≤ (‖z‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ hA hC 2
      _ = ‖z‖ ^ 2 * ‖B‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne hA (Ne.symm hAz))).1 (by nlinarith)

/-- The explicit trial numerator weighted by the exponential site tails. -/
def bridgeTrialNumerator {D : ℝ} (g : EquilateralTrimer D) (x : R3) : BridgeTrialSpace :=
  ∑ i, Real.exp (-dist x (g.position i)) • bridgeTrialSite (49 / 100) i

/-- The normalized trial is everywhere defined. -/
theorem bridgeTrialNumerator_ne_zero {D : ℝ} (g : EquilateralTrimer D) (x : R3) :
    bridgeTrialNumerator g x ≠ 0 := by
  let a (i : Fin 3) := Real.exp (-dist x (g.position i))
  have hsum : 0 < ∑ i, a i ^ 2 := Finset.sum_pos
    (fun i _ => pow_pos (Real.exp_pos _) _) Finset.univ_nonempty
  have hnorm : 0 < ‖bridgeTrialNumerator g x‖ ^ 2 := by
    change 0 < ‖∑ i, a i • bridgeTrialSite (49 / 100) i‖ ^ 2
    rw [bridgeTrial_sum_norm_sq (by norm_num) (by norm_num)]
    positivity
  exact fun hn => by simp [hn] at hnorm

/-- The reviewed trial constant leaves a strict gap below the two-bridge
lower coefficient. -/
theorem bridge_trial_constant_margin :
    3 * (1 - (49 / 100 : ℝ) ^ 2) * (Real.pi - 2 * (1 - (1 + 49 / 100)⁻¹ ^ 2)) <
      4657 / 1000 ∧ (4657 / 1000 : ℝ) < 16 / Real.pi := by
  constructor
  · have hp := Real.pi_lt_d4
    norm_num at *
    linarith
  · apply (lt_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_d4]

end MolecularGround.Fractional
