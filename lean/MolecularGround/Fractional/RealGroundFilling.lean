module

public import MolecularGround.Fractional.GroundTransfer

/-!
# Real ground filling at zero Fermi level

Only the finitely many saturated orbitals can contribute negative energy.
The core lower bound extends to every finite closed-form value by L²
convergence. The occupation cap then bounds each competitor's contribution
to each negative level, without a kinetic hypothesis on the competitor.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

public section

namespace MolecularGround.Fractional.DensityMatrix

/-- A real matrix fills the negative part of a form and has any remaining
occupation at zero. Closed values on its occupied orbitals and the core
lower bound suffice even if the Fermi level is an essential threshold. -/
theorem isGround_of_zeroGauge_filling {N : ℝ} (X : DensityMatrix ℝ N)
    {v : R3 → ℝ} {F : Finset ℕ} {ε : ℕ → ℝ}
    (hF : ∀ i, i ∈ F ↔ X.occupation i = 2)
    (hε : ∀ i, X.occupation i ≠ 0 → ε i ≤ 0 ∧ (i ∉ F → ε i = 0))
    (hval : ∀ i, X.occupation i ≠ 0 → HasClosedFormValue v (X.orbital i) (ε i))
    (hlower : ∀ a : R3 → ℝ, IsTest a →
      ∑ i ∈ F, ε i * (∫ x, a x * X.orbital i x) ^ 2 ≤ potentialForm v a) :
    X.IsGround v := by
  have h2 : ∀ i ∈ F, X.occupation i = 2 := fun i => (hF i).1
  have h0 : ∀ i ∈ F, X.occupation i ≠ 0 := fun i hi => by rw [h2 i hi]; norm_num
  have hclosed : ∀ {f : R3 → ℝ} {E : ℝ}, MemLp f 2 volume → HasClosedFormValue v f E →
      ∑ i ∈ F, ε i * (∫ x, X.orbital i x * f x) ^ 2 ≤ E := by
    rintro f E hf ⟨u, hu, hL, hE⟩
    have h1 : L2Limit Set.univ u f := ⟨fun k => (hu.1 k).memLp, hf, hL, by simp, by simp⟩
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum F fun i hi =>
      ((h1.tendsto_integral_smul (X.memLp i (h0 i hi))).pow 2).const_mul (ε i)) hE fun k => ?_
    simpa only [smul_eq_mul, mul_comm (u k _)] using hlower _ (hu.1 k)
  refine ⟨∑ i ∈ F, 2 * ε i, ⟨ε, hval, ?_⟩, ?_⟩
  · rw [← Finset.sum_congr rfl fun i hi => by rw [← h2 i hi]]
    refine hasSum_sum_of_ne_finset_zero (s := F) fun i hi => ?_
    by_cases h : X.occupation i = 0
    · rw [h, zero_mul]
    · rw [(hε i h).2 hi, mul_zero]
  rintro Y E ⟨e, he, hE⟩
  refine ge_of_tendsto' hE fun s => ?_
  have h1 : ∀ j ∈ s, ∑ i ∈ F, ε i *
      (Y.occupation j * ‖∫ x, ⟪Y.orbital j x, X.orbital i x⟫_ℝ‖ ^ 2) ≤
      Y.occupation j * e j := by
    intro j _
    by_cases hj : Y.occupation j = 0
    · simp [hj]
    have h3 := mul_le_mul_of_nonneg_left (hclosed (Y.memLp j hj) (he j hj))
      (Y.occupation_nonneg j)
    refine le_of_eq_of_le ?_ h3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_comm (X.orbital i _)]
    ring
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum, mul_comm 2]
  refine mul_le_mul_of_nonpos_left ?_ (hε i (h0 i hi)).1
  simpa only [X.integral_norm_sq_orbital (h0 i hi), mul_one] using
    Y.sum_norm_integral_inner_sq_le (X.memLp i (h0 i hi)) s

end MolecularGround.Fractional.DensityMatrix
