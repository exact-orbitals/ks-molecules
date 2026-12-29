module

public import MolecularGround.Fractional.LocalPotentialEquations
public import MolecularGround.Proofs.LowestOrbital

/-! A lowest occupied orbital has a positive absolute value on every compact set. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround.Fractional.SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ}
  {g : ℕ → Fin 3 → R3 → ℝ}

/-- Some occupied orbital has the lowest energy even if the filled block is empty. -/
theorem exists_lowest (h : SolvesLocalPotentialEquations ρ v X T g F ε) (hN : 0 < N) :
    ∃ i, X.occupation i ≠ 0 ∧ ε i ≤ 0 ∧ ∀ j ∈ F, ε i ≤ ε j := by
  by_cases hF : F.Nonempty
  · obtain ⟨i, hi, hmin⟩ := F.exists_min_image ε hF
    have hn : X.occupation i ≠ 0 := by rw [(h.filled i).1 hi]; norm_num
    exact ⟨i, hn, (h.energy i hn).1, hmin⟩
  · obtain ⟨i, hi⟩ : ∃ i, X.occupation i ≠ 0 := by
      by_contra! hz
      exact hN.ne' (X.trace.unique (hasSum_zero.congr_fun hz))
    exact ⟨i, hi, (h.energy i hi).1, fun j hj => (hF ⟨j, hj⟩).elim⟩

/-- The filled spatial orbitals satisfy Bessel's inequality. -/
theorem sum_sq_integral_le (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    {a : R3 → ℝ} (ha : MemLp a 2 volume) :
    ∑ i ∈ F, (∫ x, a x * X.orbital i x) ^ 2 ≤ ∫ x, a x ^ 2 := by
  have h0 : ∀ i : F, X.occupation i ≠ 0 := fun i => by rw [(h.filled i).1 i.2]; norm_num
  have ho : Orthonormal ℝ fun i : F => (X.memLp i (h0 i)).toLp (X.orbital i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_integral_of_ae (X.memLp i (h0 i)).coeFn_toLp (X.memLp j (h0 j)).coeFn_toLp,
      X.orthonormal i j (h0 i) (h0 j)]
    simp only [Subtype.coe_inj]
  have h1 := ho.sum_inner_products_le (ha.toLp a) (s := Finset.univ)
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae ha.coeFn_toLp ha.coeFn_toLp] at h1
  rw [← Finset.sum_coe_sort]
  simp only [Real.inner_apply, sq] at h1 ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  rw [inner_eq_integral_of_ae (X.memLp i (h0 i)).coeFn_toLp ha.coeFn_toLp, Real.norm_eq_abs,
    ← sq, ← sq, sq_abs]
  simp only [Real.inner_apply, mul_comm]

private theorem locally_bounded (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) {i : ℕ} (hi : X.occupation i ≠ 0) :
    LocallyMemLp Set.univ (X.orbital i) ∞ := by
  have h0 : 0 < X.occupation i := (X.occupation_nonneg i).lt_of_ne' hi
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound (X.memLp i hi).aestronglyMeasurable.restrict
    √((X.occupation i)⁻¹ * C) ((ae_restrict_iff' hK.measurableSet).2 ?_)
  filter_upwards [h.least.1] with x hx hxK
  apply Real.abs_le_sqrt
  rw [le_inv_mul_iff₀ h0]
  simpa only [Real.norm_eq_abs, sq_abs] using
    (le_hasSum hx i fun j _ => mul_nonneg (X.occupation_nonneg j) (sq_nonneg _)).trans
      ((le_abs_self _).trans (hC x hxK))

/-- The occupied weak equations have the provider's local-Sobolev test formulation. -/
theorem isOrbitalSolution (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hc : Continuous ρ) {i : ℕ} (hi : X.occupation i ≠ 0) :
    IsOrbitalSolution v (X.orbital i) (g i) (ε i) :=
  ⟨h.gradient i hi, h.locally_bounded hc hi, fun a da ha hca =>
    h.equation i hi a da (ha.memLp_top hca) hca (ha.hasH1Gradient hca)⟩

/-- The modulus of a lowest occupied orbital solves its equation and has a
strictly positive essential lower bound on each ball. -/
theorem exists_positive_lowest (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    (hρ : Continuous ρ) (hN : 0 < N)
    (hv : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) :
    ∃ i, X.occupation i ≠ 0 ∧ ε i ≤ 0 ∧ (∀ j ∈ F, ε i ≤ ε j) ∧
      IsOrbitalSolution v (fun x => ‖X.orbital i x‖)
        (fun k x => ‖X.orbital i x‖⁻¹ * ⟪X.orbital i x, g i k x⟫_ℝ) (ε i) ∧
      ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ ‖X.orbital i x‖ := by
  obtain ⟨i, hi, hnonpos, hmin⟩ := h.exists_lowest hN
  have hsol := (h.isOrbitalSolution hρ hi).abs h.locallyIntegrable fun a da ha hc => by
    have hform := h.lower a da (ha.memLp_top hc) hc (ha.hasH1Gradient hc)
    have hB := mul_le_mul_of_nonpos_left (h.sum_sq_integral_le (ha.hasH1Gradient hc).memLp) hnonpos
    refine hB.trans (le_trans ?_ hform)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmin j hj) (sq_nonneg _)
  refine ⟨i, hi, hnonpos, hmin, hsol, hsol.exists_pos_le h.locallyIntegrable hv
    (ae_of_all _ fun x => norm_nonneg _) fun hzero => ?_⟩
  have hnorm := X.orthonormal i i hi hi
  rw [ite_eq_left rfl, integral_eq_zero_of_ae] at hnorm
  · exact zero_ne_one hnorm
  · filter_upwards [hzero] with x hx
    rw [Pi.zero_apply, norm_eq_zero] at hx
    simp [hx]

end MolecularGround.Fractional.SolvesLocalPotentialEquations
