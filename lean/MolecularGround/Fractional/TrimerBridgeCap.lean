module

public import MolecularGround.Fractional.TrimerBridgeGram

/-! A quadratic Gram bound certifies that a weighted trial frame obeys
the cap needed for the real-trace variational comparison. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : R3 → H} {G : Fin 3 → R3 → H}

/-- The Gram bound implies the dual cap on the factor as a map on `L²`. -/
theorem factor_cap_of_gram (hU : MemLp U 2 volume)
    (hGram : ∀ z : H, (∫ x, ⟪z, U x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2)
    (κ : R3 → ℝ) (hκ : MemLp κ 2 volume) :
    ‖∫ x, κ x • U x‖ ^ 2 ≤ 2 * ∫ x, κ x ^ 2 := by
  let z : H := ∫ x, κ x • U x
  let A : ℝ := ∫ x, κ x ^ 2
  let B : ℝ := ‖z‖ ^ 2
  let f : R3 → ℝ := fun x => ⟪z, U x⟫_ℝ
  have hf : MemLp f 2 volume := (innerSL ℝ z).comp_memLp' hU
  have hi : (∫ x, κ x * f x) = B := by
    calc
      _ = ⟪z, ∫ x, κ x • U x⟫_ℝ := by
        rw [← integral_inner (L2Limit.integrable_smul hκ hU)]
        simp only [real_inner_smul_right, f]
      _ = _ := real_inner_self_eq_norm_sq z
  have hc : (∫ x, κ x * f x) ^ 2 ≤ A * ∫ x, f x ^ 2 := by
    have h := real_inner_mul_inner_self_le (hκ.toLp κ) (hf.toLp f)
    rw [inner_eq_integral_of_ae hκ.coeFn_toLp hf.coeFn_toLp,
      inner_eq_integral_of_ae hκ.coeFn_toLp hκ.coeFn_toLp,
      inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp] at h
    simpa only [A, Real.inner_apply, sq] using h
  rw [hi] at hc
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hsq : B ^ 2 ≤ A * (2 * B) := hc.trans (mul_le_mul_of_nonneg_left (hGram z) hA)
  change B ≤ 2 * A
  rcases hB.eq_or_lt with hBz | hBp
  · rw [← hBz]
    positivity
  · exact (mul_le_mul_iff_left₀ hBp).1 (by nlinarith)

/-- The density, gradient cost and Gram bound construct a genuine factor
trial for the variational comparison, with no orbital postulates. -/
theorem isFactor_of_gram_bound {ρ : R3 → ℝ} {K : ℝ}
    (hU : HasH1Gradient U G) (hρ : ∀ᵐ x, ‖U x‖ ^ 2 = ρ x)
    (hK : 1 / 2 * ∑ i, ∫ x, ‖G i x‖ ^ 2 ≤ K)
    (hGram : ∀ z : H, (∫ x, ⟪z, U x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) :
    IsFactor U G ρ K :=
  ⟨hU, hρ, hK, factor_cap_of_gram hU.memLp hGram⟩

/-- The actual factor `√ρ U` can be certified by a weighted Gram bound
on the normalized trial frame `U`. -/
theorem isFactor_of_normalized_gram_bound {U : R3 → H} {ρ : R3 → ℝ} {K : ℝ}
    (hU : HasH1Gradient (fun x => √(ρ x) • U x) G)
    (hρ : ∀ x, 0 ≤ ρ x) (hUnit : ∀ᵐ x, ‖U x‖ = 1)
    (hK : 1 / 2 * ∑ i, ∫ x, ‖G i x‖ ^ 2 ≤ K)
    (hGram : ∀ z : H, (∫ x, ρ x * ⟪z, U x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2) :
    IsFactor (fun x => √(ρ x) • U x) G ρ K := by
  refine isFactor_of_gram_bound hU (hUnit.mono fun x hx => ?_) hK fun z => ?_
  · simp only [norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hρ x)]
  · simp only [real_inner_smul_right, mul_pow, Real.sq_sqrt (hρ _)]
    exact hGram z

/-- The least kinetic real-trace matrix compares against a capped trial
in any separable real Hilbert space, including the finite-rank trial. -/
theorem leastKinetic_le_bridge_factor [TopologicalSpace.SeparableSpace H] {N T K : ℝ}
    {X : DensityMatrix ℝ N} {ρ : R3 → ℝ} (hX : X.IsLeastKinetic ρ T)
    (hρ : ∫ x, ρ x = N) (hTrial : IsFactor U G ρ K) : T ≤ K := by
  obtain ⟨Y, K', hYρ, hYK, hle⟩ := exists_densityMatrix_of_factor hTrial hρ
  exact (hX.2.2 Y K' hYρ hYK).trans hle

end MolecularGround.Fractional
