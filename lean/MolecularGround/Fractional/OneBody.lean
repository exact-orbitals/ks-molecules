module

public import MolecularGround.MainDefinitions

/-!
# One-body matrices at real mean electron number

The spatial occupation cap is two, as in the integer theory. The trace
can be any nonnegative real number. A zero occupation imposes no
condition on its orbital.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {𝕜 : Type} [RCLike 𝕜]

namespace DensityMatrix

variable {N : ℝ} (γ : DensityMatrix 𝕜 N)

/-- The integer-mass provider embeds without changing its orbitals or occupations. -/
def ofInteger {n : ℕ} (η : MolecularGround.DensityMatrix 𝕜 n) :
    DensityMatrix 𝕜 (n : ℝ) where
  orbital := η.orbital
  occupation := η.occupation
  memLp := η.memLp
  orthonormal := η.orthonormal
  occupation_nonneg := η.occupation_nonneg
  occupation_le_two := η.occupation_le_two
  trace := η.trace

/-- A real-trace matrix with integer trace is a matrix of the integer-mass provider. -/
def toInteger {n : ℕ} (η : DensityMatrix 𝕜 (n : ℝ)) :
    MolecularGround.DensityMatrix 𝕜 n where
  orbital := η.orbital
  occupation := η.occupation
  memLp := η.memLp
  orthonormal := η.orthonormal
  occupation_nonneg := η.occupation_nonneg
  occupation_le_two := η.occupation_le_two
  trace := η.trace

@[simp] theorem toInteger_ofInteger {n : ℕ} (η : MolecularGround.DensityMatrix 𝕜 n) :
    (ofInteger η).toInteger = η := by cases η; rfl

@[simp] theorem ofInteger_toInteger {n : ℕ} (η : DensityMatrix 𝕜 (n : ℝ)) :
    ofInteger η.toInteger = η := by cases η; rfl

include γ in
theorem trace_nonneg : 0 ≤ N := by
  rw [← γ.trace.tsum_eq]
  exact tsum_nonneg γ.occupation_nonneg

/-- The integral of the density is the trace. -/
theorem integral_density {ρ : R3 → ℝ} (hρ : γ.HasDensity ρ) : ∫ x, ρ x = N := by
  let f : ℕ → R3 → ℝ := fun i x => γ.occupation i * ‖γ.orbital i x‖ ^ 2
  have hf : ∀ i, Integrable (f i) := by
    intro i
    by_cases hi : γ.occupation i = 0
    · simp [f, hi]
    · exact ((γ.memLp i hi).integrable_norm_pow two_ne_zero).const_mul _
  have hI : ∀ i, (∫ x, ‖f i x‖) = γ.occupation i := by
    intro i
    by_cases hi : γ.occupation i = 0
    · simp [f, hi]
    · have hi' := γ.orthonormal i i hi hi
      simp only [inner_self_eq_norm_sq_to_K, ite_true, ← RCLike.ofReal_pow] at hi'
      rw [integral_ofReal] at hi'
      have hnorm : ∫ x, ‖γ.orbital i x‖ ^ 2 = 1 := by exact_mod_cast hi'
      simp only [f, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (γ.occupation_nonneg i) (sq_nonneg _)), integral_const_mul, hnorm, mul_one]
  have hS : Summable fun i => ∫ x, ‖f i x‖ := by
    simp only [hI]
    exact γ.trace.summable
  calc
    (∫ x, ρ x) = ∫ x, ∑' i, f i x := integral_congr_ae (hρ.mono fun x hx => hx.tsum_eq.symm)
    _ = ∑' i, ∫ x, f i x := (integral_tsum_of_summable_integral_norm hf hS).symm
    _ = N := by
      rw [← γ.trace.tsum_eq]
      congr 1
      funext i
      simpa only [f, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (γ.occupation_nonneg i) (sq_nonneg _))] using hI i

end DensityMatrix

end MolecularGround.Fractional
