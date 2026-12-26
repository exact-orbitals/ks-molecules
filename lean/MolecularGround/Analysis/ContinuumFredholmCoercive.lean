module

public import Mathlib

/-! Complex coercive bounded operators on a Hilbert space are invertible (Lax and Milgram). They
need not be self-adjoint. -/

open scoped NNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuum_coercive_bound (T : H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c * ‖x‖^2 ≤ (inner ℂ x (T x)).re) :
    ∀ x, ‖x‖ ≤ c⁻¹ * ‖T x‖ := by
  intro x
  by_cases hx : x=0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hi := norm_inner_le_norm (𝕜:=ℂ) x (T x)
    have hr := (le_abs_self (inner ℂ x (T x)).re).trans (Complex.abs_re_le_norm _)
    have hh : c*‖x‖^2 ≤ ‖x‖*‖T x‖ := (h x).trans (hr.trans hi)
    have hh' : c*‖x‖ ≤ ‖T x‖ := by
      apply le_of_mul_le_mul_right _ hxpos
      nlinarith
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using hh')

theorem continuum_coercive_isUnit (T : H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (h : ∀ x, c * ‖x‖^2 ≤ (inner ℂ x (T x)).re) : IsUnit T := by
  have hbound := continuum_coercive_bound T c hc h
  let C : NNReal := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hanti : AntilipschitzWith C T := T.antilipschitz_of_bound hbound
  have hclosed : IsClosed (Set.range T) := hanti.isClosed_range T.uniformContinuous
  have hadj : ∀ x, c * ‖x‖^2 ≤ (inner ℂ x (T.adjoint x)).re := by
    intro x
    rw [T.adjoint_inner_right x x]
    have hsym := congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) x (T x))
    rw [Complex.conj_re] at hsym
    rw [hsym]
    exact h x
  have hadjbound := continuum_coercive_bound T.adjoint c hc hadj
  have hker : T.adjoint.toLinearMap.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    change T.adjoint x = 0 at hx
    have hh := hadjbound x
    rw [hx,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.1 hh
  let V := T.toLinearMap.range
  letI : IsClosed (V : Set H) := hclosed
  letI : CompleteSpace V := IsClosed.completeSpace_coe
  have htop : V = ⊤ := Submodule.orthogonal_eq_bot_iff.1 (by
    change T.toLinearMap.rangeᗮ = ⊥
    rw [T.orthogonal_range,hker])
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨hanti.injective, ?_⟩
  intro x
  have hx : x ∈ V := by rw [htop]; exact Submodule.mem_top
  exact hx

end MolecularGround
