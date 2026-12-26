module

public import MolecularGround.Analysis.ContinuumPairings

/-! # The resolvent near the energy zero

Let `B = (h + c)⁻¹`, `S = 1 - c B` and `A_t = t (h - i t)⁻¹`. If zero is not an eigenvalue, `S` has
dense range. The resolvent bound gives `‖A_t‖ ≤ 1`, and on the range of `S` the resolvent identity
gives `A_t S = t B + i t A_t B`. So `A_t` tends to zero strongly as `t ↓ 0`.
-/

open Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniformly bounded operators that tend to zero on a range also tend to zero
on its closure. -/
theorem strong_zero_on_closure_range {α : Type*} {l : Filter α}
    (S : H →L[ℂ] H)
    (A : α → H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ a in l, ‖A a‖ ≤ C)
    (h : ∀ x, Tendsto (fun a => A a (S x)) l (𝓝 0)) (y : H)
    (hy : y ∈ closure (Set.range S)) :
    Tendsto (fun a => A a y) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, ⟨x, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 hy (ε / (2 * (C + 1))) (by positivity)
  have hh := (Metric.tendsto_nhds.1 (h x)) (ε / 2) (by positivity)
  filter_upwards [hbound, hh] with a ha hx
  have hzy : ‖y - S x‖ < ε / (2 * (C + 1)) := by
    simpa [dist_comm, dist_eq_norm] using hz
  have h2 : ‖A a (S x)‖ < ε / 2 := by simpa [dist_eq_norm] using hx
  have h3 : ‖A a (y - S x)‖ ≤ C * ‖y - S x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [dist_zero_right]
  calc
    _ = ‖A a (y - S x) + A a (S x)‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖A a (y - S x)‖ + ‖A a (S x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - S x‖ + ‖A a (S x)‖ := by gcongr
    _ < ε := by
      have hzy' := (lt_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).1 hzy
      nlinarith [norm_nonneg (y - S x)]

/-- Uniformly bounded operators that tend to zero on a dense range tend strongly to zero. -/
theorem strong_zero_of_denseRange {α : Type*} {l : Filter α}
    (S : H →L[ℂ] H) (hS : DenseRange S)
    (A : α → H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ a in l, ‖A a‖ ≤ C)
    (h : ∀ x, Tendsto (fun a => A a (S x)) l (𝓝 0)) (y : H) :
    Tendsto (fun a => A a y) l (𝓝 0) :=
  strong_zero_on_closure_range S A C hC hbound h y (hS y)

/-- Threshold convergence from bounded resolvent relations on a dense range.
No spectral measure or unbounded functional calculus is used. -/
theorem continuum_threshold_limit (B S : H →L[ℂ] H) (hS : DenseRange S)
    (A : ℝ → H →L[ℂ] H) (hbound : ∀ t > 0, ‖A t‖ ≤ 1)
    (hres : ∀ t > 0, ∀ x, A t (S x) =
      (t : ℂ) • B x + ((t : ℂ) * Complex.I) • A t (B x))
    (y : H) : Tendsto (fun t => A t y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine strong_zero_of_denseRange S hS A 1 (by norm_num) ?_ ?_ y
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht
  · intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : Set.Iio (ε / (2 * (‖B x‖ + 1))) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht'
    have ht0 : 0 < t := ht
    have ht1 : t < ε / (2 * (‖B x‖ + 1)) := ht'
    have hb : ‖A t (B x)‖ ≤ ‖B x‖ := by
      calc
        _ ≤ ‖A t‖ * ‖B x‖ := (A t).le_opNorm _
        _ ≤ 1 * ‖B x‖ := mul_le_mul_of_nonneg_right (hbound t ht0) (norm_nonneg _)
        _ = _ := one_mul _
    rw [dist_zero_right, hres t ht0 x]
    calc
      _ ≤ ‖(t : ℂ) • B x‖ + ‖((t : ℂ) * Complex.I) • A t (B x)‖ := norm_add_le _ _
      _ ≤ t * ‖B x‖ + t * ‖B x‖ := by
        simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_mul,
          Complex.norm_I, mul_one]
        gcongr
      _ < ε := by
        have hh := (lt_div_iff₀ (show 0 < 2 * (‖B x‖ + 1) by positivity)).1 ht1
        nlinarith


/-- For a bounded self-adjoint operator, injectivity implies dense range.
This discharges the dense-range condition of the threshold limit from absence of a zero
eigenvector once (S=1-cB) has been constructed. -/
theorem continuum_denseRange_of_selfAdjoint_injective [CompleteSpace H]
    (S : H →L[ℂ] H) (hself : IsSelfAdjoint S) (hinj : Function.Injective S) :
    DenseRange S := by
  let K := S.toLinearMap.range
  have hK : Kᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have h := (Submodule.mem_orthogonal K y).1 hy (S (S y)) ⟨S y, rfl⟩
    rw [← S.adjoint_inner_right, hself.adjoint_eq, inner_self_eq_zero] at h
    exact hinj (by simpa using h)
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hK]
    simp
  intro y
  have hy : y ∈ K.topologicalClosure := by rw [htop]; simp
  exact (show y ∈ closure (K : Set H) by
    rwa [← Submodule.topologicalClosure_coe])

end MolecularGround
