module

public import Mathlib

/-!
# Weak limits in a form domain

Let `J : F → H` be a continuous linear map of Hilbert spaces, for example the embedding of a form
domain into `L²`. If `u k` is bounded in `F` and `J (u k)` converges to `J y` for an injective `J`,
then `u k` converges weakly to `y` (`tendsto_inner_of_injective`). For families of vectors with
weights the sum of the squares of the norms is lower semicontinuous (`exists_limit_of_sum_le`).
-/

open Filter Topology
open scoped InnerProductSpace

public section

namespace MolecularGround

variable {F H ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded family in a Hilbert space has a weak limit along an ultrafilter. -/
lemma exists_weakLimit_ultrafilter (𝒰 : Ultrafilter ι) {u : ι → F} {B : ℝ}
    (hb : ∀ᶠ k in 𝒰, ‖u k‖ ≤ B) : ∃ y, ∀ h, Tendsto (fun k => ⟪u k, h⟫_ℝ) 𝒰 (𝓝 ⟪y, h⟫_ℝ) := by
  let T := InnerProductSpace.toDual ℝ F
  obtain ⟨z, -, hz⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ F) B)
    |>.ultrafilter_le_nhds (𝒰.map fun k => StrongDual.toWeakDual (T (u k)))
      (le_principal_iff.2 (hb.mono fun k hk => by simpa [T] using hk))
  refine ⟨T.symm (WeakDual.toStrongDual z), fun h => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous h).tendsto z).comp hz

variable [CompleteSpace H] (J : F →L[ℝ] H)

/-- The image of a weak limit is the limit of the images. -/
lemma map_weakLimit_eq {l : Filter ι} [l.NeBot] {u : ι → F} {x : H} {y : F}
    (hu : Tendsto (fun k => J (u k)) l (𝓝 x))
    (hy : ∀ h, Tendsto (fun k => ⟪u k, h⟫_ℝ) l (𝓝 ⟪y, h⟫_ℝ)) : J y = x :=
  ext_inner_right ℝ fun h => by
    have h1 := hy (J.adjoint h)
    simp only [ContinuousLinearMap.adjoint_inner_right] at h1
    exact tendsto_nhds_unique h1 (hu.inner tendsto_const_nhds)

/-- A bounded family converges weakly if its image under an injective map converges. -/
lemma tendsto_inner_of_injective (hJ : Function.Injective J) {l : Filter ι} {u : ι → F} {y : F}
    {B : ℝ} (hb : ∀ᶠ k in l, ‖u k‖ ≤ B) (hu : Tendsto (fun k => J (u k)) l (𝓝 (J y))) (h : F) :
    Tendsto (fun k => ⟪u k, h⟫_ℝ) l (𝓝 ⟪y, h⟫_ℝ) :=
  tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => by
    obtain ⟨z, hz⟩ := exists_weakLimit_ultrafilter 𝒰 (h𝒰 hb)
    exact hJ (map_weakLimit_eq J (hu.mono_left h𝒰) hz) ▸ hz h

/-- **Lower semicontinuity.** If `J (u k i) → x i` for every `i`, and the sums `∑ wᵢ ‖u k i‖²` have
bounds with the limit `L`, then `x i = J (y i)` with `∑ wᵢ ‖y i‖² ≤ L`. -/
theorem exists_limit_of_sum_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {u : ℕ → ι → F} {x : ι → H}
    (hu : ∀ i, w i ≠ 0 → Tendsto (fun k => J (u k i)) atTop (𝓝 (x i))) {C : ℕ → ℝ} {L : ℝ}
    (hC : Tendsto C atTop (𝓝 L)) (hb : ∀ k (s : Finset ι), ∑ i ∈ s, w i * ‖u k i‖ ^ 2 ≤ C k) :
    ∃ y : ι → F, (∀ i, w i ≠ 0 → J (y i) = x i) ∧
      ∀ s : Finset ι, ∑ i ∈ s, w i * ‖y i‖ ^ 2 ≤ L := by
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h1 : ∀ i, w i ≠ 0 → ∃ y, ∀ h, Tendsto (fun k => ⟪u k i, h⟫_ℝ) 𝒰 (𝓝 ⟪y, h⟫_ℝ) :=
    fun i hi => by
      refine exists_weakLimit_ultrafilter 𝒰 (B := √((L + 1) / w i)) ?_
      filter_upwards [h𝒰 (hC.eventually (gt_mem_nhds (lt_add_one L)))] with k hk
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀' ((hw i).lt_of_ne' hi)).2 ?_)
      simpa using (hb k {i}).trans hk.le
  choose! y hy using h1
  refine ⟨y, fun i hi => map_weakLimit_eq J ((hu i hi).mono_left h𝒰) (hy i hi), fun s => ?_⟩
  have h2 : Tendsto (fun k => ∑ i ∈ s, w i * (2 * ⟪u k i, y i⟫_ℝ - ‖y i‖ ^ 2)) 𝒰
      (𝓝 (∑ i ∈ s, w i * ‖y i‖ ^ 2)) := tendsto_finsetSum _ fun i _ => by
    by_cases hi : w i = 0
    · simp [hi]
    have h3 := (((hy i hi (y i)).const_mul 2).sub_const (‖y i‖ ^ 2)).const_mul (w i)
    rwa [real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] at h3
  refine le_of_tendsto_of_tendsto' h2 (hC.mono_left h𝒰) fun k =>
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)).trans (hb k s)
  nlinarith [sq_nonneg ‖u k i - y i‖, norm_sub_sq_real (u k i) (y i)]

end MolecularGround
