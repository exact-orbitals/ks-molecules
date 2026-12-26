module

public import MolecularGround.Analysis.FiniteRank
public import MolecularGround.Analysis.FormChange
public import MolecularGround.Analysis.RealFormSpace

/-!
# The equations of a block of orbitals

Let `γ` be a ground state in the potential `v`, and let `φ` be one of its occupied orbitals. The
orbitals of occupation two and `φ` span a space that is invariant under the operator of `v`
(`DensityMatrix.IsGround.exists_block`). No choice of eigenvectors in this space is needed.
-/

open MeasureTheory Filter Topology UniformSpace
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

/-- The vectors of occupation two and one more occupied vector span an invariant space. -/
lemma IsFiniteRankMinimizer.block_equation {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : V →ₗ[ℝ] H} {φ : ℕ → V} {n : ℕ → ℝ}
    {F : Finset ℕ} {q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsFiniteRankMinimizer J φ n F q) {i₀ : ℕ}
    (h0 : n i₀ ≠ 0) {i : ℕ} (hi : i ∈ insert i₀ F) (a : V) :
    q a (φ i) = ∑ j ∈ insert i₀ F, ⟪J a, J (φ j)⟫_ℝ * q (φ j) (φ i) := by
  have hn : ∀ j ∈ insert i₀ F, n j ≠ 0 := fun j hj =>
    (Finset.mem_insert.1 hj).elim (fun h => h ▸ h0) h.ne_zero
  -- the part of `a` that is orthogonal to the block
  let r := a - ∑ j ∈ insert i₀ F, ⟪J a, J (φ j)⟫_ℝ • φ j
  have hr : ∀ j ∈ insert i₀ F, ⟪J r, J (φ j)⟫_ℝ = 0 := fun j hj => by
    simp only [r, map_sub, map_sum, map_smul, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_congr rfl fun k hk => by rw [h.orthonormal k j (hn k hk) (hn j hj)]]
    simp [hj]
  have h1 := h.eq_zero_of_orthogonal (hn i hi) (a := r)
    (fun j hj => by rw [real_inner_comm, hr j (Finset.mem_insert_of_mem hj)]) (hr i hi)
  simpa [r, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] using h1

/-- **The equations of a block.** Any occupied orbital `φᵢ₀` of a ground state belongs to a finite
set of occupied orbitals whose span is invariant under the operator of the potential. -/
theorem DensityMatrix.IsGround.exists_block {N : ℕ} {γ : DensityMatrix ℝ N} (d : RealFormData)
    (hG : γ.IsGround d.v) {i₀ : ℕ} (h0 : γ.occupation i₀ ≠ 0) :
    ∃ (y : ℕ → Completion d.Test) (G : Finset ℕ), i₀ ∈ G ∧ (∀ i ∈ G, γ.occupation i ≠ 0 ∧
      d.formEmbed (y i) =ᵐ[volume] γ.orbital i) ∧ ∀ i ∈ G, ∀ a,
        ⟪y i, a⟫_ℝ = ∑ j ∈ G, ⟪d.formEmbed a, d.formEmbed (y j)⟫_ℝ * ⟪y i, y j⟫_ℝ := by
  obtain ⟨E, ⟨e, he, hE⟩, hmin⟩ := hG
  choose! y hy hye using fun i hi => γ.exists_orbital_vector d hi (he i hi)
  have hy' : ∀ i, γ.occupation i ≠ 0 → d.formEmbed (y i) =ᵐ[volume] γ.orbital i := fun i hi =>
    hy i hi ▸ (γ.memLp i hi).coeFn_toLp
  have hS : HasSum (fun i => γ.occupation i * ‖y i‖ ^ 2) (E + d.shift * N) := by
    refine (hE.add (γ.trace.mul_left d.shift)).congr_fun fun i => ?_
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · rw [hye i hi]
      ring
  have hF : {i | γ.occupation i = 2}.Finite :=
    (γ.trace.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds two_pos)).subset
      fun i (hi : _ = _) => by simp [hi]
  have h : IsFiniteRankMinimizer d.formEmbed.toLinearMap y γ.occupation hF.toFinset
      (innerₗ (Completion d.Test)) :=
    { nonneg := γ.occupation_nonneg
      le_two := γ.occupation_le_two
      summable := γ.trace.summable
      mem_iff := fun _ => hF.mem_toFinset
      orthonormal := fun i j hi hj => by
        rw [← γ.orthonormal i j hi hj]
        exact inner_eq_integral_of_ae (hy' i hi) (hy' j hj)
      symm := fun a b => real_inner_comm b a
      minimal := fun m a b hab hcap => by
        obtain ⟨η, z, hz, hzS, -⟩ := γ.exists_densityMatrix_add_form d.formEmbed
          d.formEmbed_injective hy' hS hab hcap
        have h1 := hmin η _ ⟨_, fun i hi => η.hasClosedFormValue_orbital d hi (hz i hi),
          (hzS.sub (η.trace.mul_left d.shift)).congr_fun fun i => by ring⟩
        simp only [innerₗ_apply_apply]
        linarith }
  refine ⟨y, insert i₀ hF.toFinset, Finset.mem_insert_self _ _, fun i hi => ?_, fun i hi a => ?_⟩
  · have hi : γ.occupation i ≠ 0 := (Finset.mem_insert.1 hi).elim (fun h => h ▸ h0) h.ne_zero
    exact ⟨hi, hy' i hi⟩
  · have h1 := h.block_equation h0 hi a
    simp only [innerₗ_apply_apply, real_inner_comm (y i)] at h1
    exact h1

end MolecularGround
