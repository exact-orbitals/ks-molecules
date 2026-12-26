module

public import MolecularGround.Analysis.FiniteRank
public import MolecularGround.Analysis.L2Limit
public import MolecularGround.Statements.Potential

/-!
# Finite rank variations of a density matrix

The statement `FiniteRankVariations` follows from the same statement in an inner product space
(`Analysis/FiniteRank.lean`). The space `V` is the domain `𝒟` of the form `q`, and `H` is `L²`. The
orbitals of occupation two are rotated first, so that `q` is diagonal on them.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

/-- **Finite rank variations.** The occupied orbitals satisfy an eigenvalue equation for `q`, after
a rotation of the orbitals of occupation two, and `q` has the corresponding lower bound. -/
theorem finiteRankVariations : FiniteRankVariations := by
  intro N γ 𝒟 q hN hL hφ hsymm hmin
  have hfin : {i | γ.occupation i = 2}.Finite :=
    (γ.trace.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds two_pos)).subset
      fun i (hi : _ = _) => by simp [hi]
  let F := hfin.toFinset
  have hF : ∀ i, i ∈ F ↔ γ.occupation i = 2 := fun i => hfin.mem_toFinset
  -- the functions in `𝒟` as vectors in `L²`
  let J : 𝒟 →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) :=
    { toFun a := (hL a a.2).toLp
      map_add' a b := MemLp.toLp_add (hL a a.2) (hL b b.2)
      map_smul' c a := MemLp.toLp_const_smul c (hL a a.2) }
  have hJ : ∀ (a : 𝒟) {f : R3 → ℝ} (hf : MemLp f 2 volume),
      ⟪J a, hf.toLp f⟫_ℝ = ∫ x, (a : R3 → ℝ) x * f x := fun a _ hf =>
    (inner_eq_integral_of_ae (hL a a.2).coeFn_toLp hf.coeFn_toLp).trans
      (by simp only [Real.inner_apply])
  have hJJ : ∀ a b : 𝒟, ⟪J a, J b⟫_ℝ = ∫ x, (a : R3 → ℝ) x * (b : R3 → ℝ) x := fun a b =>
    hJ a (hL b b.2)
  let φ : ℕ → 𝒟 := fun i => if h : γ.occupation i ≠ 0 then ⟨γ.orbital i, hφ i h⟩ else 0
  have hφγ : ∀ i, γ.occupation i ≠ 0 → (φ i : R3 → ℝ) = γ.orbital i := fun i hi => by
    simp only [φ, dite_eq_left hi]
  have h : IsFiniteRankMinimizer J φ γ.occupation F (q.domRestrict₁₂ 𝒟 𝒟) :=
    { nonneg := γ.occupation_nonneg
      le_two := γ.occupation_le_two
      summable := γ.trace.summable
      mem_iff := hF
      orthonormal i j hi hj := by
        rw [hJJ, hφγ i hi, hφγ j hj, ← γ.orthonormal i j hi hj]
        simp only [Real.inner_apply]
      symm a b := hsymm a a.2 b b.2
      minimal m a b hab hadm := by
        refine hmin m (fun k => a k) (fun k => b k) (fun k => ⟨(a k).2, (b k).2⟩)
          (by simpa only [hJJ] using hab) fun f hf => ?_
        have h1 := hadm (hf.toLp f)
        rw [← real_inner_self_eq_norm_sq,
          inner_eq_integral_of_ae (𝕜 := ℝ) hf.coeFn_toLp hf.coeFn_toLp] at h1
        simp only [hJ, Real.inner_apply, ← sq] at h1
        convert h1 using 4 with i
        by_cases hi : γ.occupation i = 0
        · simp [hi]
        · rw [hφγ i hi] }
  obtain ⟨U, hU, hd⟩ := h.exists_diagonal
  have h' := h.rotated hU
  have hne : ∃ i, γ.occupation i ≠ 0 := by
    by_contra h0
    push Not at h0
    have := γ.trace.unique (hasSum_zero.congr_fun h0)
    simp at this
    omega
  obtain ⟨μ, hμ, heq, hle⟩ := h'.equations hne hd
  let φ' := rotate F U φ
  -- the rotated orbitals
  have hval : ∀ i, γ.occupation i ≠ 0 →
      (φ' i : R3 → ℝ) = rotate F U γ.orbital i := by
    intro i hi
    simp only [φ']
    by_cases hiF : i ∈ F
    · rw [rotate_mem ⟨i, hiF⟩, rotate_mem ⟨i, hiF⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hφγ j (h.ne_zero j.2)]
    · rw [rotate_notMem hiF, rotate_notMem hiF, hφγ i hi]
  let γ' : DensityMatrix ℝ N :=
    { orbital := rotate F U γ.orbital
      occupation := γ.occupation
      memLp i hi := hval i hi ▸ hL _ (φ' i).2
      orthonormal i j hi hj := by
        rw [← h'.orthonormal i j hi hj, hJJ, hval i hi, hval j hj]
        simp only [Real.inner_apply]
      occupation_nonneg := γ.occupation_nonneg
      occupation_le_two := γ.occupation_le_two
      trace := γ.trace }
  refine ⟨γ', F, fun i => q (φ' i) (φ' i), μ,
    ⟨hF, rfl, fun i hi => rotate_notMem hi, U, hU, fun i => rotate_mem i⟩, hμ,
    fun i hi a ha => ?_, fun a ha => ?_⟩
  · change q a (rotate F U γ.orbital i) = _ * ∫ x, a x * rotate F U γ.orbital i x
    rw [← hval i hi]
    exact (heq i hi ⟨a, ha⟩).trans (by rw [hJJ]; rfl)
  · have h1 := hle ⟨a, ha⟩
    rw [← real_inner_self_eq_norm_sq, hJJ, Finset.sum_congr rfl fun i hi => by
      rw [hJJ, hval i (h.ne_zero hi)]] at h1
    simp only [← sq] at h1
    exact h1

end MolecularGround
