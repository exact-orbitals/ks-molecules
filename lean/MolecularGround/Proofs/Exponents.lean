module

public import MolecularGround.Analysis.WeightedEnergy

/-!
# The exponents of an eigenvector

`exponents Ψ` is the set of all `η` for which `e^{η · x} Ψ` is in `L²`. A finite number of exponents
near a sphere controls a weight that grows with `|x|` (`exists_cover`). So the interior of this set
contains a closed ball about `c` with the radius `τ` only if `e^{c · x + (τ + κ) |x|} Ψ` is in `L²`
for some `κ > 0` (`exists_memLp_of_sphere`), and conversely (`ball_subset_interior`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {Ψ : Spins n → Config n → ℂ}

/-- The vectors `η` for which `e^{η · x} Ψ` is in `L²`. -/
def exponents (Ψ : Spins n → Config n → ℂ) : Set (Config n) :=
  {η | ∀ σ, MemLp (fun x => Real.exp ⟪η, x⟫_ℝ • Ψ σ x) 2 volume}

/-- A weight that is at most one of finitely many admissible weights is admissible. -/
lemma memLp_exp_of_le_finset {κ : Type*} {w : Config n → ℂ} {f : Config n → ℝ}
    (hf : Continuous f) {s : Finset κ} {g : κ → Config n → ℝ}
    (hg : ∀ i ∈ s, MemLp (fun x => Real.exp (g i x) • w x) 2 volume)
    (hw : AEStronglyMeasurable w volume) {C : ℝ} (h : ∀ x, ∃ i ∈ s, f x ≤ g i x + C) :
    MemLp (fun x => Real.exp (f x) • w x) 2 volume := by
  have h1 : MemLp (fun x => ∑ i ∈ s, ‖Real.exp (g i x) • w x‖) 2 volume :=
    memLp_finsetSum s fun i hi => (hg i hi).norm
  refine h1.of_le_mul ((Real.continuous_exp.comp hf).aestronglyMeasurable.smul hw)
    (c := Real.exp C) (ae_of_all _ fun x => ?_)
  obtain ⟨i, hi, hx⟩ := h x
  have h2 : ‖Real.exp (g i x) • w x‖ ≤ ∑ i ∈ s, ‖Real.exp (g i x) • w x‖ :=
    Finset.single_le_sum (f := fun i => ‖Real.exp (g i x) • w x‖) (fun _ _ => norm_nonneg _) hi
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos C).le)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)

lemma memLp_exp_of_le {w : Config n → ℂ} {f g : Config n → ℝ} (hf : Continuous f)
    (hg : MemLp (fun x => Real.exp (g x) • w x) 2 volume) (hw : AEStronglyMeasurable w volume)
    {C : ℝ} (h : ∀ x, f x ≤ g x + C) : MemLp (fun x => Real.exp (f x) • w x) 2 volume :=
  memLp_exp_of_le_finset (s := {()}) (g := fun _ => g) hf (fun _ _ => hg) hw
    fun x => ⟨(), by simp, h x⟩

/-- **Compactness.** Let `U` be open. For every unit vector `ν` let `c + ρ ν` be in `U`, or let
`Good κ` hold near `ν` for some `κ > 0`. Then one `κ > 0` and finitely many points of `U` suffice
for all directions. -/
lemma exists_cover {U : Set (Config n)} (hU : IsOpen U) (c : Config n) (ρ : ℝ)
    {Good : ℝ → Config n → Prop} (hGood : ∀ κ κ' ν, κ' ≤ κ → Good κ ν → Good κ' ν)
    (h : ∀ ν : Config n, ‖ν‖ = 1 → c + ρ • ν ∈ U ∨ ∃ κ > 0, ∀ᶠ ν' in 𝓝 ν, ‖ν'‖ = 1 → Good κ ν') :
    ∃ κ > 0, ∃ s : Finset (Config n), (∀ η ∈ s, η ∈ U) ∧ ∀ ν : Config n, ‖ν‖ = 1 →
      Good κ ν ∨ ∃ η ∈ s, ⟪c, ν⟫_ℝ + ρ + κ ≤ ⟪η, ν⟫_ℝ := by
  classical
  have h1 : ∃ κ > 0, ∃ s : Finset (Config n), (∀ η ∈ s, η ∈ U) ∧
      ∀ ν ∈ Metric.sphere (0 : Config n) 1,
        Good κ ν ∨ ∃ η ∈ s, ⟪c, ν⟫_ℝ + ρ + κ ≤ ⟪η, ν⟫_ℝ := by
    refine (isCompact_sphere (0 : Config n) 1).induction_on
      (p := fun S => ∃ κ > 0, ∃ s : Finset (Config n), (∀ η ∈ s, η ∈ U) ∧ ∀ ν ∈ S,
        Good κ ν ∨ ∃ η ∈ s, ⟪c, ν⟫_ℝ + ρ + κ ≤ ⟪η, ν⟫_ℝ) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, ∅, by simp, by simp⟩
    · rintro S S' hS ⟨κ, hκ, s, hs, h2⟩
      exact ⟨κ, hκ, s, hs, fun ν hν => h2 ν (hS hν)⟩
    · rintro S S' ⟨κ, hκ, s, hs, h2⟩ ⟨κ', hκ', s', hs', h2'⟩
      refine ⟨min κ κ', lt_min hκ hκ', s ∪ s', fun η hη => ?_, fun ν hν => ?_⟩
      · exact (Finset.mem_union.1 hη).elim (hs η) (hs' η)
      · rcases hν with hν | hν
        · rcases h2 ν hν with h3 | ⟨η, hη, h3⟩
          · exact Or.inl (hGood _ _ _ (min_le_left _ _) h3)
          · exact Or.inr ⟨η, Finset.mem_union_left _ hη, by linarith [min_le_left κ κ']⟩
        · rcases h2' ν hν with h3 | ⟨η, hη, h3⟩
          · exact Or.inl (hGood _ _ _ (min_le_right _ _) h3)
          · exact Or.inr ⟨η, Finset.mem_union_right _ hη, by linarith [min_le_right κ κ']⟩
    · intro ν hν
      have hν1 : ‖ν‖ = 1 := by simpa using hν
      rcases h ν hν1 with h2 | ⟨κ, hκ, h2⟩
      · -- A point a little farther out.
        have h3 : Tendsto (fun κ : ℝ => c + (ρ + 2 * κ) • ν) (𝓝[>] 0) (𝓝 (c + ρ • ν)) := by
          have h4 : Continuous fun κ : ℝ => c + (ρ + 2 * κ) • ν := by fun_prop
          have h5 := h4.tendsto 0
          rw [mul_zero, add_zero] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        obtain ⟨κ, h4, hκ⟩ := ((h3.eventually (hU.mem_nhds h2)).and self_mem_nhdsWithin).exists
        have hκ : 0 < κ := hκ
        refine ⟨{ν' | ⟪c, ν'⟫_ℝ + ρ + κ < ⟪c + (ρ + 2 * κ) • ν, ν'⟫_ℝ}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_), κ, hκ,
            {c + (ρ + 2 * κ) • ν}, by simpa using h4, fun ν' hν' => Or.inr
              ⟨_, Finset.mem_singleton_self _, le_of_lt hν'⟩⟩
        simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hν1]
        linarith
      · refine ⟨{ν' | ‖ν'‖ = 1 → Good κ ν'} ∩ Metric.sphere 0 1,
          Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h2) self_mem_nhdsWithin, κ, hκ, ∅,
            by simp, fun ν' hν' => Or.inl (hν'.1 (by simpa using hν'.2))⟩
  obtain ⟨κ, hκ, s, hs, h2⟩ := h1
  exact ⟨κ, hκ, s, hs, fun ν hν => h2 ν (by simpa using hν)⟩

/-- The comparison of `exists_cover` for all vectors instead of unit vectors. -/
lemma le_inner_of_unit {c η x : Config n} (hx : x ≠ 0) {r : ℝ}
    (h : ⟪c, ‖x‖⁻¹ • x⟫_ℝ + r ≤ ⟪η, ‖x‖⁻¹ • x⟫_ℝ) : ⟪c, x⟫_ℝ + r * ‖x‖ ≤ ⟪η, x⟫_ℝ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [real_inner_smul_right, real_inner_smul_right] at h
  have h1 := mul_le_mul_of_nonneg_left h hx0.le
  rw [mul_add, mul_inv_cancel_left₀ hx0.ne', mul_inv_cancel_left₀ hx0.ne'] at h1
  linarith

/-- If a sphere about `c` lies in the interior of the set of exponents, then a weight that grows
faster than its radius is admissible. -/
lemma exists_memLp_of_sphere (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) {c : Config n} {τ : ℝ}
    (hc : c ∈ interior (exponents Ψ))
    (h : ∀ ν : Config n, ‖ν‖ = 1 → c + τ • ν ∈ interior (exponents Ψ)) : ∃ κ > 0, ∀ σ,
      MemLp (fun x => Real.exp (⟪c, x⟫_ℝ + (τ + κ) * ‖x‖) • Ψ σ x) 2 volume := by
  classical
  obtain ⟨κ, hκ, s, hs, h1⟩ := exists_cover isOpen_interior c τ (Good := fun _ _ => False)
    (fun _ _ _ _ h => h) fun ν hν => Or.inl (h ν hν)
  refine ⟨κ, hκ, fun σ => memLp_exp_of_le_finset (s := insert c s) (C := 0)
    (g := fun η x => ⟪η, x⟫_ℝ) (by fun_prop) (fun η hη => ?_) (hΨ σ) fun x => ?_⟩
  · rcases Finset.mem_insert.1 hη with rfl | hη
    · exact interior_subset hc σ
    · exact interior_subset (hs η hη) σ
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨c, Finset.mem_insert_self _ _, by simp⟩
    · have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h2 : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
      obtain ⟨η, hη, h3⟩ := (h1 _ h2).resolve_left id
      refine ⟨η, Finset.mem_insert_of_mem hη, ?_⟩
      rw [add_zero]
      exact le_inner_of_unit hx (by linarith)

/-- A weight that grows with `|x|` gives a ball of exponents. -/
lemma ball_subset_interior (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) {c : Config n} {τ : ℝ}
    (h : ∀ σ, MemLp (fun x => Real.exp (⟪c, x⟫_ℝ + τ * ‖x‖) • Ψ σ x) 2 volume) :
    Metric.ball c τ ⊆ interior (exponents Ψ) := by
  refine interior_maximal (fun η hη σ => ?_) Metric.isOpen_ball
  refine memLp_exp_of_le (C := 0) (by fun_prop) (h σ) (hΨ σ) fun x => ?_
  have h1 : ⟪η, x⟫_ℝ = ⟪c, x⟫_ℝ + ⟪η - c, x⟫_ℝ := by rw [inner_sub_left]; ring
  have h2 : ⟪η - c, x⟫_ℝ ≤ ‖η - c‖ * ‖x‖ := real_inner_le_norm _ _
  have h3 : ‖η - c‖ ≤ τ := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.1 hη).le
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
  linarith

end MolecularGround
