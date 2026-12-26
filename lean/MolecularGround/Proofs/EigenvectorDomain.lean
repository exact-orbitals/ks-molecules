module

public import MolecularGround.Proofs.Contacts
public import MolecularGround.Proofs.FiniteRate
public import MolecularGround.Proofs.TouchingBall

/-!
# The exponents of an eigenvector

The interior of the set of exponents of a localized eigenvector is an exponent domain
(`isExponentDomain`). A compact subset `A` of it bounds the eigenvector at once: the weight `e^f` is
admissible where `f(x) ≤ η · x` for some `η ∈ A` (`memLp_of_isCompact`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {E : ℝ} {Ψ : Spins n → Config n → ℂ}

lemma convex_exponents (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) : Convex ℝ (exponents Ψ) := by
  classical
  intro η hη η' hη' a b ha hb hab σ
  refine memLp_exp_of_le_finset (s := {η, η'}) (g := fun η x => ⟪η, x⟫_ℝ) (C := 0) (by fun_prop)
    (fun i hi => ?_) (hΨ σ) fun x => ?_
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hη σ
    · exact Finset.mem_singleton.1 hi ▸ hη' σ
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, add_zero,
    inner_add_left, real_inner_smul_left]
  rcases le_total ⟪η, x⟫_ℝ ⟪η', x⟫_ℝ with h | h
  · right
    have h1 := mul_le_mul_of_nonneg_left h ha
    have h2 : a * ⟪η', x⟫_ℝ + b * ⟪η', x⟫_ℝ = ⟪η', x⟫_ℝ := by rw [← add_mul, hab, one_mul]
    linarith
  · left
    have h1 := mul_le_mul_of_nonneg_left h hb
    have h2 : a * ⟪η, x⟫_ℝ + b * ⟪η, x⟫_ℝ = ⟪η, x⟫_ℝ := by rw [← add_mul, hab, one_mul]
    linarith

lemma inner_permute (π : Equiv.Perm (Fin n)) (x y : Config n) :
    ⟪permute π x, permute π y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← permuteL_apply, ← permuteL_apply, LinearIsometryEquiv.inner_map_map]

lemma permute_mem_exponents (hΨ : IsAntisymmetric Ψ)
    (hm : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) (π : Equiv.Perm (Fin n)) {η : Config n}
    (hη : η ∈ exponents Ψ) : permute π η ∈ exponents Ψ := by
  intro σ
  have h1 := (hη (σ ∘ ⇑π⁻¹)).comp_measurePreserving (measurePreserving_permute π⁻¹)
  have h2 : Continuous fun x => Real.exp ⟪permute π η, x⟫_ℝ := by fun_prop
  refine h1.of_le_mul (c := 1) (h2.aestronglyMeasurable.smul (hm σ)) ?_
  filter_upwards [hΨ π⁻¹ σ] with x hx
  have h3 : ⟪η, permute π⁻¹ x⟫_ℝ = ⟪permute π η, x⟫_ℝ := by
    rw [← inner_permute π]
    congr 1
    ext p
    simp [permute]
  simp only [Function.comp_apply, hx, h3, one_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π⁻¹) with h2 | h2 <;> simp [h2]

theorem isExponentDomain (hD : WeightedIdentity) (hn : 1 ≤ n) (h : IsLocalizedEigenvector mol E Ψ) :
    IsExponentDomain (interior (exponents Ψ)) where
  isOpen := isOpen_interior
  convex := (convex_exponents h.aestronglyMeasurable).interior
  zero_mem := zero_mem_interior h
  compl_nonempty := by
    by_contra h1
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h1
    obtain ⟨t, σ, h2⟩ := finite_rate hD hn h
    obtain ⟨κ, hκ, h3⟩ := exists_memLp_of_sphere h.aestronglyMeasurable (c := 0) (τ := t)
      (h1 ▸ Set.mem_univ _) fun ν _ => h1 ▸ Set.mem_univ _
    refine h2 (memLp_exp_of_le (C := 0) (by fun_prop) (h3 σ) (h.aestronglyMeasurable σ) fun x => ?_)
    rw [inner_zero_left]
    nlinarith [norm_nonneg x]
  permute_mem π x hx := by
    have h1 : permuteL π '' interior (exponents Ψ) ⊆ exponents Ψ := by
      rintro _ ⟨η, hη, rfl⟩
      rw [permuteL_apply]
      exact permute_mem_exponents h.antisymmetric h.aestronglyMeasurable π (interior_subset hη)
    have h2 := interior_maximal h1 ((permuteL π).toHomeomorph.isOpenMap _ isOpen_interior)
    exact h2 ⟨x, hx, permuteL_apply π x⟩
  larger_ball c ρ hρ hc hT := exists_larger_ball hD h hρ hc hT

/-- **Compact sets of exponents.** Let `A` be a compact set in the interior of the exponents. The
weight `e^f` is admissible on the set where `f(x) ≤ η · x` for some `η` in `A`. -/
lemma memLp_of_isCompact (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) {A : Set (Config n)}
    (hA : IsCompact A) (hAU : A ⊆ interior (exponents Ψ)) {f : Config n → ℝ} (hf : Continuous f)
    {S : Set (Config n)} (hS : ∀ x ∈ S, ∃ η ∈ A, f x ≤ ⟪η, x⟫_ℝ) (σ : Spins n) :
    MemLp (fun x => Real.exp (f x) • Ψ σ x) 2 (volume.restrict S) := by
  have h1 : ∀ η, ∃ τ > 0, η ∈ A →
      MemLp (fun x => Real.exp (⟪η, x⟫_ℝ + τ * ‖x‖) • Ψ σ x) 2 volume := by
    intro η
    by_cases hη : η ∈ A
    · obtain ⟨τ, hτ, h2⟩ := Metric.isOpen_iff.1 isOpen_interior η (hAU hη)
      obtain ⟨κ, hκ, h3⟩ := exists_memLp_of_sphere hΨ (c := η) (τ := τ / 2) (hAU hη) fun ν hν =>
        h2 (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
            Real.norm_of_nonneg (by positivity)]
          linarith)
      refine ⟨τ / 2, half_pos hτ, fun _ => ?_⟩
      refine memLp_exp_of_le (C := 0) (by fun_prop) (h3 σ) (hΨ σ) fun x => ?_
      nlinarith [norm_nonneg x]
    · exact ⟨1, one_pos, fun h => absurd h hη⟩
  choose τ hτ h1 using h1
  obtain ⟨t, htA, ht⟩ := hA.elim_nhds_subcover (fun η => Metric.ball η (τ η))
    fun η _ => Metric.ball_mem_nhds η (hτ η)
  set S' : Set (Config n) := {x | ∃ η ∈ t, f x ≤ ⟪η, x⟫_ℝ + τ η * ‖x‖} with hS'
  have h2 : S ⊆ S' := by
    intro x hx
    obtain ⟨η, hη, h2⟩ := hS x hx
    obtain ⟨η', hη', h3⟩ := Set.mem_iUnion₂.1 (ht hη)
    refine ⟨η', hη', h2.trans ?_⟩
    have h4 : ⟪η, x⟫_ℝ = ⟪η', x⟫_ℝ + ⟪η - η', x⟫_ℝ := by rw [inner_sub_left]; ring
    have h5 := real_inner_le_norm (η - η') x
    have h6 : ‖η - η'‖ ≤ τ η' := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 h3).le
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg x)
    linarith
  have h3 : IsClosed S' := by
    have h4 : S' = ⋃ η ∈ t, {x | f x ≤ ⟪η, x⟫_ℝ + τ η * ‖x‖} := by
      ext x
      simp [hS']
    rw [h4]
    exact t.finite_toSet.isClosed_biUnion fun η _ => isClosed_le hf (by fun_prop)
  have h4 : MemLp (fun x => ∑ η ∈ t, ‖Real.exp (⟪η, x⟫_ℝ + τ η * ‖x‖) • Ψ σ x‖) 2 volume :=
    memLp_finsetSum t fun η hη => (h1 η (htA η hη)).norm
  have h5 : MemLp (fun x => Real.exp (f x) • Ψ σ x) 2 (volume.restrict S') := by
    refine (h4.restrict S').of_le_mul (c := 1)
      ((Real.continuous_exp.comp hf).aestronglyMeasurable.smul (hΨ σ)).restrict
      (ae_restrict_of_forall_mem h3.measurableSet fun x hx => ?_)
    obtain ⟨η, hη, h6⟩ := hx
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun η => ‖Real.exp (⟪η, x⟫_ℝ + τ η * ‖x‖) • Ψ σ x‖) (fun _ _ => norm_nonneg _) hη)
    simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h6) (norm_nonneg _)
  exact h5.mono_measure (Measure.restrict_mono h2 le_rfl)

end MolecularGround
