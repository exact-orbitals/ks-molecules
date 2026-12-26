module

public import MolecularGround.Proofs.OrbitalForm

/-!
# The kinetic energy is at most the sum of the orbital energies

Let `S` be a finite set of orbitals. Remove the orbitals outside `S` from the minimizer `γ` and give
their occupation to one orbital `j`. This is a competitor for a density close to `ρ`, so the tangent
inequality and the orbital equations give `T ≤ ∑_{i ∈ S} nᵢ εᵢ + m εⱼ`, where `m` is the occupation
that was moved. It tends to zero as `S` grows (`SolvesFormEquations.kinetic_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

variable {N : ℕ} {ρ : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}

section Functional

variable {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {u u' : R3 → ℝ} {g : Fin 3 → R3 → ℝ}

lemma IsRelativeVariation.congr_ae (h : IsRelativeVariation ρ u g) (hu : u' =ᵐ[volume] u) :
    IsRelativeVariation ρ u' g where
  bounded := h.bounded.ae_eq hu.symm
  locallyIntegrable := h.locallyIntegrable
  weak := fun η hη i => by
    rw [← h.weak η hη i]
    exact integral_congr_ae (hu.mono fun x hx => by simp only [hx])
  integrable := h.integrable

/-- A bounded functional does not see null sets. -/
lemma map_congr_ae (hℓ : ∃ C, ∀ u g, IsRelativeVariation ρ u g → |ℓ u| ≤ C * variationSize ρ u g)
    (hu : u' =ᵐ[volume] u) : ℓ u' = ℓ u := by
  obtain ⟨C, hC⟩ := hℓ
  have h0 : (u' - u) =ᵐ[volume] fun _ => 0 := hu.mono fun x hx => by simp [hx]
  have h1 := hC _ _ ((IsRelativeVariation.const ρ 0).congr_ae h0)
  have h2 : variationSize ρ (u' - u) (fun _ _ => 0) = 0 := by
    simp [variationSize, eLpNorm_congr_ae h0]
  rw [h2, mul_zero, map_sub] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

end Functional

namespace SolvesFormEquations

variable {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {T : ℝ}
  {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ}

lemma ne_zero (h : SolvesFormEquations ρ ℓ γ g T F ε μ) {i : ℕ} (hi : i ∈ F) :
    γ.occupation i ≠ 0 := by
  rw [(h.mem_iff i).1 hi]
  exact two_ne_zero

/-- The sum of the orbital energies, as a finite sum. -/
lemma hasSum_energy (h : SolvesFormEquations ρ ℓ γ g T F ε μ) {p : ℕ → ℝ} {S : ℝ}
    (hp : HasSum (fun i => γ.occupation i * p i) S) :
    HasSum (fun i => γ.occupation i * (ε i * p i))
      (μ * S + ∑ i ∈ F, γ.occupation i * ((ε i - μ) * p i)) := by
  refine ((hp.mul_left μ).add (hasSum_sum_of_ne_finset_zero (s := F)
    (f := fun i => γ.occupation i * ((ε i - μ) * p i)) fun i hi => ?_)).congr_fun fun i => ?_
  · by_cases h0 : γ.occupation i = 0
    · rw [h0, zero_mul]
    · rw [(h.energy_le i h0).2 hi, sub_self, zero_mul, mul_zero]
  · ring

/-- Some orbital can take the small remaining occupations. -/
lemma exists_receiver (h : SolvesFormEquations ρ ℓ γ g T F ε μ) (h1N : 1 ≤ N) :
    ∃ j, γ.occupation j ≠ 0 ∧ ∀ᶠ S : Finset ℕ in atTop,
      γ.occupation j + (N - ∑ i ∈ S, γ.occupation i) ≤ 2 := by
  have hlim : Tendsto (fun S : Finset ℕ => (N : ℝ) - ∑ i ∈ S, γ.occupation i) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (N : ℝ))).sub γ.trace
    rwa [sub_self] at h1
  by_cases hc : ∃ j, γ.occupation j ≠ 0 ∧ j ∉ F
  · obtain ⟨j, hj, hjF⟩ := hc
    have h2 : 0 < 2 - γ.occupation j := sub_pos.2
      ((γ.occupation_le_two j).lt_of_ne fun h2 => hjF ((h.mem_iff j).2 h2))
    exact ⟨j, hj, (hlim.eventually (gt_mem_nhds h2)).mono fun S hS => by linarith⟩
  · push Not at hc
    obtain ⟨j, hj⟩ : ∃ j, γ.occupation j ≠ 0 := by
      by_contra! h0
      have := γ.trace.unique (hasSum_zero.congr_fun h0)
      simp at this
      omega
    refine ⟨j, hj, (eventually_ge_atTop F).mono fun S hS => ?_⟩
    have h3 : ∑ i ∈ S, γ.occupation i = N := HasSum.unique (hasSum_sum_of_ne_finset_zero
      fun i hi => by_contra fun h0 => hi (hS (hc i h0))) γ.trace
    rw [h3, sub_self, add_zero]
    exact γ.occupation_le_two j

/-- The density of one orbital, relative to `ρ`, as a variation, and the value of `ℓ`. -/
lemma orbital_term (hds : HasRootGradient N ρ ds) (h : SolvesFormEquations ρ ℓ γ g T F ε μ)
    {i : ℕ} (hi : γ.occupation i ≠ 0) :
    (∃ dg, IsRelativeVariation ρ (fun x => γ.orbital i x * γ.orbital i x / ρ x) dg) ∧
      ℓ (fun x => γ.orbital i x * γ.orbital i x / ρ x) =
        1 / 2 * (∫ x, ∑ a, ‖g i a x‖ ^ 2) - ε i := by
  have h1 := h.density.orbital_sq_le hi
  refine ⟨hds.exists_variation (h.gradient i hi) (h.gradient i hi) h1 h1, ?_⟩
  have h2 := h.equation i hi _ _ _ (h.gradient i hi) h1
  have h3 : ∫ x, γ.orbital i x * γ.orbital i x = 1 := by
    simpa only [Real.inner_apply, ite_true] using γ.orthonormal i i hi hi
  have h4 : ∀ a x, ‖g i a x‖ ^ 2 = g i a x * g i a x := fun a x => by
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [h3, mul_one] at h2
  simp only [h4]
  linarith

/-- **The kinetic energy is at most the sum of the orbital energies.** -/
theorem kinetic_le (hds : HasRootGradient N ρ ds) (h : SolvesFormEquations ρ ℓ γ g T F ε μ)
    (h1N : 1 ≤ N) : T ≤ μ * N + ∑ i ∈ F, γ.occupation i * (ε i - μ) := by
  classical
  obtain ⟨j, hj, hev⟩ := h.exists_receiver h1N
  have hsum := h.hasSum_energy (p := fun _ => 1) (S := N) (by simpa only [mul_one] using γ.trace)
  simp only [mul_one] at hsum
  have hlim : Tendsto (fun S : Finset ℕ => ∑ i ∈ S, γ.occupation i * ε i +
      (N - ∑ i ∈ S, γ.occupation i) * ε j) atTop
      (𝓝 (μ * N + ∑ i ∈ F, γ.occupation i * (ε i - μ))) := by
    have h1 := Tendsto.add hsum
      (((tendsto_const_nhds (x := (N : ℝ))).sub γ.trace).mul_const (ε j))
    rwa [sub_self, zero_mul, add_zero] at h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [hev, eventually_ge_atTop {j}] with S hS hjS
  have hjS : j ∈ S := hjS (Finset.mem_singleton_self j)
  set m : ℝ := N - ∑ i ∈ S, γ.occupation i with hm
  have hm0 : 0 ≤ m := sub_nonneg.2 (sum_le_hasSum S (fun i _ => γ.occupation_nonneg i) γ.trace)
  -- the competitor
  let n : ℕ → ℝ := fun i => if i ∈ S then γ.occupation i + (if i = j then m else 0) else 0
  have hn : ∀ p : ℕ → ℝ, HasSum (fun i => n i * p i) (∑ i ∈ S, γ.occupation i * p i + m * p j) :=
    fun p => by
      have h1 : ∑ i ∈ S, n i * p i = ∑ i ∈ S, γ.occupation i * p i + m * p j := by
        rw [Finset.sum_congr rfl fun i hi => show n i * p i =
          γ.occupation i * p i + if i = j then m * p i else 0 by
            simp only [n, ite_eq_left hi]
            split_ifs <;> ring, Finset.sum_add_distrib, Finset.sum_ite_eq' S j, ite_eq_left hjS]
      rw [← h1]
      exact hasSum_sum_of_ne_finset_zero fun i hi => by simp only [n, ite_eq_right hi, zero_mul]
  have hne : ∀ i, n i ≠ 0 → γ.occupation i ≠ 0 := fun i hi h0 => by
    simp only [n] at hi
    by_cases hij : i = j
    · exact hj (hij ▸ h0)
    · simp [h0, hij] at hi
  let γ' : DensityMatrix ℝ N :=
    { orbital := γ.orbital
      occupation := n
      memLp i hi := γ.memLp i (hne i hi)
      orthonormal i k hi hk := γ.orthonormal i k (hne i hi) (hne k hk)
      occupation_nonneg i := by
        simp only [n]
        split_ifs <;> linarith [γ.occupation_nonneg i]
      occupation_le_two i := by
        simp only [n]
        split_ifs with h1 h2
        · rw [h2]
          exact hS
        · linarith [γ.occupation_le_two i]
        · exact zero_le_two
      trace := by
        have h1 := hn fun _ => 1
        simp only [mul_one] at h1
        rwa [hm, add_sub_cancel] at h1 }
  -- its density is `ρ (1 + u)`
  let b : ℕ → R3 → ℝ := fun i x => γ.orbital i x * γ.orbital i x / ρ x
  have hterm := fun i hi => h.orbital_term hds (i := i) hi
  have hvar : ∀ i, ∃ dg, IsRelativeVariation ρ (fun x => γ.occupation i * b i x) dg := fun i => by
    by_cases h0 : γ.occupation i = 0
    · simp only [h0, zero_mul]
      exact ⟨_, IsRelativeVariation.const ρ 0⟩
    · exact (hterm i h0).1.elim fun _ h1 => ⟨_, h1.const_mul _⟩
  choose dg hdg using hvar
  obtain ⟨dj, hdj⟩ : ∃ dg, IsRelativeVariation ρ (b j) dg := (hterm j hj).1
  have hu := ((IsRelativeVariation.sum hds.continuous hds.pos S fun i _ => hdg i).add
    (fun x => (hds.pos x).le) (hdj.const_mul m) hds.continuous.aestronglyMeasurable).add
    (fun x => (hds.pos x).le) (IsRelativeVariation.const ρ (-1)) hds.continuous.aestronglyMeasurable
  have e1 : ∀ x, ρ x * (∑ i ∈ S, γ.occupation i * b i x + m * b j x + -1) =
      ∑ i ∈ S, γ.occupation i * ‖γ.orbital i x‖ ^ 2 + m * ‖γ.orbital j x‖ ^ 2 - ρ x := fun x => by
    have h1 : ∀ i, ρ x * b i x = ‖γ.orbital i x‖ ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_abs, sq]
      exact mul_div_cancel₀ _ (hds.pos x).ne'
    rw [mul_add, mul_add, Finset.mul_sum, mul_left_comm, h1]
    simp only [mul_left_comm (ρ x), h1]
    ring
  have i1 : ∀ i, Integrable fun x => γ.occupation i * ‖γ.orbital i x‖ ^ 2 := fun i => by
    by_cases h0 : γ.occupation i = 0
    · simp [h0]
    · exact ((γ.memLp i h0).integrable_norm_pow two_ne_zero).const_mul _
  have i2 : ∀ i, γ.occupation i ≠ 0 → ∫ x, ‖γ.orbital i x‖ ^ 2 = 1 := fun i hi => by
    simpa only [Real.inner_apply, ite_true, ← sq, Real.norm_eq_abs, sq_abs] using
      γ.orthonormal i i hi hi
  have i3 : ∀ i, ∫ x, γ.occupation i * ‖γ.orbital i x‖ ^ 2 = γ.occupation i := fun i => by
    by_cases h0 : γ.occupation i = 0
    · simp [h0]
    · rw [integral_const_mul, i2 i h0, mul_one]
  have i4 := ((γ.memLp j hj).integrable_norm_pow two_ne_zero).const_mul m
  have i5 : Integrable fun x => ∑ i ∈ S, γ.occupation i * ‖γ.orbital i x‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => i1 i
  have i6 : Integrable fun x => ∑ i ∈ S, γ.occupation i * ‖γ.orbital i x‖ ^ 2 +
    m * ‖γ.orbital j x‖ ^ 2 := i5.add i4
  have h1 := h.tangent _ _ hu (by
      simp only [e1]
      rw [integral_sub i6 hds.integrable, integral_add i5 i4,
        integral_finsetSum _ fun i _ => i1 i, integral_const_mul, i2 j hj, hds.integral]
      simp only [i3, hm]
      ring) (ae_of_all _ fun x => by
      have h2 : ∀ i, 0 ≤ b i x := fun i => div_nonneg (mul_self_nonneg _) (hds.pos x).le
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ S) => mul_nonneg (γ.occupation_nonneg i) (h2 i)
      linarith [mul_nonneg hm0 (h2 j)]) γ' _ (ae_of_all _ fun x => by
        have h2 : ρ x * (1 + (∑ i ∈ S, γ.occupation i * b i x + m * b j x + -1)) =
            ∑ i ∈ S, γ.occupation i * ‖γ.orbital i x‖ ^ 2 + m * ‖γ.orbital j x‖ ^ 2 := by
          rw [mul_add, mul_one, e1, add_sub_cancel]
        have h3 := hn fun i => ‖γ.orbital i x‖ ^ 2
        rw [← h2] at h3
        exact h3) ⟨g, fun i hi => h.gradient i (hne i hi), hn _⟩
  have h2 : ℓ (fun x => ∑ i ∈ S, γ.occupation i * b i x + m * b j x + -1) =
      ∑ i ∈ S, γ.occupation i * ℓ (b i) + m * ℓ (b j) := by
    have h3 : (fun x => ∑ i ∈ S, γ.occupation i * b i x + m * b j x + -1) =
        ∑ i ∈ S, γ.occupation i • b i + m • b j + (-1 : ℝ) • fun _ => (1 : ℝ) := by
      ext x
      simp
    rw [h3, map_add, map_add, map_sum, map_smul ℓ (-1 : ℝ), h.map_one, smul_zero, add_zero]
    simp only [map_smul, smul_eq_mul]
  have h4 : ∀ i, γ.occupation i * ℓ (b i) =
      γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2) - γ.occupation i * ε i := fun i => by
    by_cases h0 : γ.occupation i = 0
    · simp [h0]
    · rw [(hterm i h0).2, mul_sub]
  rw [h2, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_sub_distrib, (hterm j hj).2,
    mul_sub] at h1
  linarith

end SolvesFormEquations

end MolecularGround
