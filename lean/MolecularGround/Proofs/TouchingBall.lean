module

public import MolecularGround.Proofs.ConeIntegral

/-!
# A touching ball has a radial normal

Let `U` be the interior of the set of exponents of a localized eigenvector, and let the ball about
`c` with the radius `ρ` lie in `U`. If no point where it touches the boundary of `U` lies in the
direction `±c`, and if every electron with `cⱼ ≠ 0` moves in all these directions, then a larger
ball about `c` lies in `U` (`exists_larger_ball`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {mol : Molecule} {E : ℝ} {Ψ : Spins n → Config n → ℂ}

lemma IsLocalizedEigenvector.aestronglyMeasurable (h : IsLocalizedEigenvector mol E Ψ)
    (σ : Spins n) : AEStronglyMeasurable (Ψ σ) volume := by
  obtain ⟨g, hg⟩ := (h.solution σ).memH1
  exact hg.memLp.aestronglyMeasurable

/-- Zero is an interior exponent, because an eigenvector decays exponentially. -/
lemma zero_mem_interior (h : IsLocalizedEigenvector mol E Ψ) :
    0 ∈ interior (exponents Ψ) := by
  choose b hb hb' using fun σ => (h.solution σ).decay
  have h1 : ∃ t > 0, ∀ σ, t ≤ b σ := by
    obtain ⟨σ, hσ⟩ := Finite.exists_min b
    exact ⟨b σ, hb σ, hσ⟩
  obtain ⟨t, ht, h2⟩ := h1
  refine ball_subset_interior (c := 0) (τ := t) h.aestronglyMeasurable (fun σ => ?_)
    (Metric.mem_ball_self ht)
  refine memLp_exp_of_le (C := 0) (by fun_prop) (hb' σ) (h.aestronglyMeasurable σ) fun x => ?_
  have := mul_le_mul_of_nonneg_right (h2 σ) (norm_nonneg x)
  rw [inner_zero_left]
  linarith

lemma IsAway.mono {c x : Config n} {κ κ' : ℝ} (h : κ' ≤ κ) (hx : IsAway c κ x) :
    IsAway c κ' x := by
  refine ⟨hx.1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), fun j hj => ?_⟩
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans (hx.2 j hj)

lemma IsAway.of_unit {c x : Config n} {κ : ℝ} (h : IsAway c κ (‖x‖⁻¹ • x)) (hx : x ≠ 0) :
    IsAway c κ x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨h1, h2⟩ := h
  have h3 : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  rw [real_inner_smul_right, h3] at h1
  refine ⟨?_, fun j hj => ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    have h5 : (‖x‖⁻¹ * ⟪c, x⟫_ℝ) ^ 2 * ‖x‖ ^ 2 = ⟪c, x⟫_ℝ ^ 2 := by field_simp
    rw [h5] at h4
    linarith
  · have h4 := h2 j hj
    have h5 : pos (‖x‖⁻¹ • x) j = ‖x‖⁻¹ • pos x j := rfl
    rw [h3, h5, norm_smul, norm_inv, norm_norm, mul_one, ← div_eq_inv_mul, le_div_iff₀ hx0] at h4
    exact h4

/-- Near a direction that is not `±c` and in which the electrons with `cⱼ ≠ 0` move. -/
lemma eventually_isAway {c ν : Config n} (h1 : ⟪c, ν⟫_ℝ ^ 2 < ‖c‖ ^ 2)
    (h2 : ∀ j, pos c j ≠ 0 → pos ν j ≠ 0) :
    ∃ κ > 0, ∀ᶠ ν' in 𝓝 ν, ‖ν'‖ = 1 → IsAway c κ ν' := by
  have h3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ < ‖c‖ ^ 2 - ⟪c, ν⟫_ℝ ^ 2 :=
    (eventually_lt_nhds (sub_pos.2 h1)).filter_mono nhdsWithin_le_nhds
  have h4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ j, pos c j ≠ 0 → κ < ‖pos ν j‖ := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : pos c j = 0
    · exact Eventually.of_forall fun κ h => absurd hj h
    · exact ((eventually_lt_nhds (norm_pos_iff.2 (h2 j hj))).filter_mono
        nhdsWithin_le_nhds).mono fun κ h _ => h
  obtain ⟨κ, ⟨h5, h6⟩, hκ⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
  refine ⟨κ, hκ, ?_⟩
  have h7 : ∀ᶠ ν' in 𝓝 ν, κ < ‖c‖ ^ 2 - ⟪c, ν'⟫_ℝ ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds h5
  have h8 : ∀ᶠ ν' in 𝓝 ν, ∀ j, pos c j ≠ 0 → κ < ‖pos ν' j‖ := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : pos c j = 0
    · exact Eventually.of_forall fun κ h => absurd hj h
    · have h9 : Continuous fun ν' : Config n => ‖pos ν' j‖ := (posL j).continuous.norm
      filter_upwards [(isOpen_lt continuous_const h9).mem_nhds (h6 j hj)] with ν' h _ using h
  filter_upwards [h7, h8] with ν' h9 h10 h11
  refine ⟨?_, fun j hj => ?_⟩
  · rw [h11]
    linarith
  · rw [h11, mul_one]
    exact (h10 j hj).le

/-- **A touching ball has a radial normal.** If the ball about `c` with the radius `ρ` lies in the
interior of the set of exponents, and if it touches the boundary only in directions `ν` that are not
`±c` and in which every electron with `cⱼ ≠ 0` moves, then a larger ball lies in the interior. -/
theorem exists_larger_ball (hD : WeightedIdentity) (h : IsLocalizedEigenvector mol E Ψ)
    {c : Config n} {ρ : ℝ} (hρ : 0 < ρ) (hc : Metric.ball c ρ ⊆ interior (exponents Ψ))
    (hT : ∀ ν : Config n, ‖ν‖ = 1 → c + ρ • ν ∉ interior (exponents Ψ) →
      ⟪c, ν⟫_ℝ ^ 2 < ‖c‖ ^ 2 ∧ ∀ j, pos c j ≠ 0 → pos ν j ≠ 0) :
    ∃ ρ' > ρ, Metric.ball c ρ' ⊆ interior (exponents Ψ) := by
  classical
  have hm := h.aestronglyMeasurable
  choose g hg using fun σ => (h.solution σ).exists_isH2Solution
  obtain ⟨κ, hκ, P, hP, hcov⟩ := exists_cover isOpen_interior c ρ (Good := IsAway c)
    (fun κ κ' ν hκ hν => hν.mono hκ) fun ν hν => by
      by_cases h1 : c + ρ • ν ∈ interior (exponents Ψ)
      · exact Or.inl h1
      · exact Or.inr (eventually_isAway (hT ν hν h1).1 (hT ν hν h1).2)
  obtain ⟨γ, hγ0, hγ1, R, hR, B, hB⟩ := exists_integral_bound hD h.antisymmetric hg c hρ hκ
    (P := insert 0 P) (fun η hη => by
      rcases Finset.mem_insert.1 hη with rfl | hη
      · exact interior_subset (zero_mem_interior h)
      · exact interior_subset (hP η hη)) (Finset.mem_insert_self _ _) fun x hx => by
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx ⟨by simp, fun j _ => by simp⟩
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    obtain ⟨η, hη, h2⟩ := (hcov _ h1).resolve_left fun h2 => hx (h2.of_unit hx0)
    exact ⟨η, Finset.mem_insert_of_mem hη, le_inner_of_unit hx0 (by linarith)⟩
  have hR0 : 0 < R := by linarith
  -- The sequence of weights.
  have hq : ∀ k : ℕ, 0 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) ∧
      (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) < 1 ∧
      1 / 2 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) := by
    intro k
    have h1 : (0 : ℝ) < (k + 1 : ℕ) + 1 := by positivity
    refine ⟨by positivity, by rw [div_lt_one h1]; linarith, ?_⟩
    rw [div_le_div_iff₀ zero_lt_two h1]
    push_cast
    linarith [k.cast_nonneg (α := ℝ)]
  let s : ℕ → SoftSlope ρ := fun k =>
    { τ := ρ * (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1))
      γ := γ
      μ := ((k + 1 : ℕ) : ℝ)
      τ_nonneg := mul_nonneg hρ.le (hq k).1
      τ_le := mul_le_of_le_one_right hρ.le (hq k).2.1.le
      γ_nonneg := hγ0.le
      γ_le := hγ1
      μ_pos := by positivity }
  have hτ : ∀ k, (s k).τ < ρ := fun k => mul_lt_of_lt_one_right hρ (hq k).2.1
  have hs : ∀ k σ, MemLp (fun x => Real.exp (coneWeight c R (s k) x) • Ψ σ x) 2 volume := by
    intro k
    obtain ⟨κ', hκ', h1⟩ := exists_memLp_of_sphere (τ := (s k).τ) hm
      (hc (Metric.mem_ball_self hρ)) fun ν hν => hc (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one,
          Real.norm_of_nonneg (s k).τ_nonneg]
        exact hτ k)
    refine fun σ => memLp_exp_of_le (C := (s k).τ * R + R * ((s k).γ * (s k).μ))
      (contDiff_coneWeight c R (s k)).continuous (h1 σ) (hm σ) fun x => ?_
    have h2 := (coneWeight_le c hR0 (s k) x).trans (add_le_add_right (min_le_right _ _) _)
    have h3 := mul_nonneg hκ'.le (norm_nonneg x)
    linarith
  have hbd := fun k => hB (s k) rfl (by
    have := mul_le_mul_of_nonneg_left (hq k).2.2 hρ.le
    change ρ / 2 ≤ ρ * _
    linarith) (hs k)
  -- The limit.
  have hlim : ∀ x : Config n, Tendsto (fun k => halfWeight c R (s k) x) atTop
      (𝓝 (⟪c, x⟫_ℝ + R * (ρ * softNorm (R⁻¹ • x) + γ * softNorm (R⁻¹ • x)) +
        -(1 / 2) * Real.log (softNorm (R⁻¹ • x)))) := by
    intro x
    set N := softNorm (R⁻¹ • x) with hN
    have t1 : ∀ r : ℝ, Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + r)) atTop (𝓝 1) :=
      fun r => (tendsto_natCast_div_add_atTop r).comp (tendsto_add_atTop_nat 1)
    have t2 : Tendsto (fun k : ℕ => ρ * (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1)) * N +
        γ * (N * (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + N)))) atTop (𝓝 (ρ * 1 * N + γ * (N * 1))) :=
      (((t1 1).const_mul ρ).mul_const N).add (((t1 N).const_mul N).const_mul γ)
    rw [mul_one, mul_one] at t2
    refine ((t2.const_mul R).const_add _ |>.add_const _).congr fun k => ?_
    simp only [halfWeight, coneWeight, SoftSlope.weight, SoftSlope.relax, s, ← hN, div_eq_mul_inv]
    ring
  refine ⟨ρ + γ / 2, by linarith, ball_subset_interior hm fun σ => ?_⟩
  have h1 := (memLp_of_tendsto (fun k => (hbd k σ).1) (v := fun x => Real.exp (⟪c, x⟫_ℝ +
    R * (ρ * softNorm (R⁻¹ • x) + γ * softNorm (R⁻¹ • x)) +
      -(1 / 2) * Real.log (softNorm (R⁻¹ • x))) • Ψ σ x) (ae_of_all _ fun x =>
        ((Real.continuous_exp.tendsto _).comp (hlim x)).smul_const (Ψ σ x))
    fun k => (hbd k σ).2).1
  refine memLp_exp_of_le (C := (ρ + γ / 2) * (R * n) - Real.log (γ * R) / 2) (by fun_prop) h1
    (hm σ) fun x => ?_
  have h2 := softNorm_pos (R⁻¹ • x)
  have h3 : ‖x‖ ≤ R * softNorm (R⁻¹ • x) + R * n := by
    have h4 := mul_le_mul_of_nonneg_left (norm_le_softNorm (R⁻¹ • x)) hR0.le
    rwa [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR0).le, mul_inv_cancel_left₀ hR0.ne',
      mul_add] at h4
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ρ + γ / 2)
  have h5 : 0 < γ * R := mul_pos hγ0 hR0
  have h6 := Real.log_le_sub_one_of_pos (mul_pos h5 h2)
  rw [Real.log_mul h5.ne' h2.ne'] at h6
  linarith

end MolecularGround
