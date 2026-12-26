module

public import Mathlib.Data.Fintype.Sort
public import MolecularGround.Proofs.EigenvectorDomain
public import MolecularGround.Proofs.Staying

/-!
# The directions in which electrons leave

This file proves `EscapeExists`. The rate `D` is the distance from zero to the complement of the
exponent domain of the eigenvector. The electrons that leave are a maximal set of electrons that
move together in a contact, and the directions of escape are the contacts near this one.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-! ## The cone of directions -/

/-- The directions near which all unit vectors, with the other electrons at zero, are contacts. -/
def contactCone (U : Set (Config n)) (e : Division n m q) : Set (Config m) :=
  {X | IsSeparated X ∧ ∀ᶠ Y in 𝓝 X, Touches U 0 (‖Y‖⁻¹ • e.join Y 0)}

/-- Off the origin, a configuration can be moved a little to make its electrons distinct. -/
lemma eventually_isSeparated {X : Config m} (hX : ∀ i, pos X i ≠ 0) :
    ∃ v : Config m, ∀ᶠ s : ℝ in 𝓝[>] 0, IsSeparated (X + s • v) := by
  set v : Config m := WithLp.toLp 2 fun p => ((p.1 : ℕ) : ℝ) with hv
  have h0 : ∀ i j, i ≠ j → pos v i - pos v j ≠ 0 := by
    intro i j hij h1
    have h2 := congrArg (fun p : R3 => p 0) h1
    simp only [hv, pos, PiLp.sub_apply, PiLp.zero_apply, sub_eq_zero, Nat.cast_inj] at h2
    exact hij (Fin.ext h2)
  refine ⟨v, (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2
    fun j => ?_)⟩
  · have h1 : Continuous fun s : ℝ => pos (X + s • v) i :=
      (continuous_pos i).comp (by fun_prop : Continuous fun s : ℝ => X + s • v)
    refine (h1.continuousAt.eventually_ne (x := 0) ?_).filter_mono nhdsWithin_le_nhds
    rw [zero_smul, add_zero]
    exact hX i
  · by_cases hij : i = j
    · exact .of_forall fun s h => absurd hij h
    by_cases h1 : pos X i = pos X j
    · filter_upwards [self_mem_nhdsWithin] with s hs _ h2
      rw [pos_add, pos_add, pos_smul, pos_smul, h1, add_right_inj, ← sub_eq_zero, ← smul_sub,
        smul_eq_zero] at h2
      exact h2.elim (ne_of_gt hs) (h0 i j hij)
    · have h2 : Continuous fun s : ℝ => pos (X + s • v) i - pos (X + s • v) j :=
        ((continuous_pos i).comp (by fun_prop : Continuous fun s : ℝ => X + s • v)).sub
          ((continuous_pos j).comp (by fun_prop : Continuous fun s : ℝ => X + s • v))
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), pos (X + s • v) i - pos (X + s • v) j ≠ 0 := by
        refine h2.continuousAt.eventually_ne ?_
        rw [zero_smul, add_zero]
        exact sub_ne_zero.2 h1
      filter_upwards [h3.filter_mono nhdsWithin_le_nhds] with s hs _ using sub_ne_zero.1 hs

lemma isOpen_isSeparated : IsOpen {X : Config m | IsSeparated X} := by
  have h1 : {X : Config m | IsSeparated X} =
      (⋂ i, {X | pos X i ≠ 0}) ∩ ⋂ i, ⋂ j, {X | i ≠ j → pos X i ≠ pos X j} := by
    ext X
    simp [IsSeparated, Pairwise]
  rw [h1]
  refine (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_pos i) continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_pos i) (continuous_pos j)

lemma normalize_smul {t : ℝ} (ht : 0 < t) (e : Division n m q) (Y : Config m) :
    ‖t • Y‖⁻¹ • e.join (t • Y) 0 = ‖Y‖⁻¹ • e.join Y 0 := by
  rw [e.join_smul_zero, smul_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, mul_comm t⁻¹,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- The setting: `ω` is a contact in which exactly the electrons move that leave under `e`. -/
lemma isDirectionCone_contactCone {U : Set (Config n)} (hU : IsExponentDomain U)
    (e : Division n m q) {ω : Config n} (hω : Touches U 0 ω)
    (h1 : ∀ i, pos ω (e (Sum.inl i)) ≠ 0) (h2 : ∀ i, pos ω (e (Sum.inr i)) = 0) :
    IsDirectionCone (contactCone U e) where
  isOpen := isOpen_isSeparated.inter isOpen_setOfPred_eventually_nhds
  nonempty := by
    obtain ⟨ε, hε, h3⟩ := hU.exists_contact_near hω
    have h4 : e.join (e.leaving ω) 0 = ω := by
      conv_rhs => rw [← e.join_leaving_staying ω]
      congr 1
      exact ext_pos fun i => (h2 i).symm
    have h5 : ‖e.leaving ω‖ = 1 := by rw [← e.norm_join_zero, h4, hω.1]
    have h6 : ContinuousAt (fun Y : Config m => ‖Y‖⁻¹ • e.join Y 0) (e.leaving ω) :=
      (continuous_norm.continuousAt.inv₀ (by rw [h5]; exact one_ne_zero)).smul
        e.continuous_join_zero.continuousAt
    have h7 : ∀ᶠ Y in 𝓝 (e.leaving ω), Touches U 0 (‖Y‖⁻¹ • e.join Y 0) := by
      have h8 := h6.eventually (Metric.ball_mem_nhds _ hε)
      simp only [h5, inv_one, one_smul, h4] at h8
      have h9 : ∀ᶠ Y in 𝓝 (e.leaving ω), Y ≠ 0 :=
        continuousAt_id.eventually_ne (norm_ne_zero_iff.1 (h5 ▸ one_ne_zero))
      filter_upwards [h8, h9] with Y h8 h9
      refine h3 _ ?_ (by rwa [← dist_eq_norm]) fun j hj => ?_
      · rw [norm_smul, norm_inv, norm_norm, e.norm_join_zero,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h9)]
      · obtain ⟨i | i, rfl⟩ := e.surjective j
        · exact absurd hj (h1 i)
        · rw [pos_smul, e.pos_join_inr, pos_zero, smul_zero]
    obtain ⟨v, hv⟩ := eventually_isSeparated (X := e.leaving ω) h1
    have h8 : Tendsto (fun s : ℝ => e.leaving ω + s • v) (𝓝[>] 0) (𝓝 (e.leaving ω)) := by
      have : Continuous fun s : ℝ => e.leaving ω + s • v := by fun_prop
      have h9 := this.tendsto 0
      rw [zero_smul, add_zero] at h9
      exact h9.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h9, h10⟩ := (hv.and (h8.eventually h7.eventually_nhds)).exists
    exact ⟨_, h9, h10⟩
  smul_mem t ht X hX := by
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · rw [pos_smul]
      exact smul_ne_zero ht.ne' (hX.1.1 i)
    · exact fun h3 => hX.1.2 hij (smul_right_injective _ ht.ne' h3)
    · have h3 : Tendsto (fun Y : Config m => t⁻¹ • Y) (𝓝 (t • X)) (𝓝 X) := by
        have := (continuous_const_smul t⁻¹ : Continuous fun Y : Config m => t⁻¹ • Y).tendsto (t • X)
        rwa [inv_smul_smul₀ ht.ne'] at this
      filter_upwards [h3.eventually hX.2] with Y hY
      rwa [normalize_smul (inv_pos.2 ht)] at hY
  separated X hX := hX.1

/-! ## The rates -/

variable {mol : Molecule} {E : ℝ} {Ψ : Spins n → Config n → ℂ}

/-- Every rate below `D` is admitted. -/
lemma memLp_of_lt (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) {t : ℝ}
    (ht : t < bdist (interior (exponents Ψ)) 0) (σ : Spins n) :
    MemLp (fun x => Real.exp (t * ‖x‖) • Ψ σ x) 2 volume := by
  have hD := hU.bdist_pos hU.zero_mem
  have h1 := memLp_of_isCompact hΨ (isCompact_closedBall (0 : Config n) (max t 0))
    (fun η hη => IsExponentDomain.mem_of_norm_lt
      ((mem_closedBall_zero_iff.1 hη).trans_lt (max_lt ht hD)))
    (f := fun x => t * ‖x‖) (by fun_prop) (S := Set.univ) (fun x _ => ?_) σ
  · rwa [Measure.restrict_univ] at h1
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp, by simp⟩
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      refine ⟨(max t 0 * ‖x‖⁻¹) • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
          inv_mul_cancel₀ hx0.ne', mul_one, Real.norm_of_nonneg (le_max_right _ _)]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, mul_assoc,
          inv_mul_cancel_left₀ hx0.ne']
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le

/-- No rate above `D` is admitted in the position of one electron. -/
lemma not_memLp_of_gt (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) {t : ℝ}
    (ht : bdist (interior (exponents Ψ)) 0 < t) (j : Fin n) :
    ∃ σ, ¬ MemLp (fun x => Real.exp (t * ‖pos x j‖) • Ψ σ x) 2 volume := by
  classical
  by_contra h1
  push Not at h1
  obtain ⟨ω, hω, hωj⟩ := hU.exists_single_contact j
  set D := bdist (interior (exponents Ψ)) 0 with hDdef
  have hD : 0 < D := hU.bdist_pos hU.zero_mem
  have ht0 : 0 < t := hD.trans ht
  have h2 : 0 < 1 - D / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  refine (by simpa using hω.2 : D • ω ∉ interior (exponents Ψ)) (ball_subset_interior hΨ
    (τ := (1 - D / t) * (D / 2)) (fun σ => ?_) (Metric.mem_ball_self (by positivity)))
  refine memLp_exp_of_le_finset (s := {true, false})
    (g := fun b x => cond b (t * ‖pos x j‖) (D / 2 * ‖x‖)) (C := 0) (by fun_prop) (fun b _ => ?_)
    (hΨ σ) fun x => ?_
  · cases b
    · exact memLp_of_lt hU hΨ (half_lt_self hD) σ
    · exact h1 σ
  · have h3 : ⟪D • ω, x⟫_ℝ ≤ D / t * (t * ‖pos x j‖) := by
      rw [real_inner_smul_left, inner_of_single hωj, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
      refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_) hD.le
      rw [← norm_of_single hωj, hω.1, one_mul]
    have h4 : 0 < D / t := by positivity
    rcases le_total (t * ‖pos x j‖) (D / 2 * ‖x‖) with h5 | h5
    · refine ⟨false, by simp, ?_⟩
      have h6 := mul_le_mul_of_nonneg_left h5 h4.le
      simp only [Bool.cond_false]
      linarith
    · refine ⟨true, by simp, ?_⟩
      have h6 := mul_le_mul_of_nonneg_left h5 h2.le
      simp only [Bool.cond_true]
      linarith

/-- No open set of directions of contacts admits a better rate. -/
lemma not_memLp_cone (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) (e : Division n m q) {𝒞 : Set (Config m)}
    (h𝒞 : 𝒞 ⊆ contactCone (interior (exponents Ψ)) e) (h𝒞' : IsDirectionCone 𝒞) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) : ∃ σ,
      ¬ MemLp (fun x => Real.exp ((bdist (interior (exponents Ψ)) 0 + ε) * ‖e.leaving x‖) • Ψ σ x) 2
        (volume.restrict {x | e.leaving x ∈ 𝒞 ∧ ‖e.staying x‖ < c * ‖e.leaving x‖}) := by
  by_contra h1
  push Not at h1
  set S : Set (Config n) := {x | e.leaving x ∈ 𝒞 ∧ ‖e.staying x‖ < c * ‖e.leaving x‖} with hS
  obtain ⟨X, hX⟩ := h𝒞'.nonempty
  have hω := (h𝒞 hX).2.self_of_nhds
  set ω := ‖X‖⁻¹ • e.join X 0 with hωdef
  set D := bdist (interior (exponents Ψ)) 0 with hDdef
  have hD : 0 < D := hU.bdist_pos hU.zero_mem
  have hX0 : 0 < ‖X‖ := by
    refine norm_pos_iff.2 fun h2 => ?_
    have h3 := hω.1
    rw [hωdef, h2, norm_zero, inv_zero, zero_smul, norm_zero] at h3
    exact zero_ne_one h3
  have hSo : IsOpen S := (h𝒞'.isOpen.preimage e.continuous_leaving).inter
    (isOpen_lt e.continuous_staying.norm (continuous_const.mul e.continuous_leaving.norm))
  have hωl : e.leaving ω = ‖X‖⁻¹ • X := by rw [hωdef, e.leaving_smul, e.leaving_join]
  have hωs : e.staying ω = 0 := by rw [hωdef, e.staying_smul, e.staying_join, smul_zero]
  have hωl' : ‖e.leaving ω‖ = 1 := by
    rw [hωl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hX0.ne']
  have hωS : ω ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [hωl]
      exact h𝒞'.smul_mem _ (inv_pos.2 hX0) X hX
    · rw [hωs, hωl', norm_zero, mul_one]
      exact hc
  have hSs : ∀ t : ℝ, 0 < t → ∀ x, t • x ∈ S → x ∈ S := by
    rintro t ht x ⟨h2, h3⟩
    refine ⟨?_, ?_⟩
    · have := h𝒞'.smul_mem t⁻¹ (inv_pos.2 ht) _ h2
      rwa [e.leaving_smul, inv_smul_smul₀ ht.ne'] at this
    · rw [e.leaving_smul, e.staying_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le] at h3
      nlinarith
  -- Off `S` the function `ω · x` is at most `(1 - θ) |x|`.
  obtain ⟨θ, hθ, hθ1, h2⟩ : ∃ θ > 0, θ ≤ 1 ∧ ∀ u : Config n, ‖u‖ = 1 → u ∉ S →
      ⟪ω, u⟫_ℝ ≤ 1 - θ := by
    have hK : IsCompact (Metric.sphere (0 : Config n) 1 ∩ Sᶜ) :=
      (isCompact_sphere _ _).inter_right hSo.isClosed_compl
    rcases Set.eq_empty_or_nonempty (Metric.sphere (0 : Config n) 1 ∩ Sᶜ) with h2 | h2
    · refine ⟨1, one_pos, le_rfl, fun u hu huS => ?_⟩
      have : u ∈ Metric.sphere (0 : Config n) 1 ∩ Sᶜ := ⟨by simpa using hu, huS⟩
      rw [h2] at this
      exact absurd this (Set.notMem_empty _)
    · obtain ⟨u₀, ⟨h3, h4⟩, h5⟩ := hK.exists_isMaxOn h2
        (by fun_prop : Continuous fun u : Config n => ⟪ω, u⟫_ℝ).continuousOn
      have h3 : ‖u₀‖ = 1 := by simpa using h3
      have h6 : ⟪ω, u₀⟫_ℝ < 1 := by
        refine lt_of_le_of_ne ?_ fun h6 => ?_
        · have := real_inner_le_norm ω u₀
          rwa [hω.1, h3, one_mul] at this
        · exact h4 ((inner_eq_one_iff_of_norm_eq_one hω.1 h3).1 h6 ▸ hωS)
      refine ⟨min 1 (1 - ⟪ω, u₀⟫_ℝ), lt_min one_pos (sub_pos.2 h6), min_le_left _ _,
        fun u hu huS => ?_⟩
      have h7 : ⟪ω, u⟫_ℝ ≤ ⟪ω, u₀⟫_ℝ := h5 ⟨by simpa using hu, huS⟩
      linarith [min_le_right 1 (1 - ⟪ω, u₀⟫_ℝ)]
  set τ := min (ε / (1 + c)) (θ * D / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  refine (by simpa using hω.2 : D • ω ∉ interior (exponents Ψ)) (ball_subset_interior hΨ
    (τ := τ) (fun σ => ?_) (Metric.mem_ball_self hτ0))
  have h3 := (memLp_indicator_iff_restrict hSo.measurableSet.nullMeasurableSet).2 (h1 σ)
  have h4 := memLp_of_lt hU hΨ (t := (1 - θ / 2) * D) (by nlinarith) σ
  have hf : Continuous fun x => Real.exp (⟪D • ω, x⟫_ℝ + τ * ‖x‖) := by fun_prop
  refine (h3.norm.add h4.norm).of_le_mul (c := 1) (hf.aestronglyMeasurable.smul (hΨ σ))
    (.of_forall fun x => ?_)
  rw [one_mul, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h5 : ⟪D • ω, x⟫_ℝ = D * ⟪e.leaving ω, e.leaving x⟫_ℝ := by
    rw [real_inner_smul_left, e.inner_eq, hωs, inner_zero_left, add_zero]
  by_cases hx : x ∈ S
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [Set.indicator_of_mem hx, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h6 : ⟪e.leaving ω, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
      have := real_inner_le_norm (e.leaving ω) (e.leaving x)
      rwa [hωl', one_mul] at this
    have h7 : ‖x‖ ≤ (1 + c) * ‖e.leaving x‖ := by linarith [e.norm_le_add x, hx.2]
    have h8 : τ * (1 + c) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have h9 := mul_le_mul_of_nonneg_left h7 hτ0.le
    have h10 := mul_le_mul_of_nonneg_right h8 (norm_nonneg (e.leaving x))
    have h11 := mul_le_mul_of_nonneg_left h6 hD.le
    rw [h5]
    linarith
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hx1 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h6 := h2 (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx1.ne'])
      fun h7 => hx (hSs _ (inv_pos.2 hx1) x h7)
    rw [real_inner_smul_right, inv_mul_le_iff₀ hx1] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hD.le
    have h8 := mul_le_mul_of_nonneg_right (min_le_right (ε / (1 + c)) (θ * D / 2)) hx1.le
    rw [real_inner_smul_left]
    linarith

/-! ## The weight in the electrons that stay -/

/-- A displacement `v` of one electron that stays, with `v · x ≥ (s / n) |y|`, where `y` are the
positions of all electrons that stay. -/
lemma exists_staying_direction (e : Division n m q) {s : ℝ} (hs : 0 < s) (x : Config n) :
    ∃ v : Config n, (v = 0 ∨ ‖v‖ ≤ s ∧ ∃ j : Fin q, ∀ i, i ≠ e (Sum.inr j) → pos v i = 0) ∧
      s / n * ‖e.staying x‖ ≤ ⟪v, x⟫_ℝ := by
  rcases eq_or_ne (e.staying x) 0 with h1 | h1
  · exact ⟨0, .inl rfl, by simp [h1]⟩
  obtain ⟨j, h2, h3⟩ := exists_norm_le_mul_norm_pos h1
  rw [e.pos_staying] at h2 h3
  have h4 : 0 < ‖pos x (e (Sum.inr j))‖ := norm_pos_iff.2 h2
  set v := (s / ‖pos x (e (Sum.inr j))‖) • block (e (Sum.inr j)) x with hv
  have h5 : ∀ i, i ≠ e (Sum.inr j) → pos v i = 0 := fun i hi => by
    rw [hv, pos_smul, pos_block_of_ne hi, smul_zero]
  have h6 : pos v (e (Sum.inr j)) = (s / ‖pos x (e (Sum.inr j))‖) • pos x (e (Sum.inr j)) := by
    rw [hv, pos_smul, pos_block_self]
  refine ⟨v, .inr ⟨?_, j, h5⟩, ?_⟩
  · rw [norm_of_single h5, h6, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h4.ne']
  · rw [inner_of_single h5, h6, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, div_mul_cancel₀ _ h4.ne']
    have hqn : (q : ℝ) ≤ n := by
      have := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      exact_mod_cast (by omega : q ≤ n)
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos (e (Sum.inr j))
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    have h7 := h3.trans (mul_le_mul_of_nonneg_right hqn h4.le)
    nlinarith

/-- Over compact sets of directions the electrons that stay have an exponential weight. -/
lemma hasStayingWeight (hU : IsExponentDomain (interior (exponents Ψ)))
    (hΨ : ∀ σ, AEStronglyMeasurable (Ψ σ) volume) (hn : 1 ≤ n) (hm : 1 ≤ m) (e : Division n m q)
    (hJ : ∀ ω, Touches (interior (exponents Ψ)) 0 ω → (∀ i, pos ω (e (Sum.inl i)) ≠ 0) →
      ∀ i, pos ω (e (Sum.inr i)) = 0) (σ : Spins n) :
    HasStayingWeight e (bdist (interior (exponents Ψ)) 0) (contactCone (interior (exponents Ψ)) e)
      (Ψ σ) := by
  classical
  intro K hK𝒞 hK
  set U := interior (exponents Ψ) with hUdef
  set D := bdist U 0 with hDdef
  have hD : 0 < D := hU.bdist_pos hU.zero_mem
  have hK0 : ∀ X ∈ K, X ≠ 0 := by
    rintro X hX rfl
    exact (hK𝒞 hX).1.1 ⟨0, hm⟩ rfl
  set J : Finset (Fin n) := Finset.univ.image fun i : Fin m => e (Sum.inl i) with hJdef
  have hJl : ∀ i, e (Sum.inl i) ∈ J := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hJr : ∀ i, e (Sum.inr i) ∉ J := by
    intro i hi
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hi
    exact Sum.inl_ne_inr (e.injective hk)
  set K' : Set (Config n) := (fun X : Config m => ‖X‖⁻¹ • e.join X 0) '' K with hK'
  have hK'c : IsCompact K' := hK.image_of_continuousOn
    ((continuousOn_id.norm.inv₀ fun X hX => norm_ne_zero_iff.2 (hK0 X hX)).smul
      e.continuous_join_zero.continuousOn)
  obtain ⟨s, hs, h1⟩ := hU.exists_staying (J := J)
    (fun ω hω h1 j hj => by
      obtain ⟨i | i, rfl⟩ := e.surjective j
      · exact absurd (hJl i) hj
      · exact hJ ω hω (fun i => h1 _ (hJl i)) i) hK'c (by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨(hK𝒞 hX).2.self_of_nhds, fun j => ?_⟩
    have h2 : ‖X‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hK0 X hX))
    obtain ⟨i | i, rfl⟩ := e.surjective j
    · simp only [pos_smul, e.pos_join_inl, hJl, iff_true]
      exact smul_ne_zero h2 ((hK𝒞 hX).1.1 i)
    · simp only [pos_smul, e.pos_join_inr, hJr, pos_zero, smul_zero, ne_eq,
        not_true_eq_false])
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨s / n / 2, by positivity, fun ε hε => ?_⟩
  set θ := min (1 / 2) (ε / D) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : θ * D ≤ ε := (le_div_iff₀ hD).1 (min_le_right _ _)
  -- The compact set of exponents.
  set B : Set (Config n) := {0} ∪ ⋃ j : Fin q, Metric.closedBall 0 s ∩
    {v | ∀ i, i ≠ e (Sum.inr j) → pos v i = 0} with hB
  have hBc : IsCompact B := by
    refine isCompact_singleton.union (isCompact_iUnion fun j =>
      (isCompact_closedBall _ _).inter_right ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_pos i) continuous_const
  set A : Set (Config n) := (fun p : Config n × Config n => (1 - θ) • (D • p.1 + p.2)) ''
    (K' ×ˢ B) with hA
  have hAc : IsCompact A := (hK'c.prod hBc).image (by fun_prop)
  have hAU : A ⊆ U := by
    rintro _ ⟨⟨ω, v⟩, ⟨hω, hv⟩, rfl⟩
    have h2 : D • ω + v ∈ closure U := by
      rcases hv with hv | hv
      · have hv0 : v = 0 := hv
        rw [hv0, add_zero]
        obtain ⟨X, hX, rfl⟩ := hω
        have h3 := (hK𝒞 hX).2.self_of_nhds
        refine closure_mono (ball_bdist_subset (U := U) 0) ?_
        rw [closure_ball _ hD.ne', mem_closedBall_zero_iff, norm_smul, h3.1, mul_one,
          Real.norm_of_nonneg hD.le]
      · obtain ⟨j, h3, h4⟩ := Set.mem_iUnion.1 hv
        exact h1 ω hω v (mem_closedBall_zero_iff.1 h3) ⟨_, hJr j, h4⟩
    have h3 := hU.convex.combo_interior_closure_mem_interior
      (by rw [hU.isOpen.interior_eq]; exact hU.zero_mem) h2 hθ0 (by linarith : 0 ≤ 1 - θ) (by ring)
    rwa [smul_zero, zero_add, hU.isOpen.interior_eq] at h3
  refine memLp_of_isCompact hΨ hAc hAU ?_ (fun x hx => ?_) σ
  · exact (continuous_const.mul e.continuous_leaving.norm).add
      (continuous_const.mul e.continuous_staying.norm)
  obtain ⟨t, ht, Y, hY, h2⟩ := hx
  obtain ⟨v, h3, h4⟩ := exists_staying_direction e hs x
  refine ⟨_, ⟨(‖Y‖⁻¹ • e.join Y 0, v), ⟨⟨Y, hY, rfl⟩, ?_⟩, rfl⟩, ?_⟩
  · rcases h3 with h3 | ⟨h3, j, h5⟩
    · exact .inl h3
    · exact .inr (Set.mem_iUnion.2 ⟨j, mem_closedBall_zero_iff.2 h3, h5⟩)
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 (hK0 Y hY)
  have h5 : ⟪‖Y‖⁻¹ • e.join Y 0, x⟫_ℝ = ‖e.leaving x‖ := by
    rw [real_inner_smul_left, e.inner_join_zero, h2, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, h5]
  have h6 := mul_le_mul_of_nonneg_right hθ2 (norm_nonneg (e.leaving x))
  have h7 : 0 ≤ s / n * ‖e.staying x‖ := by positivity
  nlinarith

/-! ## Escape data -/

/-- **Escape data exist**, given the weighted identity. -/
theorem escapeExists (hD : WeightedIdentity) : EscapeExists := by
  classical
  intro mol n E Ψ hn h
  have hU := isExponentDomain hD hn h
  have hΨ := h.aestronglyMeasurable
  set U := interior (exponents Ψ) with hUdef
  -- A maximal set of electrons that move together in a contact.
  obtain ⟨J, ⟨ω, hω, hωJ⟩, hmax⟩ := (Set.toFinite
    {J : Finset (Fin n) | ∃ ω, Touches U 0 ω ∧ ∀ i, i ∈ J ↔ pos ω i ≠ 0}).exists_maximal (by
      obtain ⟨ω, hω⟩ := hU.exists_contact
      exact ⟨Finset.univ.filter fun i => pos ω i ≠ 0, ω, hω, fun i => by simp⟩)
  set e : Division n J.card Jᶜ.card := finSumEquivOfFinset rfl rfl with he
  have hl : ∀ i, e (Sum.inl i) ∈ J := fun i => by
    rw [he, finSumEquivOfFinset_inl]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hr : ∀ i, e (Sum.inr i) ∉ J := fun i => by
    rw [he, finSumEquivOfFinset_inr]
    exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ _)
  have hm : 1 ≤ J.card := by
    obtain ⟨j, hj⟩ := exists_pos_ne_zero (x := ω) (by rintro rfl; simpa using hω.1)
    exact Finset.card_pos.2 ⟨j, (hωJ j).2 hj⟩
  have hJ : ∀ ω', Touches U 0 ω' → (∀ i, pos ω' (e (Sum.inl i)) ≠ 0) →
      ∀ i, pos ω' (e (Sum.inr i)) = 0 := by
    intro ω' hω' h1 i
    by_contra h2
    refine hr i (hmax (y := Finset.univ.filter fun i => pos ω' i ≠ 0)
      ⟨ω', hω', fun i => by simp⟩ (fun j hj => ?_) (by simpa using h2))
    obtain ⟨k | k, rfl⟩ := e.surjective j
    · simpa using h1 k
    · exact absurd hj (hr k)
  exact ⟨J.card, Jᶜ.card, e, bdist U 0, contactCone U e,
    { rate_pos := hU.bdist_pos hU.zero_mem
      leaving_pos := hm
      cone := isDirectionCone_contactCone hU e hω (fun i => (hωJ _).1 (hl i)) fun i => by
        by_contra h1
        exact hr i ((hωJ _).2 h1)
      rate_below := fun t ht σ => memLp_of_lt hU hΨ ht σ
      rate_above := fun t ht j => not_memLp_of_gt hU hΨ ht j
      weight := fun σ => hasStayingWeight hU hΨ hn hm e hJ σ
      no_gain := fun 𝒞' h1 h2 c hc ε hε => not_memLp_cone hU hΨ e h1 h2 hc hε }⟩

end MolecularGround
