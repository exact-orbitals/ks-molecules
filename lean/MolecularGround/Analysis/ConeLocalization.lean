module

public import MolecularGround.Analysis.SystemBounds
public import MolecularGround.Analysis.FlatOrders
public import MolecularGround.Analysis.FarWeight
public import MolecularGround.Analysis.FasterDecay
public import MolecularGround.Analysis.Slices

/-!
# Solutions near a direction of the electrons that leave

A solution of an equation with a source agrees with a function in `H²` for all positions `X` of the
electrons that leave with a direction near `ν` and a large norm, without a condition on the
electrons that stay (`SolvesWithSource.exists_localized_leaving`).

If the source decays faster than `e^{-D|X|}` by an exponential factor, and the averages of
`e^{D|X|} |X|^γ u` are smaller than every power of `|X|`, then `e^{D|X|} u` is smaller than every
power of `|X|` (`Division.exists_polynomialBound_of_averages`).
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {E : ℝ} {u f : Config n → ℂ} {e : Division n m q}

/-- Large positions near a direction. -/
theorem SolvesWithSource.exists_localized_leaving (h : SolvesWithSource mol E u f)
    (e : Division n m q) (ν : Config m) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hf : MemLp f 2 (volume.restrict
      {x | R ≤ ‖e.leaving x‖ ∧ (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ})) :
    ∃ (W l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian W g l ∧
      ∀ x, 2 * R < ‖e.leaving x‖ → (1 - κ / 2) * ‖e.leaving x‖ < ⟪ν, e.leaving x⟫_ℝ →
        W x = u x ∧ mol.shifted E W l x = f x := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hψ2, -, hψ4⟩ := exists_coneCutoff ν hκ hR
  obtain ⟨C₁, hC₁⟩ := hψ4 1
  obtain ⟨C₂, hC₂⟩ := hψ4 2
  have hcl := e.continuous_leaving
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hΔ : ∀ X, |Δ ψ X| ≤ (Fintype.card (Fin m × Fin 3) : ℝ) * C₂ := fun X => by
    rw [laplacian_eq_sum_partialDeriv hψ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (abs_hessian_le hψ i i X).trans (hC₂ X)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hb : IsBoundedSmooth fun x => ψ (e.leaving x) := by
    refine ⟨contDiff_leaving hψ, ⟨1, fun x => ?_⟩, ⟨C₁, fun i x => ?_⟩⟩
    · rw [abs_of_nonneg (hψ0 _).1]
      exact (hψ0 _).2
    · obtain ⟨p, rfl⟩ : ∃ p : (Fin m ⊕ Fin q) × Fin 3, i = (e p.1, p.2) :=
        ⟨(e.symm i.1, i.2), by simp⟩
      rcases p with ⟨j | j, a⟩
      · rw [e.partialDeriv_leaving_inl hψ (j, a)]
        exact (abs_partialDeriv_le hψ _ _).trans (hC₁ _)
      · rw [e.partialDeriv_leaving_inr hψ (j, a), abs_zero]
        exact hC₁0
  have cΩ : IsClosed {x : Config n | R ≤ ‖e.leaving x‖ ∧
      (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ} :=
    (isClosed_le continuous_const hcl.norm).inter
      (isClosed_le (continuous_const.mul hcl.norm) (continuous_const.inner hcl))
  obtain ⟨W, l, g, hW, h1⟩ := h.exists_localized_of_cutoff cΩ hf hb
    (fun x => by rw [e.laplacian_leaving hψ]; exact hΔ _)
    fun x hx => by_contra fun h2 => hx (hψ1 _ h2)
  refine ⟨W, l, g, hW, fun x hx hx' => ?_⟩
  have h0 : 0 < ‖e.leaving x‖ := by linarith
  have h2 : (fun X => ψ X) =ᶠ[𝓝 (e.leaving x)] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx,
      (isOpen_lt (continuous_const.mul continuous_norm)
        (continuous_const.inner continuous_id)).mem_nhds hx'] with X hX hX'
    exact hψ2 X (le_of_lt hX) (le_of_lt hX')
  have h3 : (fun x => ψ (e.leaving x)) =ᶠ[𝓝 x] fun _ => 1 := hcl.continuousAt.eventually h2
  refine h1 x ⟨by linarith, by nlinarith⟩ h3.self_of_nhds (fun i => ?_) ?_
  · rw [partialDeriv, h3.fderiv_eq]
    simp
  · rw [(InnerProductSpace.laplacian_congr_nhds h3).self_of_nhds]
    simp

/-! ## Bounds by a power of the distance -/

lemma HasPolynomialBound.mono {D w B B' C : ℝ} {K K' : Set (Config m)}
    (h : HasPolynomialBound e D K u w B C) (hK : K' ⊆ K) (hB : B ≤ B') (hC : 0 ≤ C) :
    HasPolynomialBound e D K' u w B' C := fun l hl => by
  have h1 : {x | Real.exp (-l) • e.leaving x ∈ K'} ⊆ {x | Real.exp (-l) • e.leaving x ∈ K} :=
    fun x hx => hK hx
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)).trans
    ((h l hl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hB hl)) hC)))

/-- The constant may be taken positive. -/
lemma HasPolynomialBound.abs {D w B C : ℝ} {K : Set (Config m)}
    (h : HasPolynomialBound e D K u w B C) : HasPolynomialBound e D K u w B |C| := fun l hl =>
  (h l hl).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))

lemma HasPolynomialBound.congr {D w B C : ℝ} {K : Set (Config m)} (hK : MeasurableSet K)
    {v : Config n → ℂ} (h : HasPolynomialBound e D K u w B C)
    (h1 : ∀ l ≥ 0, ∀ x, Real.exp (-l) • e.leaving x ∈ K → v x = u x) :
    HasPolynomialBound e D K v w B C := fun l hl => by
  have mS : MeasurableSet {x | Real.exp (-l) • e.leaving x ∈ K} :=
    ((continuous_const_smul (Real.exp (-l))).comp e.continuous_leaving).measurable hK
  refine (eLpNorm_congr_ae ?_).trans_le (h l hl)
  filter_upwards [ae_restrict_mem mS] with x hx
  rw [h1 l hl x hx]

/-- Without the weight in the electrons that stay. -/
lemma HasPolynomialBound.drop {D w B C : ℝ} (hw : 0 ≤ w) {K : Set (Config m)}
    (hu : AEStronglyMeasurable u volume)
    (h : HasPolynomialBound e D K u w B C) : HasPolynomialBound e D K u 0 B C := fun l hl => by
  have mθ : AEStronglyMeasurable (fun x => Real.exp (D * ‖e.leaving x‖ +
      0 * ‖e.staying x‖) • u x) volume :=
    (e.measurable_looseWeight D 0).aestronglyMeasurable.smul hu
  refine (eLpNorm_mono mθ.restrict fun x => ?_).trans (h l hl)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have := mul_nonneg hw (norm_nonneg (e.staying x))
  linarith

/-- Faster decay by an exponential factor is faster than every power. -/
theorem HasFasterDecay.exists_polynomialBound {D : ℝ} {𝒰 K : Set (Config m)}
    (h : HasFasterDecay e D 𝒰 u) (hu : AEStronglyMeasurable u volume) (hK : IsCompact K)
    (hK𝒰 : K ⊆ 𝒰) (h0 : ∀ X ∈ K, X ≠ 0) (B : ℝ) : ∃ C, HasPolynomialBound e D K u 0 B C := by
  obtain ⟨r, hr, hKr⟩ := exists_le_norm hK h0
  obtain ⟨c, hc, h1⟩ := h K hK𝒰 hK
  obtain ⟨C, hC, h2⟩ := exists_exp_exp_le (mul_pos hc hr) B
  set F : Config n → ℂ := fun x =>
    Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x with hF
  set N := (eLpNorm F 2 (volume.restrict {x | e.leaving x ∈ coneOver K})).toReal with hN
  refine ⟨C * N, fun l hl => ?_⟩
  set S := {x : Config n | Real.exp (-l) • e.leaving x ∈ K} with hS
  have mS : MeasurableSet S := ((continuous_const_smul (Real.exp (-l))).comp
    e.continuous_leaving).measurable hK.measurableSet
  have h3 : S ⊆ {x | e.leaving x ∈ coneOver K} := fun x hx =>
    ⟨Real.exp l, Real.exp_pos l, _, hx, by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]⟩
  have mθ : AEStronglyMeasurable (fun x => Real.exp (D * ‖e.leaving x‖ +
      0 * ‖e.staying x‖) • u x) volume :=
    (e.measurable_looseWeight D 0).aestronglyMeasurable.smul hu
  have h4 : eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ + 0 * ‖e.staying x‖) • u x) 2
      (volume.restrict S) ≤ ENNReal.ofReal (C * Real.exp (B * l)) *
        eLpNorm F 2 (volume.restrict S) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul mθ.restrict ?_ 2
    filter_upwards [ae_restrict_mem mS] with x hx
    have h5 : r * Real.exp l ≤ ‖e.leaving x‖ := by
      have h6 := hKr _ hx
      rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_inv_mul,
        le_div_iff₀ (Real.exp_pos l)] at h6
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h2 l hl) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 := mul_le_mul_of_nonneg_left h5 hc.le
    have h8 := mul_nonneg hc.le (norm_nonneg (e.staying x))
    linarith
  refine h4.trans ?_
  rw [show C * N * Real.exp (B * l) = C * Real.exp (B * l) * N by ring,
    ENNReal.ofReal_mul (p := C * Real.exp (B * l)) (by positivity), hN,
    ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
  exact mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono h3 le_rfl)) _

/-! ## Regions near a direction -/

/-- The region near a direction in an open round cone is in the cone. -/
lemma Division.exists_patch_subset (e : Division n m q) {ν ν₀ : Config m} (hν : ‖ν‖ = 1) {κ : ℝ}
    (h : 1 - κ < ⟪ν₀, ν⟫_ℝ) (R : ℝ) : ∃ t > 0, ∀ x ∈ e.patch ν t,
      R < ‖e.leaving x‖ ∧ (1 - κ) * ‖e.leaving x‖ < ⟪ν₀, e.leaving x⟫_ℝ := by
  have h1 : ∀ᶠ Y in 𝓝 ν, (1 - κ) * ‖Y‖ < ⟪ν₀, Y⟫_ℝ :=
    (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_const.inner continuous_id)).mem_nhds (by simpa [hν] using h)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set t := min (1 / 2) (min (1 / (2 * (|R| + 1))) (δ ^ 2 / 4)) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 := min_le_left _ _
  have t2 : t ≤ 1 / (2 * (|R| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : t ≤ δ ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t, t0, fun x hx => ?_⟩
  have hx0 : 0 < ‖x‖ := (inv_pos.2 t0).trans_le hx.1
  have hx1 : 2 * (|R| + 1) ≤ ‖x‖ := by
    refine le_trans ?_ hx.1
    rw [le_inv_comm₀ (by positivity) t0, ← one_div]
    exact t2
  have h3 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
    simpa [hν] using real_inner_le_norm ν (e.leaving x)
  have h4 : (1 - t) * ‖x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := hx.2
  have h5 : ‖e.leaving x‖ ≤ ‖x‖ := norm_leaving_le e x
  refine ⟨by nlinarith [le_abs_self R], ?_⟩
  have h6 : ‖‖x‖⁻¹ • e.leaving x - ν‖ < δ := by
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    have h7 : ‖‖x‖⁻¹ • e.leaving x - ν‖ ^ 2 =
        (‖x‖⁻¹ * ‖e.leaving x‖) ^ 2 - 2 * (‖x‖⁻¹ * ⟪ν, e.leaving x⟫_ℝ) + 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_inv, norm_norm, inner_smul_left, real_inner_comm, hν]
      simp
    have h8 : ‖x‖⁻¹ * ‖e.leaving x‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ hx0, mul_one]
      exact h5
    have h9 : 1 - t ≤ ‖x‖⁻¹ * ⟪ν, e.leaving x⟫_ℝ := by
      rw [le_inv_mul_iff₀ hx0, mul_comm]
      exact h4
    have h10 : 0 ≤ ‖x‖⁻¹ * ‖e.leaving x‖ := by positivity
    rw [h7]
    nlinarith
  have h7 := h2 (y := ‖x‖⁻¹ • e.leaving x) (by rwa [dist_eq_norm])
  rw [norm_smul, norm_inv, norm_norm, inner_smul_right] at h7
  have h8 := mul_lt_mul_of_pos_left h7 hx0
  rwa [mul_left_comm, mul_inv_cancel_left₀ hx0.ne', mul_inv_cancel_left₀ hx0.ne'] at h8

/-! ## Small averages -/

/-- **Small averages give a small function**, near one position. -/
theorem Division.exists_near_polynomialBound_of_averages (hWI : WeightedIdentity)
    {𝒞 𝒰 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (h𝒰 : IsDirectionCone 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞)
    {γ : Config m → ℝ} (hγ : IsConeExponent 𝒞 γ) {D : ℝ} (hD : 0 < D) (hm : 1 ≤ m)
    (hs : SolvesWithSource mol E u f) (hu : IsConeFunction e D 𝒞 u) (hav : e.IsAveraged 𝒞 u)
    (hbd : ∀ P ⊆ 𝒞, IsCompact P → (∀ ν ∈ P, ‖ν‖ = 1) → ∃ A : ℝ, ∀ ν ∈ P, ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ), e.HasBounds h ν D b A k fun _ => u)
    (hσ : ∀ σ, HasOrder (decayScale q) 𝒰 (e.family hγ D u) σ) (hf : HasFasterDecay e D 𝒰 f)
    {X₀ : Config m} (hX₀ : X₀ ∈ 𝒰) (B₀ : ℝ) :
    ∃ U ∈ 𝓝 X₀, ∃ C, HasPolynomialBound e D U u 0 B₀ C := by
  have hfm := hs.locallyIntegrable.aestronglyMeasurable
  have hX0 : X₀ ≠ 0 := (h𝒰.isOpenCone hm).ne_zero X₀ hX₀
  have hr0 : 0 < ‖X₀‖ := norm_pos_iff.2 hX0
  set ν₀ := ‖X₀‖⁻¹ • X₀ with hν₀
  have hν1 : ‖ν₀‖ = 1 := by rw [hν₀, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have hν𝒰 : ν₀ ∈ 𝒰 := h𝒰.smul_mem _ (inv_pos.2 hr0) X₀ hX₀
  obtain ⟨κ, hκ, -, hcone, hcap, -⟩ := h𝒰.exists_near hν1 hν𝒰
  set R := ‖X₀‖ / 4 with hR
  have hR0 : 0 < R := by positivity
  have hcl := e.continuous_leaving
  -- A function in `H²`.
  obtain ⟨W, lW, gW, hW, hWu⟩ := hs.exists_localized_leaving e ν₀ hκ hR0 (by
    obtain ⟨c, hc, h1⟩ := hf _ hcap (isCompact_unitCap ν₀ κ)
    have h2 : {x | R ≤ ‖e.leaving x‖ ∧ (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν₀, e.leaving x⟫_ℝ} ⊆
        {x : Config n | e.leaving x ∈ coneOver (unitCap ν₀ κ)} := fun x hx =>
      mem_coneOver_unitCap (norm_pos_iff.1 (hR0.trans_le hx.1)) hx.2
    refine (eLpNorm_mono hfm.restrict fun x => ?_).trans_lt
      (h1.mono_measure (Measure.restrict_mono h2 le_rfl))
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity)))
  -- The set of positions.
  set O : Set (Config m) := {X | 2 * R < ‖X‖ ∧ (1 - κ / 2) * ‖X‖ < ⟪ν₀, X⟫_ℝ ∧ ‖X‖ < 8 * R} with hO
  have oO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)).inter
      (isOpen_lt continuous_norm continuous_const))
  have hXν : ⟪ν₀, X₀⟫_ℝ = ‖X₀‖ := by
    rw [hν₀, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  have hXO : X₀ ∈ O := ⟨by rw [hR]; linarith, by rw [hXν]; nlinarith, by rw [hR]; linarith⟩
  set K' : Set (Config m) := {X | 2 * R ≤ ‖X‖ ∧ (1 - κ / 2) * ‖X‖ ≤ ⟪ν₀, X⟫_ℝ ∧ ‖X‖ ≤ 8 * R}
    with hK'
  have cK' : IsCompact K' := by
    refine (isCompact_closedBall (0 : Config m) (8 * R)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le (continuous_const.mul continuous_norm)
          (continuous_const.inner continuous_id)).inter
            (isClosed_le continuous_norm continuous_const))) fun X hX => ?_
    rw [mem_closedBall_zero_iff]
    exact hX.2.2
  have hOK : O ⊆ K' := fun X hX => ⟨hX.1.le, hX.2.1.le, hX.2.2.le⟩
  have hK𝒰 : K' ⊆ 𝒰 := fun X hX => by
    have h1 : 0 < ‖X‖ := by linarith [hX.1]
    exact hcone X (norm_pos_iff.1 h1) (by nlinarith [hX.2.1])
  have hO𝒰 : O ⊆ 𝒰 := hOK.trans hK𝒰
  -- The two functions agree for large positions.
  have hagree : ∀ x : Config n, 2 * R < ‖e.leaving x‖ →
      (1 - κ / 2) * ‖e.leaving x‖ < ⟪ν₀, e.leaving x⟫_ℝ → W x = u x := fun x h1 h2 =>
    (hWu x h1 h2).1
  have hscale : ∀ l ≥ 0, ∀ x : Config n, Real.exp (-l) • e.leaving x ∈ O →
      W x = u x ∧ mol.shifted E W lW x = f x := fun l hl x hx => by
    have h1 : 1 ≤ Real.exp l := Real.one_le_exp hl
    have h2 := hx.1
    have h3 := hx.2.1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg] at h2 h3
    rw [inner_smul_right, mul_left_comm] at h3
    rw [lt_inv_mul_iff₀ (Real.exp_pos l)] at h2
    exact hWu x (by nlinarith) (lt_of_mul_lt_mul_left h3 (by positivity))
  -- The bounds.
  obtain ⟨w, hw, B₁, C₁, hstay⟩ := hu.bound K' (hK𝒰.trans h𝒰𝒞) cK'
  obtain ⟨g, hg⟩ := hu.memH1
  have mu := hg.memLp.aestronglyMeasurable
  obtain ⟨A, hA⟩ := hbd (unitCap ν₀ κ) (hcap.trans h𝒰𝒞) (isCompact_unitCap ν₀ κ) fun ν hν => hν.1
  have hbW : ∀ ν : Config m, ‖ν‖ = 1 → (∃ t : ℝ, 0 < t ∧ t • ν ∈ O) → ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ),
        e.HasBounds h ν D b (max A 0) k fun _ => W := by
    rintro ν hν ⟨t, ht, htO⟩
    have h1 : 1 - κ / 2 < ⟪ν₀, ν⟫_ℝ := by
      have h2 := htO.2.1
      rw [norm_smul, Real.norm_of_nonneg ht.le, hν, mul_one, inner_smul_right, mul_comm] at h2
      exact lt_of_mul_lt_mul_left h2 ht.le
    obtain ⟨b, hb, h3⟩ := hA ν ⟨hν, by linarith⟩
    obtain ⟨t₁, ht₁, h4⟩ := e.exists_patch_subset hν h1 (2 * R)
    exact ⟨b, hb, fun h k => ((h3 h k).mono hν le_rfl (le_max_left _ _)).congr hν
      ⟨t₁, ht₁, fun s _ x hx => (hagree x (h4 x hx).1 (h4 x hx).2).symm⟩⟩
  obtain ⟨Γ, hΓ⟩ := cK'.exists_bound_of_continuousOn (hγ.smooth.continuousOn.mono
    (hK𝒰.trans h𝒰𝒞))
  obtain ⟨ε, hε, hav'⟩ := Division.exists_average_le hγ hav (hσ (B₀ - (m * 3 : ℕ) - Γ - 3)) cK'
    hK𝒰 hΓ
  -- The induction.
  have key : ∀ k : ℕ, ∀ K ⊆ O, IsCompact K →
      ∃ C, HasPolynomialBound e D K W 0 (max (B₁ - k * (ε / 2)) B₀) C := by
    intro k
    induction k with
    | zero =>
      intro K hK cK
      refine ⟨|C₁|, HasPolynomialBound.congr cK.measurableSet ((hstay.drop hw.le mu).abs.mono
        (hK.trans hOK) ?_ (abs_nonneg _)) fun l hl x hx => (hscale l hl x (hK hx)).1⟩
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact le_max_left _ _
    | succ k ih =>
      intro K hK cK
      refine exists_polynomialBound_of_local hW.hasH1Gradient.memLp.aestronglyMeasurable cK
        fun X hX => ?_
      refine exists_near_polynomialBound (e := e) hWI mol E hD hm h𝒞 oO
        (hO𝒰.trans h𝒰𝒞) subset_rfl (A := max A 0) (le_max_right _ _) hW hbW hw
        (B₁ := B₁) (C₁ := |C₁|) (τ := B₀ - (m * 3 : ℕ) - Γ - 3 + Γ + 3)
        (B := max (B₁ - k * (ε / 2)) B₀) (B' := max (B₁ - (k + 1 : ℕ) * (ε / 2)) B₀)
        (HasPolynomialBound.congr oO.measurableSet (hstay.abs.mono hOK le_rfl (abs_nonneg _))
          fun l hl x hx => (hscale l hl x hx).1) hε (fun ζ hζ H hH => ?_) ?_ ?_ ?_ ih
        (fun K hK cK => ?_) (hK hX)
      · obtain ⟨C, hC, h1⟩ := hav' ε ⟨hε, le_rfl⟩ ζ hζ H fun x hx => hH x fun h => hx (hOK h)
        refine ⟨C, hC, fun l hl a => (le_of_eq ?_).trans (h1 l hl a)⟩
        congr 1
        funext y
        refine integral_congr_ae (ae_of_all _ fun Y => ?_)
        by_cases h2 : Real.exp (-l) • Y ∈ O
        · simp only [(hscale l hl (e.join Y y) (by rwa [e.leaving_join])).1]
        · simp only [hH _ h2, zero_mul, mul_zero, zero_smul]
      · push_cast
        rcases le_total (B₁ - k * (ε / 2)) B₀ with h | h
        · rw [max_eq_right h]
          exact le_max_of_le_right (by linarith)
        · rw [max_eq_left h]
          exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
      · refine max_le_max_right _ ?_
        push_cast
        linarith
      · obtain ⟨C, h1⟩ := hf.exists_polynomialBound hfm cK (hK.trans hO𝒰)
          (fun X hX => (h𝒰.isOpenCone hm).ne_zero X (hO𝒰 (hK hX)))
          (max (B₁ - k * (ε / 2)) B₀ - 1)
        exact ⟨C, h1.congr cK.measurableSet fun l hl x hx => (hscale l hl x (hK hx)).2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge ((B₁ - B₀) / (ε / 2))
  obtain ⟨ρ, hρ, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (oO.mem_nhds hXO)
  obtain ⟨C, h2⟩ := key k _ h1 (isCompact_closedBall _ _)
  rw [div_le_iff₀ (by positivity)] at hk
  rw [max_eq_right (by linarith)] at h2
  exact ⟨_, Metric.closedBall_mem_nhds _ hρ, C, h2.congr Metric.isClosed_closedBall.measurableSet
    fun l hl x hx => (hscale l hl x (h1 hx)).1.symm⟩

/-- **Small averages give a small function.** If the averages of `e^{D|X|} |X|^γ u` over the cone
`𝒰` have every order and the source decays faster there, then `e^{D|X|} u` is smaller than every
power of `|X|` over `𝒰`. -/
theorem Division.exists_polynomialBound_of_averages (hWI : WeightedIdentity)
    {𝒞 𝒰 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (h𝒰 : IsDirectionCone 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞)
    {γ : Config m → ℝ} (hγ : IsConeExponent 𝒞 γ) {D : ℝ} (hD : 0 < D) (hm : 1 ≤ m)
    (hs : SolvesWithSource mol E u f) (hu : IsConeFunction e D 𝒞 u) (hav : e.IsAveraged 𝒞 u)
    (hbd : ∀ P ⊆ 𝒞, IsCompact P → (∀ ν ∈ P, ‖ν‖ = 1) → ∃ A : ℝ, ∀ ν ∈ P, ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ), e.HasBounds h ν D b A k fun _ => u)
    (hσ : ∀ σ, HasOrder (decayScale q) 𝒰 (e.family hγ D u) σ) (hf : HasFasterDecay e D 𝒰 f)
    {K : Set (Config m)} (hK𝒰 : K ⊆ 𝒰) (hK : IsCompact K) (B : ℝ) :
    ∃ C, HasPolynomialBound e D K u 0 B C := by
  obtain ⟨g, hg⟩ := hu.memH1
  exact exists_polynomialBound_of_local hg.memLp.aestronglyMeasurable hK fun X₀ hX₀ =>
    e.exists_near_polynomialBound_of_averages hWI h𝒞 h𝒰 h𝒰𝒞 hγ hD hm hs hu hav hbd hσ hf
      (hK𝒰 hX₀) B

end MolecularGround
