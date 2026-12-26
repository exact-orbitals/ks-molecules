module

public import MolecularGround.Analysis.RotationBounds

/-!
# Cutoffs to a sector

Near a position `X₀` in an open set there is a cutoff `β(|X|) θ(X)` with a function `θ` that is
homogeneous of degree zero (`exists_sector_cutoff`). The factor `β(|X|)` does not change under
rotations. Bounds for difference quotients near all directions of a compact set give one bound for
this set (`Division.exists_sharp_of_isCompact`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- **A cutoff to a sector.** The set `P` contains the directions of the sector and all directions
at a distance of at most `δ`. -/
theorem exists_sector_cutoff {O : Set (Config m)} (hO : IsOpen O) {X₀ : Config m} (hX₀ : X₀ ∈ O)
    (h0 : X₀ ≠ 0) : ∃ (θ : Config m → ℝ) (β : ℝ → ℝ) (K P : Set (Config m)) (δ r₁ r₂ : ℝ),
      ContDiffOn ℝ ∞ θ {0}ᶜ ∧ HasDegree {0}ᶜ θ 0 ∧ Continuous β ∧
      (∀ r, |β r| ≤ 1) ∧ IsTest (fun X => β ‖X‖ * θ X) ∧
      IsCompact K ∧ K ⊆ O ∧ (∀ X ∉ K, β ‖X‖ * θ X = 0) ∧
      (∀ᶠ X in 𝓝 X₀, β ‖X‖ * θ X = 1) ∧
      0 < r₁ ∧ 1 ≤ r₂ ∧ (∀ r, β r ≠ 0 → r₁ ≤ r ∧ r ≤ r₂) ∧
      0 < δ ∧ IsCompact P ∧ (∀ ν ∈ P, ‖ν‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t • ν ∈ O) ∧
      ∀ X, X ≠ 0 → θ X ≠ 0 → ∀ ν, ‖ν‖ = 1 → ‖ν - ‖X‖⁻¹ • X‖ ≤ δ → ν ∈ P := by
  set r₀ := ‖X₀‖ with hr₀
  have hr0 : 0 < r₀ := norm_pos_iff.2 h0
  set ν₀ := r₀⁻¹ • X₀ with hν₀
  have hν1 : ‖ν₀‖ = 1 := by rw [hν₀, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have hX : r₀ • ν₀ = X₀ := by rw [hν₀, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  -- A box in polar coordinates.
  obtain ⟨d, hd, hdr, hbox⟩ : ∃ d > 0, 2 * d ≤ r₀ ∧ ∀ r ν, |r - r₀| ≤ d → ‖ν - ν₀‖ ≤ 2 * d →
      r • ν ∈ O := by
    have h1 : ∀ᶠ p : ℝ × Config m in 𝓝 (r₀, ν₀), p.1 • p.2 ∈ O :=
      (continuous_fst.smul continuous_snd).continuousAt.eventually_mem
        (hO.mem_nhds (by
          change r₀ • ν₀ ∈ O
          rwa [hX]))
    obtain ⟨d, hd, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (d / 4) (r₀ / 2), by positivity, by linarith [min_le_right (d / 4) (r₀ / 2)],
      fun r ν hr hν => h2 (y := (r, ν)) ?_⟩
    have h3 := min_le_left (d / 4) (r₀ / 2)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    exact ⟨by linarith, by linarith⟩
  let χ : ContDiffBump ν₀ := ⟨d / 2, d, by positivity, by linarith⟩
  let β : ContDiffBump r₀ := ⟨d / 2, d, by positivity, by linarith⟩
  set θ : Config m → ℝ := fun X => χ (‖X‖⁻¹ • X) with hθ
  have hθs : ContDiffOn ℝ ∞ θ {0}ᶜ := (χ.contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn
    (ContDiffOn.smul (fun X hX => ((contDiffAt_norm ℝ hX).inv
      (norm_ne_zero_iff.2 hX)).contDiffWithinAt) contDiffOn_id)
  have hθd : HasDegree {0}ᶜ θ 0 := fun l X _ => by
    simp only [hθ]
    rw [zero_mul, Real.exp_zero, one_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le,
      smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos l).ne', one_mul]
  have hχ0 : ∀ ν, χ ν ≠ 0 → ‖ν - ν₀‖ ≤ d := fun ν hν => by
    have h1 : ν ∈ Function.support χ := hν
    rw [χ.support_eq] at h1
    exact (mem_ball_iff_norm.1 h1).le
  have hβ0 : ∀ r, β r ≠ 0 → |r - r₀| ≤ d := fun r hr => by
    have h1 : r ∈ Function.support β := hr
    rw [β.support_eq] at h1
    exact (mem_ball_iff_norm.1 h1).le
  -- The support.
  set K : Set (Config m) := (fun p : ℝ × Config m => p.1 • p.2) ''
    (Metric.closedBall r₀ d ×ˢ Metric.closedBall ν₀ d) with hK
  have hKc : IsCompact K := ((isCompact_closedBall r₀ d).prod (isCompact_closedBall ν₀ d)).image
    (continuous_fst.smul continuous_snd)
  have hKO : K ⊆ O := by
    rintro _ ⟨⟨r, ν⟩, ⟨hr, hν⟩, rfl⟩
    refine hbox r ν (by simpa [Real.dist_eq] using hr) ?_
    have := mem_closedBall_iff_norm.1 hν
    linarith
  have hK0 : ∀ X ∉ K, β ‖X‖ * θ X = 0 := by
    intro X hX
    by_contra h1
    have h2 := hβ0 _ (left_ne_zero_of_mul h1)
    have h3 := hχ0 _ (right_ne_zero_of_mul h1)
    have h4 : 0 < ‖X‖ := by linarith [(abs_le.1 h2).1]
    refine hX ⟨(‖X‖, ‖X‖⁻¹ • X), ⟨by simpa [Real.dist_eq] using h2,
      mem_closedBall_iff_norm.2 h3⟩, ?_⟩
    change ‖X‖ • ‖X‖⁻¹ • X = X
    rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
  have hs : ContDiff ℝ ∞ fun X => β ‖X‖ * θ X := contDiff_iff_contDiffAt.2 fun X => by
    by_cases hX : X = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm (E := Config m)).continuousAt.eventually_lt
        (continuousAt_const (y := r₀ / 2)) (by rw [hX, norm_zero]; positivity)] with Y hY
      by_contra h1
      linarith [(abs_le.1 (hβ0 _ (left_ne_zero_of_mul h1))).1]
    · exact ((β.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp X (contDiffAt_norm ℝ hX)).mul
        ((hθs X hX).contDiffAt (isOpen_compl_singleton.mem_nhds hX))
  refine ⟨θ, β, K, Metric.closedBall ν₀ (2 * d) ∩ Metric.sphere 0 1, d, r₀ / 2, r₀ + d + 1, hθs,
    hθd, β.continuous, fun r => ?_, ⟨hs, HasCompactSupport.intro hKc hK0⟩, hKc, hKO, hK0, ?_,
    by positivity, by linarith, fun r hr => ?_, hd,
    (isCompact_closedBall _ _).inter_right Metric.isClosed_sphere, fun ν hν => ?_,
    fun X hX hθX ν hν hνX => ?_⟩
  · rw [abs_of_nonneg β.nonneg]
    exact β.le_one
  · have h1 : ∀ᶠ X in 𝓝 X₀, |‖X‖ - r₀| ≤ d / 2 := by
      have h2 : Tendsto (fun X : Config m => |‖X‖ - r₀|) (𝓝 X₀) (𝓝 |‖X₀‖ - r₀|) :=
        ((continuous_norm.sub continuous_const).abs).tendsto X₀
      rw [← hr₀, sub_self, abs_zero] at h2
      exact (h2.eventually_lt_const (half_pos hd)).mono fun _ h => h.le
    have h2 : ∀ᶠ X in 𝓝 X₀, ‖‖X‖⁻¹ • X - ν₀‖ ≤ d / 2 := by
      have h3 : ContinuousAt (fun X : Config m => ‖‖X‖⁻¹ • X - ν₀‖) X₀ :=
        (((continuousAt_id.norm).inv₀ hr0.ne').smul continuousAt_id |>.sub continuousAt_const).norm
      have h4 : Tendsto (fun X : Config m => ‖‖X‖⁻¹ • X - ν₀‖) (𝓝 X₀) (𝓝 0) := by
        have := h3.tendsto
        rwa [← hr₀, ← hν₀, sub_self, norm_zero] at this
      exact (h4.eventually_lt_const (half_pos hd)).mono fun _ h => h.le
    filter_upwards [h1, h2] with X h3 h4
    rw [β.one_of_mem_closedBall (by simpa [Real.dist_eq] using h3), one_mul]
    exact χ.one_of_mem_closedBall (mem_closedBall_iff_norm.2 h4)
  · have h1 := abs_le.1 (hβ0 r hr)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · refine ⟨by simpa using hν.2, r₀, hr0, hbox r₀ ν (by simpa using hd.le) ?_⟩
    exact mem_closedBall_iff_norm.1 hν.1
  · refine ⟨mem_closedBall_iff_norm.2 ?_, by simpa using hν⟩
    have h1 := hχ0 _ hθX
    calc ‖ν - ν₀‖ = ‖(ν - ‖X‖⁻¹ • X) + (‖X‖⁻¹ • X - ν₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ 2 * d := (norm_add_le _ _).trans (by linarith)

namespace Division

variable {e : Division n m q} {a b : Fin m × Fin 3} {hab : a ≠ b} {D A : ℝ}

/-- **One bound for a compact set of directions.** -/
theorem exists_sharp_of_isCompact {P : Set (Config m)} (hP : IsCompact P)
    (hP1 : ∀ ν ∈ P, ‖ν‖ = 1) {V : ℝ → Config n → ℂ}
    (hV : ∀ s, AEStronglyMeasurable (V s) volume) (h : ∀ ν ∈ P, e.IsSharp ν D A V) :
    ∃ t > 0, ∃ C : ℝ≥0, ∀ s ∈ Set.Ioc 0 t, eLpNorm (fun x => e.sharpWeight D A x • V s x) 2
      (volume.restrict {x | t⁻¹ ≤ ‖e.leaving x‖ ∧ ‖e.staying x‖ ≤ t * ‖e.leaving x‖ ∧
        ‖e.leaving x‖⁻¹ • e.leaving x ∈ P}) ≤ C := by
  set Z : ℝ → Set (Config m) → Set (Config n) := fun t T => {x | t⁻¹ ≤ ‖e.leaving x‖ ∧
    ‖e.staying x‖ ≤ t * ‖e.leaving x‖ ∧ ‖e.leaving x‖⁻¹ • e.leaving x ∈ T} with hZ
  have hZt : ∀ {t t' T}, 0 < t → t ≤ t' → Z t T ⊆ Z t' T := fun ht h1 x hx =>
    ⟨(inv_anti₀ ht h1).trans hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)),
      hx.2.2⟩
  have hm : ∀ s, AEStronglyMeasurable (fun x => e.sharpWeight D A x • V s x) volume := fun s =>
    (e.measurable_sharpWeight D A).aestronglyMeasurable.smul (hV s)
  refine hP.induction_on (p := fun T => ∃ t > 0, ∃ C : ℝ≥0, ∀ s ∈ Set.Ioc 0 t,
    eLpNorm (fun x => e.sharpWeight D A x • V s x) 2 (volume.restrict (Z t T)) ≤ C)
    ⟨1, one_pos, 0, fun s _ => by simp [hZ]⟩ (fun T T' hT ⟨t, ht, C, h1⟩ => ⟨t, ht, C, fun s hs =>
      (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x (hx : x ∈ Z t T) =>
        (⟨hx.1, hx.2.1, hT hx.2.2⟩ : x ∈ Z t T')) le_rfl)).trans (h1 s hs)⟩) ?_ fun ν hν => ?_
  · rintro T T' ⟨t, ht, C, h1⟩ ⟨t', ht', C', h2⟩
    refine ⟨min t t', by positivity, C + C', fun s hs => ?_⟩
    have h3 : Z (min t t') (T ∪ T') ⊆ Z t T ∪ Z t' T' := fun x hx => by
      rcases hx.2.2 with h | h
      · exact Or.inl (hZt (by positivity) (min_le_left _ _) ⟨hx.1, hx.2.1, h⟩)
      · exact Or.inr (hZt (by positivity) (min_le_right _ _) ⟨hx.1, hx.2.1, h⟩)
    rw [ENNReal.coe_add]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono h3 le_rfl)).trans
      ((eLpNorm_restrict_union_le (hm s) _ _).trans (add_le_add
        (h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩) (h2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)))
  · obtain ⟨t, ht, C, h1⟩ := h ν hν
    set c := min 1 (t / 2) with hc
    have hc0 : 0 < c := by positivity
    have hct : 2 * c ≤ t := by linarith [min_le_right 1 (t / 2)]
    refine ⟨Metric.ball ν c, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ν hc0), c, hc0, C,
      fun s hs => (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl)).trans
        (h1 s ⟨hs.1, by linarith [hs.2]⟩)⟩
    have h2 : 0 < ‖e.leaving x‖ := (inv_pos.2 hc0).trans_le hx.1
    refine e.mem_patch_of_near hc0.le (min_le_left _ _) hct hx.2.1 ?_
      ((inv_anti₀ hc0 (by linarith)).trans hx.1)
    have h3 := (mem_ball_iff_norm.1 hx.2.2).le
    have h4 : ⟪ν, ‖e.leaving x‖⁻¹ • e.leaving x⟫_ℝ = 1 +
        ⟪ν, ‖e.leaving x‖⁻¹ • e.leaving x - ν⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hP1 ν hν]
      ring
    have h5 := (abs_le.1 (abs_real_inner_le_norm ν (‖e.leaving x‖⁻¹ • e.leaving x - ν))).1
    rw [hP1 ν hν, one_mul] at h5
    rw [real_inner_smul_right] at h4
    have h6 : ⟪ν, e.leaving x⟫_ℝ = ‖e.leaving x‖ * (‖e.leaving x‖⁻¹ * ⟪ν, e.leaving x⟫_ℝ) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
    rw [h6, h4, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) h2.le

/-- The difference quotients see the function only at the rotated configurations. -/
lemma turnDiff_iterate_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {s : ℝ} {x : Config n}
    (j : ℕ) : ∀ {W : ℝ → Config n → F}, (∀ i ≤ j, W s (e.turn hab (i * s) x) = 0) →
      (e.turnDiff hab)^[j] W s x = 0 := by
  induction j with
  | zero => exact fun h => by simpa [turn_zero] using h 0 le_rfl
  | succ j ih =>
    intro W h
    rw [Function.iterate_succ_apply]
    refine ih fun i hi => ?_
    have h1 := h (i + 1) (by omega)
    push_cast at h1
    rw [turnDiff, turn_turn, h i (by omega), show s + i * s = (i + 1) * s by ring, h1, sub_zero,
      smul_zero]

/-- A factor that does not change under the rotations. -/
lemma turnDiff_iterate_smul {θ : Config n → ℝ} (hθ : ∀ s x, θ (e.turn hab s x) = θ x)
    (W : ℝ → Config n → ℂ) (j : ℕ) : (e.turnDiff hab)^[j] (fun s x => θ x • W s x) =
      fun s x => θ x • (e.turnDiff hab)^[j] W s x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext s x
    simp only [turnDiff, hθ]
    module

end Division

end MolecularGround
