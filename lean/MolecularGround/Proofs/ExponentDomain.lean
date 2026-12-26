module

public import MolecularGround.MainDefinitions
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Balls inside an open convex set

`IsExponentDomain U` lists what is used about the interior `U` of the set of exponents of an
eigenvector. It is open, convex, symmetric in the electrons and not the whole space, and it contains
zero. If a ball in `U` touches the boundary only in directions that are not radial and in which all
electrons of its center move, then a larger ball with the same center lies in `U`.

`Touches U c ν` says that the largest ball about `c` in `U` touches the boundary in the direction
`ν`. Near a point where the largest ball about zero touches the boundary, the direction `ν` is close
to radial (`near_contact`), and `|c| + dist(c, ∂U)` is constant along segments on which the radial
direction touches (`IsExponentDomain.eq_of_radial_segment`).
-/

open Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {U : Set (Config n)}

/-- What is used about the interior of the set of exponents. -/
structure IsExponentDomain (U : Set (Config n)) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  zero_mem : 0 ∈ U
  compl_nonempty : Uᶜ.Nonempty
  permute_mem : ∀ π, ∀ x ∈ U, permute π x ∈ U
  larger_ball : ∀ (c : Config n) (ρ : ℝ), 0 < ρ → Metric.ball c ρ ⊆ U →
    (∀ ν : Config n, ‖ν‖ = 1 → c + ρ • ν ∉ U →
      ⟪c, ν⟫_ℝ ^ 2 < ‖c‖ ^ 2 ∧ ∀ j, pos c j ≠ 0 → pos ν j ≠ 0) →
    ∃ ρ' > ρ, Metric.ball c ρ' ⊆ U

/-- The distance to the complement of `U`. -/
def bdist (U : Set (Config n)) (c : Config n) : ℝ := Metric.infDist c Uᶜ

/-- The largest ball about `c` in `U` touches the boundary in the direction `ν`. -/
def Touches (U : Set (Config n)) (c ν : Config n) : Prop := ‖ν‖ = 1 ∧ c + bdist U c • ν ∉ U

lemma ball_bdist_subset (c : Config n) : Metric.ball c (bdist U c) ⊆ U :=
  Metric.ball_infDist_compl_subset

lemma continuous_bdist : Continuous (bdist U) := Metric.continuous_infDist_pt _

lemma bdist_le {c p : Config n} (hp : p ∉ U) : bdist U c ≤ ‖p - c‖ := by
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem hp

namespace IsExponentDomain

variable (h : IsExponentDomain U)

include h

lemma bdist_pos {c : Config n} (hc : c ∈ U) : 0 < bdist U c :=
  (h.isOpen.isClosed_compl.notMem_iff_infDist_pos h.compl_nonempty).1 (by simpa using hc)

lemma le_bdist {c : Config n} {r : ℝ} (hr : Metric.ball c r ⊆ U) : r ≤ bdist U c := by
  refine (Metric.le_infDist h.compl_nonempty).2 fun p hp => ?_
  by_contra h1
  push Not at h1
  exact hp (hr (by rwa [Metric.mem_ball, dist_comm]))

/-- The hyperplane that supports `U` where the ball touches is orthogonal to `ν`. -/
lemma inner_lt_of_touches {c ν η : Config n} (hc : c ∈ U) (hν : Touches U c ν) (hη : η ∈ U) :
    ⟪η, ν⟫_ℝ < ⟪c, ν⟫_ℝ + bdist U c := by
  set r := bdist U c with hr
  have hr0 : 0 < r := h.bdist_pos hc
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point h.convex h.isOpen hν.2
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (Config n)).surjective f
  simp only [InnerProductSpace.toDual_apply_apply] at hf
  have hw : w ≠ 0 := by
    rintro rfl
    simpa using hf c hc
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  -- The vector `w` is a positive multiple of `ν`.
  have h1 : ‖w‖ ≤ ⟪w, ν⟫_ℝ := by
    refine le_of_forall_lt fun t ht => ?_
    rcases le_or_gt t 0 with ht0 | ht0
    · have h2 := hf c hc
      rw [inner_add_right, real_inner_smul_right] at h2
      have h3 : 0 < ⟪w, ν⟫_ℝ := (mul_pos_iff_of_pos_left hr0).1 (by linarith)
      linarith
    · have h2 : c + (r * (t / ‖w‖) * ‖w‖⁻¹) • w ∈ U := by
        refine ball_bdist_subset c ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
          (by positivity), mul_assoc, inv_mul_cancel₀ hw0.ne', mul_one, ← hr]
        exact mul_lt_of_lt_one_right hr0 ((div_lt_one hw0).2 ht)
      have h3 := hf _ h2
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h3
      have h4 : r * (t / ‖w‖) * ‖w‖⁻¹ * ‖w‖ ^ 2 = r * t := by field_simp
      rw [h4] at h3
      exact (mul_lt_mul_iff_right₀ hr0).1 (by linarith)
  have h2 : w = ‖w‖ • ν := by
    have h3 : ‖w - ‖w‖ • ν‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, hν.1, norm_norm, real_inner_smul_right]
      nlinarith
    have h4 : ‖w - ‖w‖ • ν‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have h3 := hf η hη
  rw [h2, real_inner_smul_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hν.1, real_inner_comm, real_inner_comm c] at h3
  have := (mul_lt_mul_iff_right₀ hw0).1 h3
  linarith

lemma bdist_add_le {c c' ν : Config n} (hc : c ∈ U) (hν : Touches U c ν) (hc' : c' ∈ U) :
    bdist U c' + ⟪c', ν⟫_ℝ ≤ ⟪c, ν⟫_ℝ + bdist U c := by
  refine le_of_forall_lt fun t ht => ?_
  have hr := h.bdist_pos hc'
  have h1 : c' + max 0 (t - ⟪c', ν⟫_ℝ) • ν ∈ U := by
    refine ball_bdist_subset c' ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν.1, mul_one,
      Real.norm_of_nonneg (le_max_left _ _)]
    exact max_lt hr (by linarith)
  have h2 := h.inner_lt_of_touches hc hν h1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν.1] at h2
  have := le_max_right 0 (t - ⟪c', ν⟫_ℝ)
  linarith

/-- The largest ball about `c` touches the boundary, and it does so in the radial direction or in a
direction in which some electron with `cⱼ ≠ 0` does not move. Here `⟪c, ν⟫` is positive for all
directions `ν` in which it touches. -/
lemma radial_or {c : Config n} (hc : c ∈ U) (hpos : ∀ ν, Touches U c ν → 0 < ⟪c, ν⟫_ℝ) :
    Touches U c (‖c‖⁻¹ • c) ∨ ∃ ν, Touches U c ν ∧ ∃ j, pos c j ≠ 0 ∧ pos ν j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hr := h.bdist_pos hc
  obtain ⟨ρ', hρ', h3⟩ := h.larger_ball c (bdist U c) hr (ball_bdist_subset c) fun ν hν hνU => by
    refine ⟨?_, h2 ν ⟨hν, hνU⟩⟩
    by_contra h4
    push Not at h4
    have h5 := hpos ν ⟨hν, hνU⟩
    have h6 : ‖c - ⟪c, ν⟫_ℝ • ν‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, hν, mul_one, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
      nlinarith
    have h7 : c = ⟪c, ν⟫_ℝ • ν := by
      have h8 : ‖c - ⟪c, ν⟫_ℝ • ν‖ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _))
      exact sub_eq_zero.1 (norm_eq_zero.1 h8)
    have h8 : ‖c‖ = ⟪c, ν⟫_ℝ := by
      conv_lhs => rw [h7]
      rw [norm_smul, hν, mul_one, Real.norm_of_nonneg h5.le]
    have h9 : ‖c‖⁻¹ • c = ν := by
      rw [h8]
      conv_lhs => rw [h7]
      rw [smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
        inv_mul_cancel₀ h5.ne', one_smul]
    exact h1 (h9 ▸ ⟨hν, hνU⟩)
  exact absurd (h.le_bdist h3) (not_le.2 hρ')

/-- Near a point `D ω` where the largest ball about zero touches the boundary. -/
lemma near_contact {c ω ν : Config n} (hω : Touches U 0 ω) (hc : c ∈ U) (hν : Touches U c ν) :
    bdist U 0 - ‖bdist U 0 • ω - c‖ ≤ ⟪c, ν⟫_ℝ ∧
      bdist U 0 * ‖ν - ω‖ ^ 2 ≤ 4 * ‖bdist U 0 • ω - c‖ := by
  set D := bdist U 0 with hD
  have h1 : D ≤ ⟪c, ν⟫_ℝ + bdist U c := by
    have := h.bdist_add_le hc hν h.zero_mem
    rwa [inner_zero_left, add_zero] at this
  have h2 : bdist U c ≤ ‖D • ω - c‖ := bdist_le (by simpa using hω.2)
  have h3 : ⟪D • ω - c, ν⟫_ℝ ≤ ‖D • ω - c‖ := by
    have := real_inner_le_norm (D • ω - c) ν
    rwa [hν.1, mul_one] at this
  have h4 : -‖D • ω - c‖ ≤ ⟪D • ω - c, ν⟫_ℝ := by
    have := abs_le.1 (abs_real_inner_le_norm (D • ω - c) ν)
    rw [hν.1, mul_one] at this
    exact this.1
  refine ⟨by linarith, ?_⟩
  rw [inner_sub_left, real_inner_smul_left] at h4
  rw [norm_sub_sq_real, hν.1, hω.1, real_inner_comm]
  linarith

end IsExponentDomain

/-! ## The sum of the length and the distance to the boundary -/

/-- A function that varies at most quadratically is constant. -/
lemma eq_of_quadratic_bound {H : ℝ → ℝ} {K a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, |H s' - H s| ≤ K * (s' - s) ^ 2) : H b = H a := by
  have h1 : ∀ s ∈ Set.Icc a b, HasDerivWithinAt H 0 (Set.Icc a b) s := by
    intro s hs
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [smul_zero, sub_zero]
    have h2 : (fun s' => H s' - H s) =O[𝓝[Set.Icc a b] s] fun s' => (s' - s) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound K ?_
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact h s hs s' hs'
    refine h2.trans_isLittleO (Asymptotics.IsLittleO.mono ?_ nhdsWithin_le_nhds)
    have h3 := Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
    have h4 : Tendsto (fun s' => s' - s) (𝓝 s) (𝓝 0) := by
      have : Continuous fun s' : ℝ => s' - s := by fun_prop
      simpa using this.tendsto s
    exact h3.comp_tendsto h4
  exact constant_of_has_deriv_right_zero (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => (h1 s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) b ⟨hab, le_rfl⟩

lemma norm_sub_inner_le {c c' : Config n} {m : ℝ} (hm : 0 < m) (hc : m ≤ ‖c‖) :
    ‖c'‖ - ⟪c', ‖c‖⁻¹ • c⟫_ℝ ≤ ‖c' - c‖ ^ 2 / (2 * m) := by
  have hc0 : 0 < ‖c‖ := hm.trans_le hc
  have h1 : ‖c‖ * (‖c'‖ - ⟪c', ‖c‖⁻¹ • c⟫_ℝ) ≤ ‖c' - c‖ ^ 2 / 2 := by
    rw [real_inner_smul_right, mul_sub, mul_inv_cancel_left₀ hc0.ne', norm_sub_sq_real]
    nlinarith [sq_nonneg (‖c'‖ - ‖c‖)]
  have h2 : 0 ≤ ‖c'‖ - ⟪c', ‖c‖⁻¹ • c⟫_ℝ := by
    have h3 := real_inner_le_norm c' (‖c‖⁻¹ • c)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne', mul_one] at h3
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The lemma on constants.** If the largest balls about all points of a segment touch in the
radial direction, then `|c| + dist(c, ∂U)` is constant on the segment. -/
lemma IsExponentDomain.eq_of_radial_segment (h : IsExponentDomain U) {c v : Config n} {m a b : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (h1 : ∀ s ∈ Set.Icc a b, c + s • v ∈ U ∧ m ≤ ‖c + s • v‖ ∧
      Touches U (c + s • v) (‖c + s • v‖⁻¹ • (c + s • v))) :
    ‖c + b • v‖ + bdist U (c + b • v) = ‖c + a • v‖ + bdist U (c + a • v) := by
  have h2 : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b,
      ‖c + s' • v‖ + bdist U (c + s' • v) - (‖c + s • v‖ + bdist U (c + s • v)) ≤
        ‖v‖ ^ 2 / (2 * m) * (s' - s) ^ 2 := by
    intro s hs s' hs'
    obtain ⟨u1, u2, u3⟩ := h1 s hs
    have h3 := h.bdist_add_le u1 u3 (h1 s' hs').1
    have h4 := norm_sub_inner_le (c' := c + s' • v) hm u2
    have h5 : ⟪c + s • v, ‖c + s • v‖⁻¹ • (c + s • v)⟫_ℝ = ‖c + s • v‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
        inv_mul_cancel_left₀ (hm.trans_le u2).ne']
    have h6 : c + s' • v - (c + s • v) = (s' - s) • v := by module
    rw [h6, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h4
    rw [h5] at h3
    have h7 : (s' - s) ^ 2 * ‖v‖ ^ 2 / (2 * m) = ‖v‖ ^ 2 / (2 * m) * (s' - s) ^ 2 := by ring
    linarith
  refine eq_of_quadratic_bound (H := fun s => ‖c + s • v‖ + bdist U (c + s • v)) hab
    (K := ‖v‖ ^ 2 / (2 * m)) fun s hs s' hs' => abs_le.2 ⟨?_, h2 s hs s' hs'⟩
  have := h2 s' hs' s hs
  nlinarith

end MolecularGround
