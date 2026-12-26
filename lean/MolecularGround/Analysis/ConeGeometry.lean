module

public import MolecularGround.Analysis.PatchCutoff

/-!
# Cones of directions about a unit vector

An open cone of directions contains a round cone about some unit vector `ν` (`exists_direction`). In
the support of the cutoff the other electrons are near by (`coneRegion_geometry`). Where the cutoff
is not constant, the weight with `A = 4/κ` is smaller than `(D - δ)|X|`, up to a constant and an
exponential weight in the electrons that stay (`exponent_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The unit vectors in a round cone about `ν`. -/
def unitCap (ν : Config m) (κ : ℝ) : Set (Config m) := {X | ‖X‖ = 1 ∧ 1 - κ ≤ ⟪ν, X⟫_ℝ}

lemma isCompact_unitCap (ν : Config m) (κ : ℝ) : IsCompact (unitCap ν κ) := by
  refine (isCompact_sphere (0 : Config m) 1).of_isClosed_subset ?_ fun X hX => by simpa using hX.1
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ ν).continuous)

lemma mem_coneOver_unitCap {ν : Config m} {κ : ℝ} {X : Config m} (hX : X ≠ 0)
    (h : (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ) : X ∈ coneOver (unitCap ν κ) := by
  have hr : 0 < ‖X‖ := norm_pos_iff.2 hX
  refine ⟨‖X‖, hr, ‖X‖⁻¹ • X, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  · rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hr]
    exact h
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- An open cone of directions contains a round cone about each of its directions. -/
lemma IsDirectionCone.exists_round {𝒞 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) {ν : Config m}
    (hν : ‖ν‖ = 1) (hν𝒞 : ν ∈ 𝒞) : ∃ κ > 0, κ ≤ 1 / 2 ∧
      ∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞 := by
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 h𝒞.isOpen ν hν𝒞
  refine ⟨min (1 / 2) (η ^ 2 / 4), by positivity, min_le_left _ _, fun X hX h => ?_⟩
  have hr : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h1 : ‖X‖⁻¹ • X ∈ 𝒞 := by
    refine hb ?_
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
    have h2 : 1 - min (1 / 2) (η ^ 2 / 4) ≤ ‖X‖⁻¹ * ⟪X, ν⟫_ℝ := by
      rw [inv_mul_eq_div, le_div_iff₀ hr, real_inner_comm]
      exact h
    rw [norm_sub_sq_real, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', hν,
      real_inner_smul_left]
    have := min_le_right (1 / 2) (η ^ 2 / 4)
    nlinarith
  have h2 := h𝒞.smul_mem _ hr _ h1
  rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h2

/-- An open cone of directions contains a round cone. -/
lemma exists_direction {𝒞 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (hm : 1 ≤ m) :
    ∃ ν : Config m, ‖ν‖ = 1 ∧ ∃ κ > 0, κ ≤ 1 / 2 ∧
      ∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒞 := by
  obtain ⟨X₀, hX₀⟩ := h𝒞.nonempty
  have h0 : X₀ ≠ 0 := fun h => (h𝒞.separated X₀ hX₀).1 ⟨0, hm⟩ (by rw [h, pos_zero])
  have hr₀ : 0 < ‖X₀‖ := norm_pos_iff.2 h0
  have hν : ‖‖X₀‖⁻¹ • X₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr₀.ne']
  exact ⟨_, hν, h𝒞.exists_round hν (h𝒞.smul_mem _ (inv_pos.2 hr₀) _ hX₀)⟩

/-- The round cone about `ν`, without its boundary. -/
def roundCone (ν : Config m) (κ : ℝ) : Set (Config m) := {X | (1 - κ) * ‖X‖ < ⟪ν, X⟫_ℝ}

lemma isDirectionCone_roundCone {𝒞 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) {ν : Config m}
    (hν : ‖ν‖ = 1) {κ : ℝ} (hκ : 0 < κ) (h : roundCone ν κ ⊆ 𝒞) :
    IsDirectionCone (roundCone ν κ) where
  isOpen := isOpen_lt (continuous_const.mul continuous_norm)
    (continuous_const.inner continuous_id)
  nonempty := ⟨ν, by
    change (1 - κ) * ‖ν‖ < ⟪ν, ν⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hν]
    linarith⟩
  smul_mem t ht X hX := by
    change (1 - κ) * ‖t • X‖ < ⟪ν, t • X⟫_ℝ
    rw [norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, mul_left_comm]
    exact mul_lt_mul_of_pos_left hX ht
  separated X hX := h𝒞.separated X (h hX)

section Region

variable {e : Division n m q} {ν : Config m} {κ R : ℝ} {x : Config n}

/-- In the support of the cutoff the other electrons are near by. -/
lemma coneRegion_geometry (hν : ‖ν‖ = 1) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hx : x ∈ coneRegion e ν κ R) : (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ ∧
      R ≤ 2 * ‖e.leaving x‖ ∧ ‖e.staying x‖ ^ 2 ≤ 8 * κ * ‖e.leaving x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  have h3 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
    simpa [hν] using real_inner_le_norm ν (e.leaving x)
  have h4 := e.norm_sq_eq x
  have h5 := norm_leaving_le e x
  have h6 := norm_nonneg (e.leaving x)
  have h7 : ‖x‖ ≤ 2 * ‖e.leaving x‖ := by nlinarith [norm_nonneg x]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left h5 (by linarith)) h2, h1.trans h7, ?_⟩
  have h8 : (1 - κ) ^ 2 * ‖x‖ ^ 2 ≤ ‖e.leaving x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) (h2.trans h3) 2
  have h9 : ‖x‖ ^ 2 ≤ 4 * ‖e.leaving x‖ ^ 2 := by nlinarith [norm_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h9 hκ.le, sq_nonneg κ, sq_nonneg ‖x‖,
    mul_nonneg (sq_nonneg κ) (sq_nonneg ‖x‖)]

/-- **The weight where the cutoff is not constant.** -/
lemma exponent_le (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hR : 0 < R) {D δ b : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D)
    (hb : 0 < b) (hδb : δ * (4 / κ) ≤ b / 4) (hν : ‖ν‖ = 1) (ρ : ℝ)
    (hx : x ∉ coneInterior e ν κ R) :
    e.exponent D (fun X => δ * escapeWeight (4 / κ) ν ρ X) x + b / 4 * ‖e.staying x‖ ≤
      (D + δ + b / 4) * (2 * R) + ((D - δ) * ‖e.leaving x‖ + b / 2 * ‖e.staying x‖) := by
  have h1 := escapeWeight_le (A := 4 / κ) ν ρ (e.leaving x)
  have hr := norm_nonneg (e.leaving x)
  have hs := norm_nonneg (e.staying x)
  have hA : 0 < 4 / κ := by positivity
  rw [Division.exponent]
  by_cases h2 : ‖x‖ ≤ 2 * R
  · have h3 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
      simpa [hν] using real_inner_le_norm ν (e.leaving x)
    have h4 : escapeWeight (4 / κ) ν ρ (e.leaving x) ≤ ‖e.leaving x‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hA.le]
    have h5 := (norm_leaving_le e x).trans h2
    have h6 := (norm_staying_le e x).trans h2
    have h7 := mul_le_mul_of_nonneg_left h4 hδ.le
    have h8 : 0 ≤ (D - δ) * ‖e.leaving x‖ := mul_nonneg (by linarith) hr
    have h9 : 0 ≤ b / 2 * ‖e.staying x‖ := by positivity
    have h10 : (D + δ) * ‖e.leaving x‖ ≤ (D + δ) * (2 * R) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    have h11 : b / 4 * ‖e.staying x‖ ≤ b / 4 * (2 * R) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    linarith
  · have h3 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * ‖x‖ := by
      by_contra h
      exact hx ⟨not_le.1 h2, not_le.1 h⟩
    have h4 := e.norm_le_add x
    have h5 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * (‖e.leaving x‖ + ‖e.staying x‖) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have h6 : 4 / κ * ⟪ν, e.leaving x⟫_ℝ ≤
        (4 / κ - 2) * (‖e.leaving x‖ + ‖e.staying x‖) := by
      refine (mul_le_mul_of_nonneg_left h5 hA.le).trans (le_of_eq ?_)
      field_simp
      ring
    have h7 : escapeWeight (4 / κ) ν ρ (e.leaving x) ≤
        -‖e.leaving x‖ + 4 / κ * ‖e.staying x‖ := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hδ.le
    have h9 := mul_le_mul_of_nonneg_right hδb hs
    have h10 : 0 ≤ (D + δ + b / 4) * (2 * R) := by
      have : 0 ≤ D := by linarith
      positivity
    linarith

end Region

end MolecularGround
