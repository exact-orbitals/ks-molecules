module

public import MolecularGround.Analysis.StayingWeight

/-!
# The weight and the cutoff for the electrons that leave

The weight `escapeWeight A ν ρ` is homogeneous of degree one in `(ρ, X)`, so its derivatives are
bounded uniformly in `ρ` (`exists_escapeWeight_bound`). For fixed `ρ` it is at most `2ρ - |X|`, and
for `ρ → ∞` it increases to `|X| - A (|X| - ν · X)`, which is positive for directions near `ν`. A
second lemma gives a cutoff that is one in a cone about a unit vector and zero outside a larger cone
(`exists_coneCutoff`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight `(1 - A) |X| + A ν · X - 2 (√(ρ² + |X|²) - ρ)`. -/
def escapeWeight (A : ℝ) (ν : E) (ρ : ℝ) (X : E) : ℝ :=
  (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ - 2 * (√(ρ ^ 2 + ‖X‖ ^ 2) - ρ)

lemma contDiffOn_escapeWeight (A : ℝ) (ν : E) (ρ : ℝ) :
    ContDiffOn ℝ ∞ (escapeWeight A ν ρ) {0}ᶜ := by
  intro X hX
  have h1 : 0 < ρ ^ 2 + ‖X‖ ^ 2 := by
    have := norm_pos_iff.2 (show X ≠ 0 from hX)
    positivity
  have h2 : ContDiffAt ℝ ∞ (fun X : E => √(ρ ^ 2 + ‖X‖ ^ 2)) X :=
    (contDiffAt_const.add (contDiffAt_id.norm_sq ℝ)).sqrt h1.ne'
  exact ((((contDiffAt_const.mul (contDiffAt_norm ℝ hX)).add
    (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).sub
      (contDiffAt_const.mul (h2.sub contDiffAt_const)))).contDiffWithinAt

lemma escapeWeight_le {A : ℝ} (ν : E) (ρ : ℝ) (X : E) :
    escapeWeight A ν ρ X ≤ (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ := by
  have h1 : ρ ≤ √(ρ ^ 2 + ‖X‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖X‖])
  rw [escapeWeight]
  linarith

lemma escapeWeight_le_sub {A : ℝ} (hA : 0 ≤ A) {ν : E} (hν : ‖ν‖ = 1) (ρ : ℝ) (X : E) :
    escapeWeight A ν ρ X ≤ 2 * ρ - ‖X‖ := by
  have h1 : ‖X‖ ≤ √(ρ ^ 2 + ‖X‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ρ])
  have h2 : ⟪ν, X⟫_ℝ ≤ ‖X‖ := by simpa [hν] using real_inner_le_norm ν X
  rw [escapeWeight]
  nlinarith

lemma tendsto_escapeWeight (A : ℝ) (ν X : E) :
    Tendsto (fun k : ℕ => escapeWeight A ν k X) atTop
      (𝓝 ((1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ)) := by
  have h1 : Tendsto (fun k : ℕ => √((k : ℝ) ^ 2 + ‖X‖ ^ 2) - k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => ‖X‖ ^ 2 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop _
    refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ h2
    · exact sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖X‖]))
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity), add_sq,
        show 2 * (‖X‖ ^ 2 / (k : ℝ)) * k = 2 * ‖X‖ ^ 2 by field_simp]
      nlinarith [sq_nonneg (‖X‖ ^ 2 / (k : ℝ)), sq_nonneg ‖X‖]
  have h3 := (h1.const_mul 2).const_sub ((1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ)
  rwa [mul_zero, sub_zero] at h3

/-- The derivatives of `X ↦ h (ρ, X)` for a homogeneous function `h` of degree one, uniformly in
`ρ`. -/
lemma exists_iteratedFDeriv_slice_le [FiniteDimensional ℝ E] {h : ℝ × E → ℝ}
    (hh : ContDiffOn ℝ ∞ h {0}ᶜ) (hom : ∀ t > 0, ∀ p ≠ 0, h (t • p) = t * h p) {k : ℕ}
    (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (X : E), X ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun X => h (ρ, X)) X‖ ≤ C * ‖X‖ ^ (1 - k : ℤ) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_le hh (d := 1) (c := fun _ => 0)
    (fun t ht p hp => by rw [hom t ht p hp, Real.rpow_one, add_zero]) (k := k) (by omega)
  refine ⟨C, hC, fun ρ X hX => ?_⟩
  have hX0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  have h1 : ∀ Y : E, ‖Y‖ ≤ ‖(ρ, Y)‖ := fun Y => norm_snd_le (ρ, Y)
  obtain ⟨g, hg, hgh⟩ := exists_smooth_extension hh (half_pos hX0)
  have h2 : (fun Y : E => h (ρ, Y)) =ᶠ[𝓝 X] fun Y => (fun p => g ((ρ, 0) + p))
      (ContinuousLinearMap.inr ℝ ℝ E Y) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show X ∈ {Y : E | ‖X‖ / 2 < ‖Y‖} from half_lt_self hX0)] with Y (hY : ‖X‖ / 2 < ‖Y‖)
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    exact (hgh _ (hY.trans_le (h1 Y))).symm
  rw [(h2.iteratedFDeriv ℝ k).self_of_nhds]
  refine (norm_iteratedFDeriv_comp_le (L := ContinuousLinearMap.inr ℝ ℝ E)
    (fun z => by simp [Prod.norm_def]) (hg.comp (contDiff_const.add contDiff_id)) k X).trans ?_
  change ‖iteratedFDeriv ℝ k (fun p => g ((ρ, 0) + p)) _‖ ≤ _
  rw [iteratedFDeriv_comp_add_left, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero,
    zero_add]
  have h4 : g =ᶠ[𝓝 (ρ, X)] h := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (ρ, X) ∈ {p : ℝ × E | ‖X‖ / 2 < ‖p‖} from (half_lt_self hX0).trans_le (h1 X))]
      with p hp using hgh p hp
  rw [(h4.iteratedFDeriv ℝ k).self_of_nhds]
  refine (hb _ (norm_pos_iff.1 (hX0.trans_le (h1 X)))).trans (mul_le_mul_of_nonneg_left ?_ hC)
  refine (Real.rpow_le_rpow_of_nonpos hX0 (h1 X) (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)).trans (le_of_eq ?_)
  rw [← Real.rpow_intCast]
  push_cast
  rfl

/-- **The derivatives of the weight**, uniformly in `ρ`. -/
lemma exists_escapeWeight_bound [FiniteDimensional ℝ E] (A : ℝ) (ν : E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ρ : ℝ) (X : E), X ≠ 0 → ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (escapeWeight A ν ρ) X‖ ≤ C * ‖X‖ ^ (1 - j : ℤ) := by
  have s1 : ContDiffOn ℝ ∞ (fun X : E => (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ) {0}ᶜ := fun X hX =>
    ((contDiffAt_const.mul (contDiffAt_norm ℝ hX)).add
      (contDiffAt_const.mul (contDiffAt_const.inner ℝ contDiffAt_id))).contDiffWithinAt
  have s2 : ContDiffOn ℝ ∞ (fun p : ℝ × E => √(p.1 ^ 2 + ‖p.2‖ ^ 2) - p.1) {0}ᶜ := by
    intro p hp
    have h1 : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := by
      rcases ne_or_eq p.1 0 with h | h
      · positivity
      · have : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
        have := norm_pos_iff.2 this
        positivity
    exact ((((contDiffAt_fst.pow 2).add (contDiffAt_snd.norm_sq ℝ)).sqrt h1.ne').sub
      contDiffAt_fst).contDiffWithinAt
  have h1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ j → ∀ X : E, X ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun X : E => (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ) X‖ ≤
        C * ‖X‖ ^ (1 - j : ℝ)) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, le_rfl, fun h => absurd hj (by omega)⟩
    obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le s1 (d := 1) (c := fun _ => 0)
      (fun t ht X _ => by
        rw [norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, Real.rpow_one]
        ring) hj
    exact ⟨C, hC, fun _ => h⟩
  have h2 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ j → ∀ (ρ : ℝ) (X : E), X ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun X : E => √(ρ ^ 2 + ‖X‖ ^ 2) - ρ) X‖ ≤
        C * ‖X‖ ^ (1 - j : ℤ)) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, le_rfl, fun h => absurd hj (by omega)⟩
    obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_slice_le s2 (fun t ht p _ => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
      rw [show (t * p.1) ^ 2 + (t * ‖p.2‖) ^ 2 = t ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
      ring) (k := j) (by omega)
    exact ⟨C, hC, fun _ => h⟩
  choose C₁ hC₁ h1 using h1
  choose C₂ hC₂ h2 using h2
  refine ⟨∑ j ∈ Finset.Icc 1 4, (C₁ j + 2 * C₂ j), Finset.sum_nonneg fun j _ => by
    have := hC₁ j
    have := hC₂ j
    positivity, fun ρ X hX j hj => ?_⟩
  have hj1 := (Finset.mem_Icc.1 hj).1
  have hr : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hn : ({0}ᶜ : Set E) ∈ 𝓝 X := isOpen_compl_singleton.mem_nhds hX
  have t1 : ContDiffAt ℝ j (fun X : E => (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ) X :=
    (s1.contDiffAt hn).of_le (by exact_mod_cast le_top)
  have t2 : ContDiffAt ℝ j (fun X : E => √(ρ ^ 2 + ‖X‖ ^ 2) - ρ) X := by
    have h3 : 0 < ρ ^ 2 + ‖X‖ ^ 2 := by positivity
    exact ((contDiffAt_const.add (contDiffAt_id.norm_sq ℝ)).sqrt h3.ne').sub contDiffAt_const
  have e1 : escapeWeight A ν ρ = (fun X : E => (1 - A) * ‖X‖ + A * ⟪ν, X⟫_ℝ) -
      (2 : ℝ) • fun X : E => √(ρ ^ 2 + ‖X‖ ^ 2) - ρ := rfl
  have t3 : ContDiffAt ℝ j ((2 : ℝ) • fun X : E => √(ρ ^ 2 + ‖X‖ ^ 2) - ρ) X :=
    contDiffAt_const.smul t2
  have b1 := h1 j hj1 X hX
  rw [show (1 - j : ℝ) = ((1 - j : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast] at b1
  have b2 := h2 j hj1 ρ X hX
  rw [e1, iteratedFDeriv_sub_apply t1 t3,
    iteratedFDeriv_const_smul_apply t2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun j => C₁ j + 2 * C₂ j) (fun j _ => by
      have := hC₁ j
      have := hC₂ j
      positivity) hj) (zpow_nonneg hr.le _))
  linarith

/-! ## The cutoff -/

/-- A cutoff to the directions near `z` and to large distances. It is one in a smaller cone and its
derivatives are bounded. -/
lemma exists_coneCutoff [FiniteDimensional ℝ E] (z : E) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x, ψ x ≠ 0 → R ≤ ‖x‖ ∧ (1 - κ) * ‖x‖ ≤ ⟪z, x⟫_ℝ) ∧
      (∀ x, 2 * R ≤ ‖x‖ → (1 - κ / 2) * ‖x‖ ≤ ⟪z, x⟫_ℝ → ψ x = 1) ∧
      (∀ x x', ‖x'‖ = ‖x‖ → ⟪z, x'⟫_ℝ = ⟪z, x⟫_ℝ → ψ x' = ψ x) ∧
      ∀ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ C := by
  set h : E → ℝ := fun x =>
    Real.smoothTransition ((⟪z, x⟫_ℝ * ‖x‖⁻¹ - (1 - κ)) * (κ / 2)⁻¹) with hh
  set χ : E → ℝ := fun x => Real.smoothTransition (‖x‖ ^ 2 * (R ^ 2)⁻¹ - 1) with hχ
  have s1 : ContDiffOn ℝ ∞ h {0}ᶜ := fun x hx =>
    (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((((contDiffAt_const.inner ℝ contDiffAt_id).mul ((contDiffAt_norm ℝ hx).inv
        (norm_ne_zero_iff.2 hx))).sub contDiffAt_const).mul contDiffAt_const)).contDiffWithinAt
  have s2 : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_id.norm_sq ℝ).mul contDiff_const).sub contDiff_const)
  obtain ⟨g, hg, hgh⟩ := exists_smooth_extension s1 hR
  have h0 : ∀ x, χ x ≠ 0 → R < ‖x‖ := by
    intro x hx
    by_contra h1
    refine hx (Real.smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h1) 2
  have h1 : ∀ x, 2 * R ≤ ‖x‖ → χ x = 1 := by
    intro x hx
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  have e1 : ∀ x, g x * χ x = h x * χ x := by
    intro x
    by_cases hx : χ x = 0
    · rw [hx, mul_zero, mul_zero]
    · rw [hgh x (h0 x hx)]
  have hh0 : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsm : ContDiff ℝ ∞ fun x => g x * χ x := hg.mul s2
  refine ⟨fun x => g x * χ x, hsm, fun x => ?_, fun x hx => ?_, fun x hx hxz => ?_,
    fun x x' hx hxz => ?_, fun k => ?_⟩
  · simp only [e1]
    exact ⟨mul_nonneg (hh0 x).1 (hχ0 x).1,
      (mul_le_of_le_one_right (hh0 x).1 (hχ0 x).2).trans (hh0 x).2⟩
  · simp only [e1] at hx
    have hx1 := h0 x (right_ne_zero_of_mul hx)
    have hx0 : 0 < ‖x‖ := hR.trans hx1
    refine ⟨hx1.le, ?_⟩
    by_contra h2
    refine left_ne_zero_of_mul hx (Real.smoothTransition.zero_of_nonpos ?_)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [sub_nonpos, ← div_eq_mul_inv, div_le_iff₀ hx0]
    exact (not_le.1 h2).le
  · have hx0 : 0 < ‖x‖ := by linarith
    change g x * χ x = 1
    rw [e1, h1 x hx, mul_one]
    refine Real.smoothTransition.one_of_one_le ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, le_sub_iff_add_le,
      ← div_eq_mul_inv, le_div_iff₀ hx0]
    linarith
  · change g x' * χ x' = g x * χ x
    rw [e1, e1]
    simp only [hh, hχ, hx, hxz]
  · have hc : Continuous fun x => ‖iteratedFDeriv ℝ k (fun x => g x * χ x) x‖ :=
      (hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : E) (2 * R)).bddAbove_image hc.continuousOn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, fun x => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, e1, abs_of_nonneg
        (mul_nonneg (hh0 x).1 (hχ0 x).1)]
      exact (mul_le_of_le_one_right (hh0 x).1 (hχ0 x).2).trans (hh0 x).2
    obtain ⟨C₂, hC₂, hb⟩ := exists_norm_iteratedFDeriv_le s1 (d := 0) (c := fun _ => 0)
      (fun t ht x _ => by
        rw [Real.rpow_zero, one_mul, add_zero]
        simp only [hh, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right, mul_inv]
        congr 3
        field_simp) hk.ne'
    refine ⟨max C₁ (C₂ * (2 * R) ^ (0 - k : ℝ)), fun x => ?_⟩
    rcases le_or_gt ‖x‖ (2 * R) with hx | hx
    · exact (hC₁ ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have hx0 : 0 < ‖x‖ := by linarith
    have e2 : (fun x => g x * χ x) =ᶠ[𝓝 x] h := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show x ∈ {y : E | 2 * R < ‖y‖} from hx)] with y (hy : 2 * R < ‖y‖)
      rw [e1, h1 y hy.le, mul_one]
    rw [(e2.iteratedFDeriv ℝ k).self_of_nhds]
    refine (hb x (norm_pos_iff.1 hx0)).trans (mul_le_mul_of_nonneg_left ?_ hC₂)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.le (by
      rw [zero_sub]
      exact neg_nonpos.2 k.cast_nonneg)

end Weight

end MolecularGround
