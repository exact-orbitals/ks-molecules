module

public import MolecularGround.Analysis.FlatAverages
public import MolecularGround.Analysis.ScaledAverage
public import MolecularGround.Analysis.SectorGradient

/-!
# Small averages give a small function

Let `u` solve an equation with a source that is smaller than every power of `|X|`, times
`e^{-D|X|}`, over an open set of directions. If the averages of `e^{D|X|} |X|^γ u` against dilated
test functions are smaller than every power there, then the same holds for `e^{D|X|} u` in `L²`
(`exists_polynomialBound_of_averages`). A bound of the order `B` gives a bound of the order
`B - ε/2`, because the gradient has the order `B - 1 + ε/2` and the averages over balls of the
radius `|X|^{1-ε}` are small.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {e : Division n m q}

/-- A test function on every scale. -/
lemma exists_scaled_unit_test (m : ℕ) : ∃ ζ : Config m → ℝ, IsTest ζ ∧ ∀ s : ℝ,
    IsTest (fun z => Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • z)) ∧
      (∀ z, 0 ≤ Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • z)) ∧
      ∫ z, Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • z) = 1 ∧
      ∀ z, Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • z) ≠ 0 → ‖z‖ ≤ Real.exp (-s) := by
  let χ : ContDiffBump (0 : Config m) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h1 : IsTest (χ.normed volume) := ⟨χ.contDiff_normed, χ.hasCompactSupport_normed⟩
  refine ⟨χ.normed volume, h1, fun s => ⟨⟨contDiff_const.mul (h1.smooth.comp
    (contDiff_const_smul _)), (h1.compact.comp_smul (Real.exp_pos s).ne').mul_left⟩,
      fun z => mul_nonneg (Real.exp_pos _).le (χ.nonneg_normed _), ?_, fun z hz => ?_⟩⟩
  · rw [integral_const_mul, Measure.integral_comp_smul, χ.integral_normed, finrank_euclideanSpace,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_one, abs_of_pos
        (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    rw [mul_comm s, add_neg_cancel, Real.exp_zero]
  · have h2 : Real.exp s • z ∈ Function.support (χ.normed volume) := right_ne_zero_of_mul hz
    rw [χ.support_normed_eq] at h2
    have h3 := (mem_ball_zero_iff.1 h2).le
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
    rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos s)]
    exact h3

lemma flat_algebra {ε l τ B B' r CA CG v N Z : ℝ} (hε0 : 0 ≤ ε) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hv : 0 ≤ v) (hN : 0 ≤ N) (hCG : 0 ≤ CG) (m : ℕ) (h1 : B - ε / 2 ≤ B')
    (h2 : τ + (m * 3 : ℕ) ≤ B') (hZ : Z ≤ CG * Real.exp ((2 * (B - 1) + ε) * l)) :
    2 * ((r * Real.exp l + Real.exp (-(-(1 - ε) * l))) ^ (m * 3) * v *
      (CA * Real.exp (τ * l)) ^ 2) + 2 * (N * Real.exp (-(-(1 - ε) * l)) ^ 2) * Z ≤
        (2 * ((r + 1) ^ (m * 3) * v * CA ^ 2) + 2 * (N * CG)) * Real.exp (B' * l) ^ 2 := by
  have hL : 0 < Real.exp l := Real.exp_pos l
  have e1 : Real.exp (-(-(1 - ε) * l)) ≤ Real.exp l := Real.exp_le_exp.2 (by nlinarith)
  have e2 : (r * Real.exp l + Real.exp (-(-(1 - ε) * l))) ^ (m * 3) ≤
      (r + 1) ^ (m * 3) * Real.exp ((m * 3 : ℕ) * l) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have e3 : Real.exp ((m * 3 : ℕ) * l) * Real.exp (τ * l) ^ 2 ≤ Real.exp (B' * l) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (0 : ℝ) ≤ (m * 3 : ℕ) := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_right h2 hl
    have h5 := mul_nonneg h3 hl
    push_cast at *
    nlinarith
  have e4 : Real.exp (-(-(1 - ε) * l)) ^ 2 * Real.exp ((2 * (B - 1) + ε) * l) ≤
      Real.exp (B' * l) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_right h1 hl
    push_cast
    nlinarith
  calc _ ≤ 2 * ((r + 1) ^ (m * 3) * Real.exp ((m * 3 : ℕ) * l) * v *
        (CA * Real.exp (τ * l)) ^ 2) + 2 * (N * Real.exp (-(-(1 - ε) * l)) ^ 2) *
          (CG * Real.exp ((2 * (B - 1) + ε) * l)) := by gcongr
    _ = 2 * ((r + 1) ^ (m * 3) * v * CA ^ 2) * (Real.exp ((m * 3 : ℕ) * l) *
        Real.exp (τ * l) ^ 2) + 2 * (N * CG) * (Real.exp (-(-(1 - ε) * l)) ^ 2 *
          Real.exp ((2 * (B - 1) + ε) * l)) := by ring
    _ ≤ 2 * ((r + 1) ^ (m * 3) * v * CA ^ 2) * Real.exp (B' * l) ^ 2 +
        2 * (N * CG) * Real.exp (B' * l) ^ 2 := by gcongr
    _ = _ := by ring

/-- A bound near every point of a compact set. -/
lemma exists_polynomialBound_of_local {D w B : ℝ} {u : Config n → ℂ}
    (hu : AEStronglyMeasurable u volume) {K : Set (Config m)} (hK : IsCompact K)
    (h : ∀ X₀ ∈ K, ∃ U ∈ 𝓝 X₀, ∃ C, HasPolynomialBound e D U u w B C) :
    ∃ C, HasPolynomialBound e D K u w B C := by
  have mθ : AEStronglyMeasurable (fun x => Real.exp (D * ‖e.leaving x‖ +
      w * ‖e.staying x‖) • u x) volume :=
    (e.measurable_looseWeight D w).aestronglyMeasurable.smul hu
  refine hK.induction_on (p := fun s => ∃ C, HasPolynomialBound e D s u w B C)
    ⟨0, fun l _ => by simp⟩ (fun s t hst ⟨C, ht⟩ => ⟨C, fun l hl => ?_⟩) ?_ fun X₀ hX₀ => ?_
  · have h1 : {x | Real.exp (-l) • e.leaving x ∈ s} ⊆ {x | Real.exp (-l) • e.leaving x ∈ t} :=
      fun x hx => hst hx
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)).trans (ht l hl)
  · rintro s t ⟨C₁, h1⟩ ⟨C₂, h2⟩
    refine ⟨|C₁| + |C₂|, fun l hl => ?_⟩
    have h4 : {x : Config n | Real.exp (-l) • e.leaving x ∈ s ∪ t} =
        {x | Real.exp (-l) • e.leaving x ∈ s} ∪ {x | Real.exp (-l) • e.leaving x ∈ t} := rfl
    rw [h4, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_restrict_union_le mθ _ _).trans (add_le_add
      ((h1 l hl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)))
      ((h2 l hl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))))
  · obtain ⟨U, hU, h1⟩ := h X₀ hX₀
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h1⟩

/-- **From the order `B` to the order `B'`**, near one position. -/
theorem exists_near_polynomialBound (hWI : WeightedIdentity) (mol : Molecule) (E : ℝ) {D : ℝ}
    (hD : 0 < D) (hm : 1 ≤ m) {𝒞 O K' : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (hO : IsOpen O)
    (hO𝒞 : O ⊆ 𝒞) (hOK : O ⊆ K') {A : ℝ} (hA0 : 0 ≤ A) {u lu : Config n → ℂ}
    {du : Fin n × Fin 3 → Config n → ℂ} (hu : HasH2Laplacian u du lu)
    (hbd : ∀ ν : Config m, ‖ν‖ = 1 → (∃ t : ℝ, 0 < t ∧ t • ν ∈ O) → ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ), e.HasBounds h ν D b A k fun _ => u)
    {w B₁ C₁ : ℝ} (hw : 0 < w) (hstay : HasPolynomialBound e D K' u w B₁ C₁) {ε τ B B' : ℝ}
    (hε : 0 < ε)
    (hav : ∀ (ζ : Config m → ℝ) (_ : IsTest ζ) (H : OpenTest 𝒞), (∀ x ∉ O, H x = 0) →
      ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ a : Config m,
        eLpNorm (e.average (fun X => (Real.exp (-(1 - ε) * l * (m * 3 : ℕ)) *
          ζ (Real.exp (-(1 - ε) * l) • (X - a))) *
            (H (Real.exp (-l) • X) * Real.exp (D * ‖X‖))) u) 2 volume ≤
          ENNReal.ofReal (C * Real.exp (τ * l)))
    (h1 : B - ε / 2 ≤ B') (h2 : τ + (m * 3 : ℕ) ≤ B') (h3 : B' ≤ B)
    (hB : ∀ K ⊆ O, IsCompact K → ∃ C, HasPolynomialBound e D K u 0 B C)
    (hf : ∀ K ⊆ O, IsCompact K → ∃ C, HasPolynomialBound e D K (mol.shifted E u lu) 0 (B - 1) C)
    {X₀ : Config m} (hX₀ : X₀ ∈ O) :
    ∃ U ∈ 𝓝 X₀, ∃ C, HasPolynomialBound e D U u 0 B' C := by
  obtain ⟨H, η, K, c, r, CG, l₀, hK, hKO, hHK, hH1, hHr, hr, hηc, hη1, hc, hηc1, hCG, hl₀, hgrad⟩ :=
    exists_sector_gradient (e := e) hWI mol E hD hm h𝒞 hO hO𝒞 hA0 hu hbd hε hB hf hX₀
  obtain ⟨ζ, hζ, hζs⟩ := exists_scaled_unit_test m
  obtain ⟨CA, hCA, hav⟩ := hav ζ hζ H fun x hx => hHK x fun h => hx (hKO h)
  obtain ⟨Cu, hCu⟩ := hB K hKO hK
  have hu2 := hu.hasH1Gradient.memLp
  have hcl := e.continuous_leaving
  have hcs := e.continuous_staying
  set W : Config n → ℝ := fun x => Real.exp (D * ‖e.leaving x‖) with hW
  set v := volume.real (Metric.ball (0 : Config m) 1) with hv
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  set Cg := 2 * ((r + 1) ^ (m * 3) * v * CA ^ 2) + 2 * (N * CG) with hCg
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hCg0 : 0 ≤ Cg := by positivity
  set δ := w * c with hδ
  have hδ0 : 0 < δ := by positivity
  set C₂ := Real.exp ((B₁ + -B') ^ 2 / (2 * δ)) with hC₂
  have hUK : {X | H X = 1} ⊆ K := fun X hX => by
    by_contra h4
    have h5 : H X = 1 := hX
    rw [hHK X h4] at h5
    exact zero_ne_one h5
  refine ⟨{X | H X = 1}, hH1, √Cg + |C₁| * C₂ + |Cu| * Real.exp ((B - B') * l₀), fun l hl => ?_⟩
  set S : Set (Config n) := {x | Real.exp (-l) • e.leaving x ∈ {X | H X = 1}} with hS
  have hSK : S ⊆ {x | Real.exp (-l) • e.leaving x ∈ K} := fun x hx => hUK hx
  have hCsum : ∀ {a : ℝ}, a ≤ √Cg + |C₁| * C₂ + |Cu| * Real.exp ((B - B') * l₀) →
      ENNReal.ofReal (a * Real.exp (B' * l)) ≤ ENNReal.ofReal
        ((√Cg + |C₁| * C₂ + |Cu| * Real.exp ((B - B') * l₀)) * Real.exp (B' * l)) := fun ha =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  simp only [zero_mul, add_zero]
  rcases lt_or_ge l l₀ with hll | hll
  · -- Small distances.
    have h4 := (eLpNorm_mono_measure _ (Measure.restrict_mono hSK le_rfl)).trans (hCu l hl)
    simp only [zero_mul, add_zero] at h4
    refine h4.trans (le_trans (ENNReal.ofReal_le_ofReal ?_)
      (hCsum (a := |Cu| * Real.exp ((B - B') * l₀)) (le_add_of_nonneg_left (by positivity))))
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hll.le (sub_nonneg.2 h3)]
  obtain ⟨G, hG, hGb⟩ := hgrad l hll
  set g : Config n → ℂ := fun x => W x •
    ((H (Real.exp (-l) • e.leaving x) * η (Real.exp (-l) • e.staying x)) • u x) with hg
  set s := -(1 - ε) * l with hs
  obtain ⟨t1, t2, t3, t4⟩ := hζs s
  -- The averages.
  have hS2 : ∀ a, ∫ y, ‖e.average (fun X => Real.exp (s * (m * 3 : ℕ)) *
      ζ (Real.exp s • (X - a))) g y‖ ^ 2 ≤ (CA * Real.exp (τ * l)) ^ 2 := fun a => by
    have h4 := hav l hl a
    set F := e.average (fun X => (Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • (X - a))) *
      (H (Real.exp (-l) • X) * Real.exp (D * ‖X‖))) u with hF
    have h5 : ∀ y, e.average (fun X => Real.exp (s * (m * 3 : ℕ)) * ζ (Real.exp s • (X - a))) g y =
        η (Real.exp (-l) • y) • F y := fun y => by
      rw [hF, Division.average, Division.average, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [hg, hW, e.leaving_join, e.staying_join, smul_smul]
      congr 1
      ring
    refine le_trans ?_ (integral_sq_le_sq_of_eLpNorm_le (by positivity) h4)
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (MemLp.integrable_norm_pow (h4.trans_lt ENNReal.ofReal_lt_top) two_ne_zero)
      (ae_of_all _ fun y => ?_)
    simp only [h5]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη1 _)
  have hg2 := e.integral_sq_le_of_averages t1 t2 t3 (Real.exp_pos _).le t4 hG (r := r * Real.exp l)
    (by positivity) (fun x hx => by
      have h4 := hHr _ (left_ne_zero_of_mul (left_ne_zero_of_smul (right_ne_zero_of_smul hx)))
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀
        (Real.exp_pos l)] at h4
      rwa [mul_comm]) hS2
  have hg3 : eLpNorm g 2 volume ≤ ENNReal.ofReal (√Cg * Real.exp (B' * l)) := by
    have h4 := hg2.trans (flat_algebra hε.le hl hr hv0 (Nat.cast_nonneg _) hCG m h1 h2 hGb)
    have h5 := eLpNorm_le_ofReal_sqrt hG.memLp h4
    rwa [Real.sqrt_mul hCg0, Real.sqrt_sq (Real.exp_pos _).le] at h5
  -- The other electrons are close or far.
  set F₂ : Config n → ℂ := fun x => Real.exp (-(δ * Real.exp l)) •
    (Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) • u x) with hF₂
  have mF₂ : AEStronglyMeasurable F₂ volume := by
    have h4 : AEStronglyMeasurable (fun x => Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) •
      u x) volume :=
      (e.measurable_looseWeight D w).aestronglyMeasurable.smul hu2.aestronglyMeasurable
    exact h4.const_smul (Real.exp (-(δ * Real.exp l)))
  have hF₂b : eLpNorm F₂ 2 (volume.restrict S) ≤
      ENNReal.ofReal (|C₁| * C₂ * Real.exp (B' * l)) := by
    have h4 : S ⊆ {x | Real.exp (-l) • e.leaving x ∈ K'} := fun x hx => hOK (hKO (hSK hx))
    have h5 := (eLpNorm_mono_measure _ (Measure.restrict_mono h4 le_rfl)).trans (hstay l hl)
    rw [show F₂ = Real.exp (-(δ * Real.exp l)) • fun x => Real.exp (D * ‖e.leaving x‖ +
      w * ‖e.staying x‖) • u x from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal
        (Real.exp_pos _).le]
    refine (mul_le_mul_right h5 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := exp_mul_exp_neg_exp_le hδ0 B₁ (-B') hl
    rw [neg_mul, neg_neg, ← hC₂] at h6
    calc Real.exp (-(δ * Real.exp l)) * (C₁ * Real.exp (B₁ * l)) =
          C₁ * (Real.exp (B₁ * l) * Real.exp (-(δ * Real.exp l))) := by ring
      _ ≤ |C₁| * (Real.exp (B₁ * l) * Real.exp (-(δ * Real.exp l))) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * (C₂ * Real.exp (B' * l)) := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = _ := by ring
  have mW : Continuous W := Real.continuous_exp.comp (continuous_const.mul hcl.norm)
  have mS : MeasurableSet S := ((isClosed_singleton (x := (1 : ℝ))).preimage
    (H.smooth.continuous.comp ((continuous_const_smul (Real.exp (-l))).comp hcl))).measurableSet
  have h4 : eLpNorm (fun x => W x • u x) 2 (volume.restrict S) ≤
      eLpNorm ((fun x => ‖g x‖) + fun x => ‖F₂ x‖) 2 (volume.restrict S) := by
    refine eLpNorm_mono_ae (mW.aestronglyMeasurable.smul hu2.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem mS] with x hx
    have h5 : H (Real.exp (-l) • e.leaving x) = 1 := hx
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    by_cases h6 : ‖Real.exp (-l) • e.staying x‖ ≤ c
    · have h7 : g x = W x • u x := by
        simp only [hg]
        rw [h5, hηc1 _ h6, one_mul, one_smul]
      rw [h7]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
      have h7 : c * Real.exp l ≤ ‖e.staying x‖ := by
        have h8 := (not_le.1 h6).le
        rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_inv_mul,
          le_div_iff₀ (Real.exp_pos l)] at h8
      simp only [hF₂, smul_smul]
      rw [norm_smul, norm_smul, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h8 := mul_le_mul_of_nonneg_left h7 hw.le
      rw [hδ]
      linarith
  refine h4.trans ((eLpNorm_add_le one_le_two).trans ?_)
  rw [eLpNorm_norm _ hG.memLp.aestronglyMeasurable.restrict, eLpNorm_norm _ mF₂.restrict]
  refine (add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hg3) hF₂b).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact hCsum (le_add_of_nonneg_right (by positivity))

end MolecularGround
