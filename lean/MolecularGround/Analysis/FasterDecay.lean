module

public import MolecularGround.Analysis.SystemRegular

/-!
# Faster decay and the expansions

If a function decays faster than `e^{-D|X|}` in the directions of a cone `𝒰`, then its averages over
`𝒰` have every order (`Division.hasOrder_of_hasFasterDecay`). So its expansion vanishes on `𝒰`
(`IsConeSystem.isZeroOn_of_hasFasterDecay`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Uniqueness on a smaller cone -/

section Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 𝒰 : Set (EuclideanSpace ℝ ι)}
  {H : Type*} [AddCommGroup H] [Module ℂ H] {S : WeightScale H} {Z : ℝ → OpenTest 𝒞 → H}
  {Φ : ℤ → ℝ → OpenTest 𝒞 → H}

lemma HasOrder.anti {σ : ℝ} (h : HasOrder S 𝒞 Z σ) (h𝒰 : 𝒰 ⊆ 𝒞) : HasOrder S 𝒰 Z σ :=
  fun K hK hK𝒰 => h K hK (hK𝒰.trans h𝒰)

/-- The terms above the order over `𝒰` vanish for the test functions on `𝒰`. -/
lemma HasSeries.apply_eq_zero_of_order (h : HasSeries S Z Φ) (h𝒰 : 𝒰 ⊆ 𝒞) {τ : ℤ}
    (hZ : HasOrder S 𝒰 Z τ) {t : ℤ} (ht : τ < t) (l : ℝ) {a : OpenTest 𝒞} (ha : tsupport a ⊆ 𝒰) :
    Φ t l a = 0 := by
  obtain ⟨N, hN⟩ := h.bound
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_expSum_eq h.mem (Finset.Ioc τ N)
  by_cases htN : t ≤ N
  · rw [← h2 t (Finset.mem_Ioc.2 ⟨ht, htN⟩)]
    refine HasOrder.eq_zero_of_expansion (S := S) (𝒰 := 𝒰) (τ := τ)
      (fun t' ht' => (Finset.mem_Ioc.1 (h1 t' ht')).1) ?_ ha t l
    refine (hZ.sub ((h.order N τ hN).anti h𝒰)).congr fun l _ a => ?_
    rw [h3]
    abel
  · rw [hN t (not_le.1 htN)]
    rfl

omit [DecidableEq ι] in
/-- A density is zero where the functional is zero. -/
lemma IsDensity.eq_zero_on {A : OpenTest 𝒞 → ℂ} {E : EuclideanSpace ℝ ι → ℂ} (h : IsDensity A E)
    (h𝒰 : IsOpen 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞) (hA : ∀ a : OpenTest 𝒞, tsupport a ⊆ 𝒰 → A a = 0) :
    ∀ x ∈ 𝒰, E x = 0 := by
  have hc := h.smooth.continuousOn.mono h𝒰𝒞
  have h1 : ∀ᵐ x, x ∈ 𝒰 → E x = 0 := by
    refine h𝒰.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn h𝒰.measurableSet) fun a ha hac ha𝒰 => ?_
    exact (h.integral ⟨a, ⟨ha, hac⟩, ha𝒰.trans h𝒰𝒞⟩).symm.trans (hA _ ha𝒰)
  exact fun x hx => Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' h𝒰.measurableSet).2 h1) h𝒰 hc
    continuousOn_const hx

end Series

variable {n m q : ℕ} {𝒞 𝒰 : Set (Config m)}

/-- A coefficient of a series vanishes on `𝒰` if its values for test functions on `𝒰` are zero. -/
lemma SeriesCoefficient.isZeroOn_toLog {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ)
    (h𝒰 : IsOpenCone 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞)
    (h : ∀ l, ∀ a : OpenTest 𝒞, tsupport a ⊆ 𝒰 → Φ l a = 0) : C.toLog.IsZeroOn 𝒰 := by
  intro l X hX
  have h1 : ∀ j, ∀ X ∈ 𝒰, C.factor j l X = 0 := fun j =>
    IsDensity.eq_zero_on (A := fun a => ∫ X, a X • C.factor j l X)
      ⟨C.contDiffOn_factor j l, fun _ => rfl⟩ h𝒰.isOpen h𝒰𝒞 fun a ha =>
        Fintype.linearIndependent_iff.1 C.indep _ ((C.apply_eq l a).symm.trans (h l a ha)) j
  have h2 : ‖X‖⁻¹ • X ∈ 𝒰 := h𝒰.smul_mem _ (inv_pos.2 (norm_pos_iff.2 (h𝒰.ne_zero X hX))) X hX
  filter_upwards with y
  simp only [toLog_value, h1 _ _ h2, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

/-- An exponential of an exponential is smaller than every power. -/
lemma exists_exp_exp_le {c : ℝ} (hc : 0 < c) (σ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, Real.exp (-(c * Real.exp l)) ≤ C * Real.exp (σ * l) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-σ)
  obtain ⟨C, hC, h1⟩ := exists_pow_le_exp N hc
  refine ⟨C, hC, fun l hl => ?_⟩
  have h2 := h1 (Real.exp l) (Real.exp_pos l).le
  have h3 : Real.exp (-(σ * l)) ≤ Real.exp l ^ N := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-(c * Real.exp l))
      = Real.exp (-(σ * l)) * (Real.exp (-(c * Real.exp l)) * Real.exp (σ * l)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ C * Real.exp (c * Real.exp l) * (Real.exp (-(c * Real.exp l)) * Real.exp (σ * l)) := by
        gcongr
        exact h3.trans h2
    _ = C * Real.exp (σ * l) * (Real.exp (c * Real.exp l) * Real.exp (-(c * Real.exp l))) := by ring
    _ = C * Real.exp (σ * l) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

namespace Division

variable {e : Division n m q} {D : ℝ} {γ : Config m → ℝ} {u : Config n → ℂ}

/-- **Faster decay.** The averages over `𝒰` have every order. -/
theorem hasOrder_of_hasFasterDecay (mol : Molecule) (h : IsConeExponent 𝒞 γ)
    (hu : AEStronglyMeasurable u volume) (h𝒰 : 𝒰 ⊆ 𝒞)
    (hd : HasFasterDecay e D 𝒰 u) (σ : ℝ) :
    HasOrder (decayScale q) 𝒰 (e.family h D u) σ := by
  intro K hK hK𝒰 κ hκ
  have hK𝒞 := hK𝒰.trans h𝒰
  obtain ⟨r, hr, hKr⟩ := exists_le_norm hK fun X hX => h.cone.ne_zero X (hK𝒞 hX)
  obtain ⟨c, hc, h1⟩ := hd K hK𝒰 hK
  set C₀ := (eLpNorm (fun x => Real.exp ((D + c) * ‖e.leaving x‖ + c * ‖e.staying x‖) • u x) 2
    (volume.restrict {x | e.leaving x ∈ coneOver K})).toReal with hC₀
  have h2 : HasPolynomialBound e (D + c) K u c 0 C₀ := fun l _ => by
    rw [zero_mul, Real.exp_zero, mul_one, hC₀, ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
    refine eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl)
    exact ⟨Real.exp l, Real.exp_pos l, _, hx, by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]⟩
  obtain ⟨Γ, -, h3⟩ := exists_expNorm_average_le mol e h hK hK𝒞 hc hu h2
  obtain ⟨C, hC, h4⟩ := h3 0
  obtain ⟨C', hC', h5⟩ := exists_exp_exp_le (mul_pos hc hr) (σ - Γ)
  refine ⟨1, c / 2, C * C', half_pos hc, by positivity, fun a M ha hM l hl => ?_⟩
  have hM0 := hM.nonneg
  have h6 := h4 (fun x => Real.exp (-(c * ‖e.leaving x‖))) (Real.exp (-(c * r * Real.exp l))) l
    (by
      have := e.continuous_leaving
      fun_prop) (Real.exp_pos _).le hl (fun X hX y => ?_) a M ha hM
  · refine (Decaying.norm_of_le _ _).trans ?_
    have h7 : e.average (h.scaled D l a) u = e.average (OpenTest.mul h.cone.isOpen
        (h.contDiffOn_expansionWeight (D + c)) (OpenTest.dilate h.cone l a))
          fun x => Real.exp (-(c * ‖e.leaving x‖)) • u x := by
      funext y
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only [IsConeExponent.scaled_apply, IsConeExponent.weighted, OpenTest.mul_apply,
        expansionWeight, e.leaving_join, smul_smul]
      rw [mul_right_comm, ← Real.exp_add]
      ring_nf
    rw [h7]
    refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * Real.exp (-(c * r * Real.exp l)) * M * Real.exp ((0 + Γ) * l)
        ≤ C * (C' * Real.exp ((σ - Γ) * l)) * M * Real.exp ((0 + Γ) * l) := by
          gcongr
          exact h5 l hl
      _ = C * C' * M * Real.exp (σ * l) := by
          rw [show σ * l = (σ - Γ) * l + (0 + Γ) * l by ring, Real.exp_add]
          ring
      _ ≤ _ := by gcongr; linarith
  · have h7 := mol.one_le_singular (Real.exp l • X) y
    simp only [e.leaving_join, pow_zero, mul_one, abs_of_pos (Real.exp_pos _), norm_smul,
      Real.norm_eq_abs]
    have h8 : Real.exp (-(c * (Real.exp l * ‖X‖))) ≤ Real.exp (-(c * r * Real.exp l)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc c * r * Real.exp l = c * (Real.exp l * r) := by ring
        _ ≤ _ := by
          gcongr
          exact hKr X hX
    exact h8.trans (le_mul_of_one_le_right (Real.exp_pos _).le h7)

end Division

namespace IsConeSystem

variable {e : Division n m q} {D L : ℝ} {mol : Molecule} {ι : Type} {grade : ι → ℕ}
  {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ} {u : ι → Config n → ℂ}

/-- The expansion of a function that decays faster on `𝒰` is zero on `𝒰`. -/
theorem isZeroOn_of_hasFasterDecay (h : IsConeSystem mol e D L 𝒞 grade lower S u)
    (hγ : IsConeExponent 𝒞 (tagExponent mol q D))
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (h𝒰 : IsOpenCone 𝒰) (h𝒰𝒞 : 𝒰 ⊆ 𝒞) {i : ι} (hd : HasFasterDecay e D 𝒰 (u i)) {t : ℤ}
    (C : SeriesCoefficient (Φ i t)) : C.toLog.IsZeroOn 𝒰 := by
  obtain ⟨g, hg⟩ := (h.equation i).memH1
  exact C.isZeroOn_toLog h𝒰 h𝒰𝒞 fun l a ha => (hΦ.series i).apply_eq_zero_of_order h𝒰𝒞
    (Division.hasOrder_of_hasFasterDecay mol hγ
      hg.memLp.aestronglyMeasurable h𝒰𝒞 hd ((t - 1 : ℤ) : ℝ)) (sub_one_lt t) l ha

end IsConeSystem

end MolecularGround
