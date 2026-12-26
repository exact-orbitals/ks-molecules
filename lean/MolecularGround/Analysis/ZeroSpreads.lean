module

public import MolecularGround.Analysis.MassNearSet
public import MolecularGround.Analysis.Pole
public import MolecularGround.Analysis.MinimizerEquation

/-!
# A zero spreads

A nonnegative solution of `H_n w = E w` that has little mass near the set where one electron is at
`c` is zero near this set, as long as the Coulomb energy is bounded from above there
(`exists_nhds_ae_eq_zero`). The proof tests the equation with functions with a pole at `c`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n q : ℕ} (e : Division n 1 q) {c : Config 1} {y₀ : Config q} {R ρ : ℝ}

/-- The positions for which the electron that leaves is close to `c` and the others to `y₀`. -/
def tube (c : Config 1) (y₀ : Config q) (R ρ : ℝ) : Set (Config n) :=
  {x | ‖e.leaving x - c‖ < R ∧ ‖e.staying x - y₀‖ ^ 2 < ρ}

lemma isOpen_tube : IsOpen (tube e c y₀ R ρ) :=
  (isOpen_lt (e.continuous_leaving.sub continuous_const).norm continuous_const).inter
    (isOpen_lt ((e.continuous_staying.sub continuous_const).norm.pow 2) continuous_const)

lemma exists_volume_tube_le (hρ : 0 < ρ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ r, 0 < r →
    volume (tube e c y₀ r ρ) ≤ ENNReal.ofReal (V * r ^ 3) := by
  let B : Set (Config q) := Metric.closedBall y₀ (ρ + 1)
  have hB : volume B ≠ ⊤ := (isCompact_closedBall y₀ (ρ + 1)).measure_lt_top.ne
  have hA : volume (Metric.ball (0 : Config 1) 1) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0 : Config 1) 1)).toReal * (volume B).toReal, by positivity,
    fun r hr => ?_⟩
  have h1 := e.measurePreserving_join
  have hm : MeasurableSet (tube e c y₀ r ρ) := (isOpen_tube e).measurableSet
  rw [← h1.measure_preimage hm.nullMeasurableSet]
  have h2 : (fun p : Config 1 × Config q => e.join p.1 p.2) ⁻¹' tube e c y₀ r ρ ⊆
      Metric.ball c r ×ˢ B := by
    rintro ⟨X, y⟩ ⟨hX, hy⟩
    simp only [e.leaving_join, e.staying_join] at hX hy
    refine ⟨mem_ball_iff_norm.2 hX, mem_closedBall_iff_norm.2 ?_⟩
    change ‖y - y₀‖ ≤ ρ + 1
    nlinarith [norm_nonneg (y - y₀)]
  refine (measure_mono h2).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball _ _ hr.le]
  have h3 : Module.finrank ℝ (Config 1) = 3 := by simp
  rw [h3, mul_right_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB, mul_comm (ENNReal.ofReal _)]
  exact le_of_eq (by ring)

/-- If `w²` has little mass near `c`, then so has `w`. -/
lemma tendsto_integral_tube (hρ : 0 < ρ) {w : Config n → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : MemLp w 2 volume) (hlim : Tendsto (fun r =>
      (∫ x in {x | ‖e.leaving x - c‖ < r}, w x ^ 2) / r ^ 3) (𝓝[>] 0) (𝓝 0)) :
    Integrable ((tube e c y₀ R ρ).indicator w) ∧ Tendsto (fun r =>
      (∫ x in {x | ‖e.leaving x - c‖ < r}, (tube e c y₀ R ρ).indicator w x) / r ^ 3)
        (𝓝[>] 0) (𝓝 0) := by
  set S := tube e c y₀ R ρ with hS
  have hSm : MeasurableSet S := (isOpen_tube e).measurableSet
  obtain ⟨V, hV, hvol⟩ := exists_volume_tube_le e (c := c) (y₀ := y₀) hρ
  have hSfin : volume S < ⊤ := by
    rcases le_or_gt R 0 with hR | hR
    · have : S = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
        (hx.1.trans_le hR).not_ge (norm_nonneg _)
      rw [this, measure_empty]
      exact ENNReal.zero_lt_top
    · exact (hvol R hR).trans_lt ENNReal.ofReal_lt_top
  have hw2 : Integrable fun x => w x ^ 2 := hw.integrable_sq
  have i1 : Integrable (S.indicator w) := by
    rw [integrable_indicator_iff hSm]
    have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact (hw.restrict S).integrable one_le_two
  refine ⟨i1, ?_⟩
  let A : ℝ → Set (Config n) := fun r => {x | ‖e.leaving x - c‖ < r}
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine ha.trans_le (div_nonneg (integral_nonneg fun x => ?_) (pow_nonneg (le_of_lt hr) 3))
    exact Set.indicator_nonneg (fun x _ => hw0 x) x
  · set κ := a / (V + 1) with hκ
    have hκ0 : 0 < κ := by positivity
    have h1 : Tendsto (fun r => 1 / 2 * κ * V + 1 / (2 * κ) * ((∫ x in A r, w x ^ 2) / r ^ 3))
        (𝓝[>] 0) (𝓝 (1 / 2 * κ * V + 1 / (2 * κ) * 0)) :=
      (hlim.const_mul _).const_add _
    have h2 : 1 / 2 * κ * V + 1 / (2 * κ) * 0 < a := by
      have : κ * (V + 1) = a := by rw [hκ]; field_simp
      nlinarith
    filter_upwards [h1.eventually_lt_const h2, self_mem_nhdsWithin] with r hr hr0
    have hr0' : 0 < r := hr0
    refine lt_of_le_of_lt ?_ hr
    rw [div_le_iff₀ (by positivity)]
    have h3 : ∀ x, S.indicator w x ≤ κ / 2 * S.indicator 1 x + 1 / (2 * κ) * w x ^ 2 := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply]
        have : κ / 2 * 1 + 1 / (2 * κ) * w x ^ 2 - w x = (w x - κ) ^ 2 / (2 * κ) := by
          field_simp
          ring
        have : 0 ≤ (w x - κ) ^ 2 / (2 * κ) := by positivity
        linarith
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        positivity
    have i2 : Integrable (S.indicator (1 : Config n → ℝ)) :=
      (integrable_indicator_iff hSm).2 (integrableOn_const hSfin.ne)
    have h4 : ∫ x in A r, S.indicator (1 : Config n → ℝ) x ≤ V * r ^ 3 := by
      rw [setIntegral_indicator hSm]
      simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one,
        measureReal_restrict_apply_univ]
      have h5 : A r ∩ S ⊆ tube e c y₀ r ρ := fun x hx => ⟨hx.1, hx.2.2⟩
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono h5).trans (hvol r hr0'))
    have h6 := integral_mono (μ := volume.restrict (A r)) i1.integrableOn
      (((i2.const_mul (κ / 2)).add (hw2.const_mul (1 / (2 * κ)))).integrableOn) h3
    have h7 : ∫ x in A r, (κ / 2 * S.indicator 1 x + 1 / (2 * κ) * w x ^ 2) =
        κ / 2 * (∫ x in A r, S.indicator (1 : Config n → ℝ) x) +
          1 / (2 * κ) * ∫ x in A r, w x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_add (i2.const_mul _).integrableOn (hw2.const_mul _).integrableOn
    refine h6.trans (h7.trans_le ?_)
    have h8 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ κ / 2)
    have h9 : (1 / 2 * κ * V + 1 / (2 * κ) * ((∫ x in A r, w x ^ 2) / r ^ 3)) * r ^ 3 =
        κ / 2 * (V * r ^ 3) + 1 / (2 * κ) * ∫ x in A r, w x ^ 2 := by
      field_simp
    rw [h9]
    linarith

/-- **A zero spreads.** Let `w ≥ 0` solve `H_n w = E w` in the sense of distributions, and let the
Coulomb energy be bounded from above on a tube around `c`. If `w²` has the mass `o(r³)` at the
distance `r` from `c`, then `w` is zero near each point of the tube. -/
theorem exists_nhds_ae_eq_zero {E C₁ : ℝ} {w : Config n → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : MemLp w 2 volume) (heq : ∀ η : Config n → ℝ, IsTest η →
      (Integrable fun x => (mol.hamiltonian η x - E * η x) * w x) ∧
        ∫ x, (mol.hamiltonian η x - E * η x) * w x = 0)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 4)
    (hC : ∀ x ∈ tube e c y₀ R ρ, mol.coulombEnergy x - E ≤ C₁)
    (hlim : Tendsto (fun r => (∫ x in {x | ‖e.leaving x - c‖ < r}, w x ^ 2) / r ^ 3)
      (𝓝[>] 0) (𝓝 0)) {z : Config n} (hz : z ∈ tube e c y₀ R ρ) :
    ∃ U ∈ 𝓝 z, ∀ᵐ x, x ∈ U → w x = 0 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt hz.1
  obtain ⟨C₂, _, hbump⟩ := exists_le_laplacian_bump y₀ hρ hρ'
  obtain ⟨τ, hτ, M, hM, hpole⟩ := exists_le_laplacian_pole (ι := Fin 1 × Fin 3) (by simp) hR
    (2 * (C₁ + 1) + C₂)
  set S := tube e c y₀ R ρ with hS
  let φ : ℝ → Config n → ℝ := fun ε x => pole c R τ ε (e.leaving x) * bump y₀ ρ (e.staying x)
  have hφ : ∀ ε, 0 < ε → IsTest (φ ε) := fun ε hε =>
    e.isTest_mul (isTest_pole hτ hε) (isTest_bump y₀ hρ)
  have hφ0 : ∀ ε x, 0 ≤ φ ε x := fun ε x => mul_nonneg (pole_nonneg _) (bump_nonneg _ _ _)
  have hb1 : ∀ y, bump y₀ ρ y ≤ 1 := fun y => by
    rw [bump, expNegInvGlue]
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  have hφS : ∀ ε x, φ ε x ≠ 0 → x ∈ S := fun ε x hx => by
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hx (mul_eq_zero_of_left (pole_eq_zero hτ h) _)
    · by_contra! h
      exact hx (mul_eq_zero_of_right _ (expNegInvGlue.zero_of_nonpos (by linarith)))
  let k : ℝ → Config n → ℝ := fun ε x => ε ^ 2 /
    (‖e.leaving x - c‖ * (‖e.leaving x - c‖ ^ 2 + ε ^ 2) ^ 2) * S.indicator w x
  -- the operator on the test function
  have h1 : ∀ ε, 0 < ε → ∀ x, e.leaving x ≠ c →
      φ ε x * w x ≤ M / 2 * k ε x - (mol.hamiltonian (φ ε) x - E * φ ε x) * w x := by
    intro ε hε x hx
    have h2 := e.laplacian_mul (isTest_pole (c := c) (R := R) hτ hε).smooth
      (isTest_bump y₀ hρ).smooth x
    have h3 := mul_le_mul_of_nonneg_left (hbump (e.staying x))
      (pole_nonneg (c := c) (R := R) (τ := τ) (ε := ε) (e.leaving x))
    have h4 := mul_le_mul_of_nonneg_right (hpole c ε hε (e.leaving x) hx)
      (bump_nonneg y₀ ρ (e.staying x))
    have h5 : (mol.coulombEnergy x - E) * φ ε x ≤ C₁ * φ ε x := by
      by_cases h : φ ε x = 0
      · rw [h, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hC x (hφS ε x h)) (hφ0 ε x)
    have h6 : (if ‖e.leaving x - c‖ < R then
        ε ^ 2 / (‖e.leaving x - c‖ * (‖e.leaving x - c‖ ^ 2 + ε ^ 2) ^ 2) else 0) *
          bump y₀ ρ (e.staying x) * w x ≤ k ε x := by
      by_cases h : x ∈ S
      · simp only [k]
        rw [ite_eq_left h.1, Set.indicator_of_mem h]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hb1 _)) (hw0 x)
      · simp only [k]
        rw [Set.indicator_of_notMem h, mul_zero]
        by_cases h' : ‖e.leaving x - c‖ < R
        · have : bump y₀ ρ (e.staying x) = 0 := by
            refine expNegInvGlue.zero_of_nonpos ?_
            by_contra! h''
            exact h ⟨h', by linarith⟩
          rw [this, mul_zero, zero_mul]
        · rw [ite_eq_right h', zero_mul, zero_mul]
    have h7 : mol.hamiltonian (φ ε) x - E * φ ε x ≤ -φ ε x + M / 2 * ((if ‖e.leaving x - c‖ < R
        then ε ^ 2 / (‖e.leaving x - c‖ * (‖e.leaving x - c‖ ^ 2 + ε ^ 2) ^ 2) else 0) *
          bump y₀ ρ (e.staying x)) := by
      rw [Molecule.hamiltonian]
      have h8 : Δ (φ ε) x = _ := h2
      rw [h8]
      simp only [φ] at h5 ⊢
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 (hw0 x)
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ M / 2)
    linarith
  -- the integral of the error tends to zero
  obtain ⟨i1, l1⟩ := tendsto_integral_tube e (c := c) (y₀ := y₀) (R := R) hρ hw0 hw hlim
  have hne : ∀ᵐ x : Config n, 0 < ‖e.leaving x - c‖ := by
    filter_upwards [(isRelative_posL (e (.inl 0))).ae_ne (pos c 0)] with x hx
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => sub_ne_zero.1 hx ?_)
    rw [← h]
    rfl
  obtain ⟨i2, l2⟩ : (∀ᶠ ε in 𝓝[>] 0, Integrable (k ε)) ∧
      Tendsto (fun ε => ∫ x, k ε x) (𝓝[>] 0) (𝓝 0) := tendsto_integral_kernel_mul i1
    (fun x => Set.indicator_nonneg (fun x _ => hw0 x) x)
    (e.continuous_leaving.sub continuous_const).norm.measurable hne l1
  have hint : ∀ ε, 0 < ε → Integrable fun x => φ ε x * w x := fun ε hε =>
    L2Limit.integrable_smul (hφ ε hε).memLp hw
  have h2 : ∀ᶠ ε in 𝓝[>] 0, ∫ x, φ ε x * w x ≤ M / 2 * ∫ x, k ε x := by
    filter_upwards [i2, self_mem_nhdsWithin] with ε hi hε
    obtain ⟨i3, h3⟩ := heq (φ ε) (hφ ε hε)
    have h4 := integral_mono_ae (hint ε hε) ((hi.const_mul (M / 2)).sub i3)
      (hne.mono fun x hx => h1 ε hε x (sub_ne_zero.1 (norm_pos_iff.1 hx)))
    refine h4.trans_eq ((integral_sub (hi.const_mul (M / 2)) i3).trans ?_)
    rw [h3, sub_zero, integral_const_mul]
  -- one of the test functions
  obtain ⟨ε₀, hε₀, hzε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ √(ε₀ ^ 2 + ‖e.leaving z - c‖ ^ 2) < R := by
    have h3 : Continuous fun ε : ℝ => √(ε ^ 2 + ‖e.leaving z - c‖ ^ 2) := by fun_prop
    have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), √(ε ^ 2 + ‖e.leaving z - c‖ ^ 2) < R := by
      refine (h3.continuousAt.eventually_lt continuousAt_const ?_).filter_mono nhdsWithin_le_nhds
      simpa [Real.sqrt_sq (norm_nonneg _)] using hz.1
    obtain ⟨ε, h5, h6⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨ε, h6, h5⟩
  have h3 : ∫ x, φ ε₀ x * w x ≤ 0 := by
    have h4 := l2.const_mul (M / 2)
    rw [mul_zero] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [h2, Ioc_mem_nhdsGT hε₀] with ε h5 hε
    refine le_trans (integral_mono (hint ε₀ hε₀) (hint ε hε.1) fun x => ?_) h5
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pole_anti hτ hε.1 hε.2 _)
      (bump_nonneg _ _ _)) (hw0 x)
  have h4 := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hφ0 ε₀ x) (hw0 x))
    (hint ε₀ hε₀)).1 (le_antisymm h3 (integral_nonneg fun x => mul_nonneg (hφ0 ε₀ x) (hw0 x)))
  refine ⟨{x | φ ε₀ x ≠ 0}, (hφ ε₀ hε₀).smooth.continuous.continuousAt.eventually_ne ?_, ?_⟩
  · exact (mul_pos (pole_pos hτ hε₀ hzε) (expNegInvGlue.pos_of_pos (by linarith [hz.2]))).ne'
  · filter_upwards [h4] with x hx hx'
    exact (mul_eq_zero.1 hx).resolve_left hx'

end MolecularGround
