module

public import MolecularGround.Analysis.FastScales

/-!
# The bound of the continued function on one patch

The weighted estimate gives a bound on a patch at every large scale `S`, with a power of `S` and an
exponential of `Re κ log S` with a small factor (`IsFastContinuation.exists_turnedWave_bound`).
-/

open MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {X₀ : Config n} {q S D m ϑ κ T K ρ L M R₁ : ℝ} {η b : Config n → ℝ}
  {g : ℝ → ℝ}

/-- The gain on the inner patch. -/
lemma gain_ge (hc : IsDirectionCut X₀ ρ L η b) (hρ : 0 ≤ ρ) (hg : IsRadialCut (K * q ^ 3) R₁ M g)
    (hq : 2 ≤ q) (hK : 1 ≤ K) (hS : 2 * K * q ^ 2 ≤ S) (hR : 3 / 2 * (q * S) ≤ R₁) (hD : 0 < D)
    (hm : 0 < m) (hϑ : 0 < ϑ) (hκ : 0 ≤ κ) (hT : 0 < T) (hκT : 3 * κ * (q * S) ^ 2 ≤ T)
    {y : Config n} (hy : y ∈ conePatch j X₀ ρ) :
    Real.exp (-(1 + m * ϑ * q * Real.log S)) * (D * m * ϑ / (3 * S)) ≤
      Real.exp (-fastWeight j q (m * ϑ * q) κ T (K * q ^ 3) η (rescale j (q * S) S y)) *
        (fastCutoff j q b g (rescale j (q * S) S y) ^ 2 *
          (D / 2 * (m * ϑ * q / ‖others j (rescale j (q * S) S y)‖))) := by
  obtain ⟨y1, y2, y3⟩ := conePatch_distances hy
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hr₀ : 0 < K * q ^ 3 := by positivity
  have hdir := fastDirection_rescale (j := j) hq0 hS0 y
  have e1 : ‖others j (rescale j (q * S) S y)‖ = q * S * ‖others j y‖ := by
    rw [others_rescale, norm_smul, Real.norm_of_nonneg (by positivity)]
  set r := ‖others j (rescale j (q * S) S y)‖ with hr
  have r1 : q * S ≤ r := by rw [e1]; exact le_mul_of_one_le_right (by positivity) y1
  have r2 : r ≤ 3 / 2 * (q * S) := by
    rw [e1, mul_comm (3 / 2 : ℝ)]
    gcongr
  have hr0 : 0 < r := (by positivity : 0 < q * S).trans_le r1
  have hχ : fastCutoff j q b g (rescale j (q * S) S y) = 1 := by
    have h1 : 2 * (K * q ^ 3) ≤ r := by
      refine le_trans ?_ r1
      calc _ = q * (2 * K * q ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [fastCutoff, hdir, ← hr, hc.right_eq_one _ (closedBall_subset_closedBall (by linarith) y3),
      hg.eq_one r ⟨h1, r2.trans hR⟩, one_mul]
  have hlog : Real.log (r / (K * q ^ 3)) ≤ Real.log S := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hr₀]
    have h1 : 3 / 2 ≤ K * q ^ 2 := by nlinarith
    calc r ≤ 3 / 2 * (q * S) := r2
      _ ≤ K * q ^ 2 * (q * S) := by gcongr
      _ = _ := by ring
  have hsq : √(T ^ 2 + r ^ 2) - T ≤ r ^ 2 / (2 * T) := by
    rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (r ^ 2 / (2 * T) + T) ^ 2 = (r ^ 2 / (2 * T)) ^ 2 + r ^ 2 + T ^ 2 := by
      field_simp
      ring
    rw [h1]
    linarith [sq_nonneg (r ^ 2 / (2 * T))]
  have hw : fastWeight j q (m * ϑ * q) κ T (K * q ^ 3) η (rescale j (q * S) S y) ≤
      1 + m * ϑ * q * Real.log S := by
    rw [fastWeight, hdir, ← hr, hc.left_eq_zero _ y3]
    have h1 : 2 * κ * (√(T ^ 2 + r ^ 2) - T) ≤ 1 := by
      calc _ ≤ 2 * κ * (r ^ 2 / (2 * T)) := by gcongr
        _ ≤ 2 * κ * ((3 / 2 * (q * S)) ^ 2 / (2 * T)) := by gcongr
        _ = 9 / 4 * κ * (q * S) ^ 2 / T := by field_simp; ring
        _ ≤ 1 := by
            rw [div_le_one hT]
            nlinarith [mul_nonneg hκ (sq_nonneg (q * S))]
    have h2 : m * ϑ * q * Real.log (r / (K * q ^ 3)) ≤ m * ϑ * q * Real.log S := by gcongr
    linarith
  rw [hχ, one_pow, one_mul]
  refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_ (by positivity) (Real.exp_pos _).le
  calc _ = D / 2 * (m * ϑ * q / (3 / 2 * (q * S))) := by field_simp
    _ ≤ _ := by gcongr

/-- The constants of the right side, collected in a power of `S`. -/
lemma constants_le {A₃ a B₀ : ℝ} {N : ℕ} (hA : 0 ≤ A₃) (ha : 0 < a) (hB : 0 ≤ B₀) (hD : 0 < D)
    (hm : 0 < m) (hq : 1 ≤ q) (hϑ : 0 < ϑ) (hϑq : 1 ≤ ϑ * q) (hqS : q ≤ S)
    (hconst : 9 * Real.exp 1 * A₃ * (N.factorial * (2 / a) ^ N + 1) / (D * m) ≤ q) :
    3 * (A₃ * (q ^ 2 / ϑ) * (N.factorial * (2 * q ^ 2 / (a * ϑ)) ^ N * Real.exp (B₀ * ϑ * q) + 1)) ≤
      Real.exp (-(1 + m * ϑ * q * Real.log S)) * (D * m * ϑ / (3 * S)) *
        (S ^ (3 * N + 6) * Real.exp ((B₀ + m * Real.log S) * (ϑ * q))) := by
  have hq0 : 0 < q := by linarith
  have hS0 : 0 < S := by linarith
  have hϑ1 : 1 / ϑ ≤ q := by
    rw [div_le_iff₀ hϑ]
    linarith
  set E := Real.exp (B₀ * ϑ * q) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set F := N.factorial * (2 / a) ^ N + 1 with hF
  have hF0 : 0 < F := by positivity
  have h1 : N.factorial * (2 * q ^ 2 / (a * ϑ)) ^ N * E + 1 ≤ F * q ^ (3 * N) * E := by
    have h2 : 2 * q ^ 2 / (a * ϑ) ≤ 2 / a * q ^ 3 := by
      calc _ = 2 / a * q ^ 2 * (1 / ϑ) := by field_simp
        _ ≤ 2 / a * q ^ 2 * q := by gcongr
        _ = _ := by ring
    have h3 : (2 * q ^ 2 / (a * ϑ)) ^ N ≤ (2 / a) ^ N * q ^ (3 * N) := by
      calc _ ≤ (2 / a * q ^ 3) ^ N := by gcongr
        _ = _ := by rw [mul_pow, pow_mul]
    have h4 : 1 ≤ q ^ (3 * N) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hE1
    calc _ ≤ N.factorial * ((2 / a) ^ N * q ^ (3 * N)) * E + q ^ (3 * N) * E := by gcongr
      _ = _ := by rw [hF]; ring
  have h5 : Real.exp (-(1 + m * ϑ * q * Real.log S)) *
      Real.exp ((B₀ + m * Real.log S) * (ϑ * q)) = E / Real.exp 1 := by
    rw [hE, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have h6 : 9 * Real.exp 1 * A₃ * F ≤ q * (D * m) := (div_le_iff₀ (by positivity)).1 hconst
  calc _ ≤ 3 * (A₃ * (q ^ 2 * q) * (F * q ^ (3 * N) * E)) := by
        rw [div_eq_mul_one_div (q ^ 2)]
        gcongr
    _ = 9 * Real.exp 1 * A₃ * F * (q ^ (3 * N + 3) * E / (3 * Real.exp 1)) := by
        field_simp
        ring
    _ ≤ q * (D * m) * (q ^ (3 * N + 3) * E / (3 * Real.exp 1)) := by gcongr
    _ = D * m * 1 * q ^ (3 * N + 4) * E / (3 * Real.exp 1) := by ring
    _ ≤ D * m * (ϑ * q) * q ^ (3 * N + 4) * E / (3 * Real.exp 1) := by gcongr
    _ = D * m * ϑ * q ^ (3 * N + 5) * E / (3 * Real.exp 1) := by ring
    _ ≤ D * m * ϑ * S ^ (3 * N + 5) * E / (3 * Real.exp 1) := by gcongr
    _ = D * m * ϑ / (3 * S) * S ^ (3 * N + 6) * (E / Real.exp 1) := by
        field_simp
        ring
    _ = _ := by
        rw [← h5]
        ring

/-- A radius beyond which a decreasing exponential wins against a power and a constant. -/
lemma exists_radius {β : ℝ} (hβ : 0 < β) (N : ℕ) (B₁ R : ℝ) :
    ∃ R₁ > 0, R ≤ R₁ ∧ ∀ z, 2 / 3 * R₁ ≤ z → z ^ N * Real.exp (-(β * z)) * B₁ ≤ 1 := by
  have h1 : Filter.Tendsto (fun z : ℝ => z ^ (N : ℝ) * Real.exp (-β * z) * B₁) Filter.atTop
      (𝓝 (0 * B₁)) := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N β hβ).mul_const B₁
  rw [zero_mul] at h1
  obtain ⟨z₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨max 1 (max R (3 / 2 * z₀)), by positivity, by simp, fun z hz => ?_⟩
  have h3 : 3 / 2 * z₀ ≤ max 1 (max R (3 / 2 * z₀)) := by simp
  have h4 := h2 z (by linarith)
  rwa [Real.rpow_natCast, neg_mul] at h4

variable {mol : Molecule} {c C : ℝ} {Ψ : Config n → ℂ} {u : ℝ → Config n → ℂ}

/-- The weighted estimate bounds the wave on the inner patch. -/
lemma lintegral_patch_le {γ Q Y κ ϑ : ℝ} {e : ℂ} (hc : IsDirectionCut X₀ ρ L η b)
    (hρ : 0 ≤ ρ) (hg : IsRadialCut (K * q ^ 3) R₁ M g)
    (hq : 2 ≤ q) (hK : 1 ≤ K) (hS : 2 * K * q ^ 2 ≤ S) (hS1 : 1 ≤ S) (hR : 3 / 2 * (q * S) ≤ R₁)
    (hD : 0 < D) (hm : 0 < m) (hϑ : 0 < ϑ) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hκT : 3 * κ * (q * S) ^ 2 ≤ T)
    (hw : ∫⁻ x, ENNReal.ofReal (Real.exp (-fastWeight j q (m * ϑ * q) κ T (K * q ^ 3) η x) *
      ‖turnedWave j D γ e u (K * q ^ 3) x‖ ^ 2 *
        (fastCutoff j q b g x ^ 2 * (D / 2 * (m * ϑ * q / ‖others j x‖)))) ≤ ENNReal.ofReal Q)
    (hQ : Q ≤ Real.exp (-(1 + m * ϑ * q * Real.log S)) * (D * m * ϑ / (3 * S)) * Y) :
    ∫⁻ y in conePatch j X₀ ρ, ‖turnedWave j D γ e u (K * q ^ 3)
      (rescale j (q * S) S y)‖ₑ ^ 2 ≤ ENNReal.ofReal Y := by
  have hS0 : 0 < S := by linarith
  set G := Real.exp (-(1 + m * ϑ * q * Real.log S)) * (D * m * ϑ / (3 * S)) with hG
  have hG0 : 0 < G := by positivity
  have w4 : ENNReal.ofReal G * ∫⁻ y in conePatch j X₀ ρ,
      ‖turnedWave j D γ e u (K * q ^ 3) (rescale j (q * S) S y)‖ₑ ^ 2 ≤
      ENNReal.ofReal G * ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_mul hG0.le, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (hw.trans (ENNReal.ofReal_le_ofReal hQ))
    refine le_trans ?_ (setLIntegral_le_lintegral (rescale j (q * S) S '' conePatch j X₀ ρ) _)
    refine le_trans ?_ (lintegral_image_rescale (one_le_mul_of_one_le_of_one_le
      (by linarith : 1 ≤ q) hS1) hS1 _ _).1
    refine setLIntegral_mono' (isCompact_conePatch ρ).measurableSet fun y hy => ?_
    have w5 := gain_ge hc hρ hg hq hK hS hR hD hm hϑ hκ hT hκT hy
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hG0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ _ := mul_le_mul_of_nonneg_right w5 (sq_nonneg _)
      _ = _ := by ring
  rwa [ENNReal.mul_le_mul_iff_right (by simpa using hG0) ENNReal.ofReal_ne_top] at w4

/-- The bound for one scale and one direction, with the conditions on the constants. -/
lemma IsFastContinuation.turnedWave_le (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : 0 ≤ mol.totalCharge) (hρ : 0 < ρ) (hX : ‖pos X₀ j‖ = 1)
    (hδ : 3 * ρ ≤ 1 / 20) (hP : IsPatch j c (conePatch j X₀ (3 * ρ)))
    (hc : IsDirectionCut X₀ ρ L η b) (hM : 0 ≤ M)
    (hcut : ∀ r₀ R₁ : ℝ, 0 < r₀ → 0 < R₁ → ∃ g, IsRadialCut r₀ R₁ M g) {a : ℝ} (ha : 0 < a)
    (ha1 : a * (192 + 3072 * L ^ 2) ≤ D) (hK : 1 ≤ K) (hm : 0 < m)
    (h1 : 48000 * (mol.totalCharge / D) ^ 2 ≤ D * m * K) (h2 : 240 * m ≤ D * K)
    {e : ℂ} (he : ‖e‖ = 1) (hϑ : 0 < e.re) (hq : 8 ≤ q) (hϑq : 1 ≤ e.re * q)
    (hS : 2 * K * q ^ 2 ≤ S)
    (h3 : 1600 + 240 * C + 160 * (mol.totalCharge / D) * D ≤ D * m * (e.re ^ 2 * q))
    (hwave : ∀ S ≥ q ^ 2, (q : ℂ) * e ∈ scaleSet C S ∧
      eLpNorm (scaledWave D j u S (q * e)) 2 (volume.restrict (conePatch j X₀ (3 * ρ))) ≤
        ENNReal.ofReal (Real.exp (e.re * (6 * C * (q * S) ^ (1 / 3 : ℝ) + a / 2 * (S / q)))))
    (hconst : 9 * Real.exp 1 * (42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M) *
      ((Module.finrank ℝ (Config n)).factorial * (2 / a) ^ Module.finrank ℝ (Config n) + 1) /
        (D * m) ≤ q) :
    ∫⁻ y in conePatch j X₀ ρ, ‖turnedWave j D (mol.totalCharge / D) e u (K * q ^ 3)
      (rescale j (q * S) S y)‖ₑ ^ 2 ≤
    ENNReal.ofReal (S ^ (3 * Module.finrank ℝ (Config n) + 6) *
      Real.exp ((4 * a * K + 12 * C * √(24 * C / a) + m * Real.log S) * (e.re * q))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hϑ1 : e.re ≤ 1 := (Complex.re_le_norm e).trans he.le
  have hqS : q ≤ S := by nlinarith
  have hS1 : 1 ≤ S := by linarith
  have hκ0 : 0 ≤ a * e.re / q ^ 2 := by positivity
  have hT0 : 0 < 3 * (a * e.re / q ^ 2) * (q * S) ^ 2 + 1 := by positivity
  obtain ⟨R₁, hR0, hR1, hR⟩ := exists_radius (β := a * e.re / (2 * q ^ 2)) (by positivity)
    (Module.finrank ℝ (Config n)) (Real.exp (12 * C * √(24 * C / a) * e.re * q) *
      Real.exp (2 * (a * e.re / q ^ 2) * (3 * (a * e.re / q ^ 2) * (q * S) ^ 2 + 1)))
    (3 / 2 * (q * S))
  obtain ⟨g, hg⟩ := hcut (K * q ^ 3) R₁ (by positivity) hR0
  have hA3 : 0 ≤ 42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M := by positivity
  have hB0 : 0 ≤ 4 * a * K + 12 * C * √(24 * C / a) := by positivity
  have w1 := h.lintegral_fast_le (T := 3 * (a * e.re / q ^ 2) * (q * S) ^ 2 + 1) hC hD he hϑ hP hc
    hX hδ hZ ha.le ha1 hq1 hK hm h1 h2 (by nlinarith) h3 (fun S hS => (hwave S hS).1) hg
  have w2 := lintegral_cutTerm_le (T := 3 * (a * e.re / q ^ 2) * (q * S) ^ 2 + 1)
    (k := m * e.re * q) (γ := mol.totalCharge / D) (u := u) (e := e) (by positivity) hϑ hϑ1
    hq1 hK (by linarith) hD.le ha hM (by positivity) hP hX hδ hc hg (fun S hS => (hwave S hS).2)
    (fun z _ hz => hR z hz)
  exact lintegral_patch_le hc hρ.le hg (by linarith) hK hS hS1 hR1 hD hm hϑ
    hκ0 hT0 (by linarith) (w1.trans w2) (constants_le hA3 ha hB0 hD hm hq1 hϑ hϑq hqS hconst)

/-- **The bound of the continued function on one patch.** At a large scale `S` the square is at most
a power of `S` times an exponential in `Re κ`, where `log S` stands with a factor `A / K` that is as
small as one likes. -/
theorem IsFastContinuation.exists_turnedWave_bound (h : IsFastContinuation mol D j c C Ψ u)
    (hC : 1 ≤ C) (hD : 0 < D) (hZ : 0 ≤ mol.totalCharge) (hρ : 0 < ρ) (hX : ‖pos X₀ j‖ = 1)
    (hδ : 3 * ρ ≤ 1 / 20) (hP : IsPatch j c (conePatch j X₀ (3 * ρ))) :
    ∃ ν ∈ Ioc (0 : ℝ) (1 / 50), ∃ A > 0, ∃ N : ℕ, ∃ K₀ ≥ 1, ∀ K ≥ K₀, ∃ B ≥ 0, ∃ q₂ ≥ 8,
      ∀ (e : ℂ) (q S : ℝ), ‖e‖ = 1 → q₂ ≤ q → q ^ (-ν) ≤ e.re → 2 * K * q ^ 2 ≤ S →
        (q : ℂ) * e ∈ scaleSet C S ∧
        ∫⁻ y in conePatch j X₀ ρ, ‖turnedWave j D (mol.totalCharge / D) e u (K * q ^ 3)
          (rescale j (q * S) S y)‖ₑ ^ 2 ≤
        ENNReal.ofReal (S ^ N * Real.exp ((B + A / K * Real.log S) * (e.re * q))) := by
  obtain ⟨ν, hν, hstep⟩ := h.exists_scaledWave_bound hD hP hC
  obtain ⟨L, hL, η, b, hc⟩ := exists_isDirectionCut X₀ hρ
  obtain ⟨M, hM, hcut⟩ := exists_isRadialCut
  set γ := mol.totalCharge / D with hγd
  have hγ : 0 ≤ γ := by positivity
  set a := D / (192 + 3072 * L ^ 2) with had
  have ha : 0 < a := by positivity
  have ha1 : a * (192 + 3072 * L ^ 2) ≤ D := (div_mul_cancel₀ _ (by positivity)).le
  set A := 48000 * γ ^ 2 / D + 1 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨ν, hν, A, hA0, 3 * Module.finrank ℝ (Config n) + 6, max 1 (240 * A / D),
    le_max_left _ _, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK2 : 240 * A ≤ K * D := (div_le_iff₀ hD).1 ((le_max_right _ _).trans hK)
  have hK0 : 0 < K := by linarith
  have hm0 : 0 < A / K := by positivity
  have h1 : 48000 * γ ^ 2 ≤ D * (A / K) * K := by
    calc _ ≤ 48000 * γ ^ 2 + D := by linarith
      _ = _ := by rw [hA]; field_simp
  have h2 : 240 * (A / K) ≤ D * K := by
    calc _ ≤ 240 * A := by
          gcongr
          exact div_le_self hA0.le hK1
      _ ≤ _ := by linarith
  obtain ⟨q₁, -, hq₁⟩ := hstep (a / 2) (by positivity)
  set c₃ := (1600 + 240 * C + 160 * γ * D) / (D * (A / K)) with hc₃
  have hc3 : 0 ≤ c₃ := by positivity
  refine ⟨4 * a * K + 12 * C * √(24 * C / a), by positivity, max (max 8 q₁) (max (c₃ ^ 2)
    (9 * Real.exp 1 * (42 * M ^ 2 + 672 * L ^ 2 + 2 * D * M) *
      ((Module.finrank ℝ (Config n)).factorial * (2 / a) ^ Module.finrank ℝ (Config n) + 1) /
        (D * (A / K)))), by simp, fun e q S he hq hϑq hS => ?_⟩
  simp only [max_le_iff] at hq
  obtain ⟨⟨hq8, hq1⟩, hq3, hq4⟩ := hq
  have hq0 : 0 < q := by linarith
  have hq1' : 1 ≤ q := by linarith
  have hϑ : 0 < e.re := (Real.rpow_pos_of_pos hq0 _).trans_le hϑq
  have hpow : ∀ s : ℝ, 0 ≤ s → ν ≤ s → 1 ≤ q ^ s * e.re := fun s hs hs1 => by
    calc 1 = q ^ s * q ^ (-s) := by rw [← Real.rpow_add hq0]; simp
      _ ≤ q ^ s * e.re := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hq1' (by linarith)).trans hϑq
  have p1 : 1 ≤ e.re * q := by
    have := hpow 1 zero_le_one (by linarith [hν.2])
    rwa [Real.rpow_one, mul_comm] at this
  have p2 : c₃ ≤ e.re ^ 2 * q := by
    have h3 := hpow (1 / 4) (by norm_num) (by linarith [hν.2])
    have h4 : c₃ ≤ √q := Real.le_sqrt_of_sq_le hq3
    have h5 : √q * (q ^ (1 / 4 : ℝ)) ^ 2 = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.sqrt_eq_rpow, ← Real.rpow_add hq0]
      norm_num
    calc c₃ ≤ √q * 1 ^ 2 := by simpa using h4
      _ ≤ √q * (q ^ (1 / 4 : ℝ) * e.re) ^ 2 := by gcongr
      _ = e.re ^ 2 * (√q * (q ^ (1 / 4 : ℝ)) ^ 2) := by ring
      _ = _ := by rw [h5]
  have hnorm : ‖(q : ℂ) * e‖ = q := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hre : ((q : ℂ) * e).re / q = e.re := by
    rw [Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hq0.ne']
  have hwave : ∀ S ≥ q ^ 2, (q : ℂ) * e ∈ scaleSet C S ∧
      eLpNorm (scaledWave D j u S (q * e)) 2 (volume.restrict (conePatch j X₀ (3 * ρ))) ≤
        ENNReal.ofReal (Real.exp (e.re * (6 * C * (q * S) ^ (1 / 3 : ℝ) + a / 2 * (S / q)))) :=
    fun S hS => by
      have h3 := hq₁ S (q * e) (by rwa [hnorm]) (by rwa [hnorm, hre]) (by rwa [hnorm])
      rwa [hnorm, hre] at h3
  exact ⟨(hwave S (by nlinarith [sq_nonneg q])).1, h.turnedWave_le hC hD hZ hρ hX hδ hP hc hM hcut
    ha ha1 hK1 hm0 h1 h2 he hϑ hq8 p1 hS (by rwa [hc₃, div_le_iff₀' (by positivity)] at p2) hwave
    hq4⟩

end MolecularGround
