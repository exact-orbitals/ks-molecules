module

public import MolecularGround.Analysis.CurveFamily
public import MolecularGround.Analysis.CurveProblem

/-!
# The field of an eigenvector on the curve

For every rate `r < D` the field of `e^{r √(1 + |x|²)} Ψ` continues from the points `x_p + s σ(x_p)`
with small real `s` to the points `x_p + z σ(x_p)` with `z` near the segment from `0` to `-iT`
(`exists_curve_fields`). The set of the parameters `z` does not depend on `r`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {E D C Y T : ℝ} {σ χ : ℝ → ℝ} {Ψ : Config n → ℂ}

/-- The bounds of the product of `σ` and a cutoff. -/
lemma IsSlope.bounds_mul (h : IsSlope C Y σ) {N₀ L₀ : ℝ} (hN : ∀ s, |σ s| ≤ N₀)
    (hχ : ContDiff ℝ ∞ χ)
    (hL : ∀ s, |χ s| ≤ L₀ ∧ |deriv χ s| ≤ L₀ ∧ |deriv (deriv χ) s| ≤ L₀) (s : ℝ) :
    |deriv (fun y => χ y * σ y) s| ≤ L₀ * (N₀ + 2 * C + |C / Y|) ∧
      |deriv (deriv fun y => χ y * σ y) s| ≤ L₀ * (N₀ + 2 * C + |C / Y|) := by
  have hL0 : 0 ≤ L₀ := (abs_nonneg _).trans (hL 0).1
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (deriv f) := fun hf =>
    (contDiff_infty_iff_deriv.1 hf).2
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ y, HasDerivAt f (deriv f y) y := fun hf y =>
    (hf.differentiable (by simp) y).hasDerivAt
  have h2 : deriv (fun y => χ y * σ y) = fun y => deriv χ y * σ y + χ y * deriv σ y :=
    funext fun y => ((hd hχ y).mul (hd h.smooth y)).deriv
  have h3 : deriv (deriv fun y => χ y * σ y) s = deriv (deriv χ) s * σ s + deriv χ s * deriv σ s +
      (deriv χ s * deriv σ s + χ s * deriv (deriv σ) s) := by
    rw [h2]
    exact (((hd (h1 hχ) s).mul (hd h.smooth s)).add ((hd hχ s).mul (hd (h1 h.smooth) s))).deriv
  have hσ' : |deriv σ s| ≤ C := by
    rw [abs_of_nonneg (h.deriv_nonneg s)]
    exact h.deriv_le s
  have hm : ∀ {x y A : ℝ}, |x| ≤ L₀ → |y| ≤ A → |x * y| ≤ L₀ * A := fun hx hy => by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hL0
  have e1 := hm (hL s).2.1 (hN s)
  have e2 := hm (hL s).1 hσ'
  have e3 := hm (hL s).2.2 (hN s)
  have e4 := hm (hL s).2.1 hσ'
  have e5 := hm (hL s).1 ((h.second_le s).trans (le_abs_self _))
  have e6 : 0 ≤ L₀ * C := mul_nonneg hL0 h.nonneg
  have e7 : 0 ≤ L₀ * |C / Y| := mul_nonneg hL0 (abs_nonneg _)
  constructor
  · rw [h2]
    refine (abs_add_le _ _).trans ?_
    linarith
  · rw [h3]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    linarith

/-- **The fields on the curve.** -/
theorem exists_curve_fields (hΨ : IsLocalizedSolution mol E Ψ)
    (hD : ∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) (hσ : IsSlope C Y σ)
    (hY : ∀ b k, |mol.position b k| ≤ Y) (hT : 0 ≤ T) :
    ∃ g, ∃ ρ > 0, IsBend C 0 Y T ρ 1 σ 0 ∧ ∀ r, 0 ≤ r → r < D → HasDecay r Ψ g ∧
      ∃ u : ℂ → JetField (Fin n × Fin 3), DifferentiableOn ℂ u (stadium ρ (-Complex.I) T) ∧
        (∀ z ∈ stadium ρ (-Complex.I) T, u z ∈ jetSpace (mol.nearness : Config n → ℝ) ∅) ∧
        ∀ᶠ s : ℝ in 𝓝 0, u s =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ 0 s 0) := by
  obtain ⟨g, hg, hdec⟩ := hΨ.exists_gradient hD
  obtain ⟨M, hM, hcoef⟩ := exists_coefficient_bound mol n E C Y T D
  obtain ⟨A, hA⟩ := exists_isHardyWeight_nearness mol n
  obtain ⟨N₀, hN₀⟩ := hσ.bounded
  have hA0 := hA.nonneg
  have hC := hσ.nonneg
  have hκ : 0 ≤ C * T := mul_nonneg hC hT
  set c : ℝ := 1 / (32 * (1 + C * T) ^ 4) with hc
  have hc0 : 0 < c := by positivity
  set α : ℝ := c / (16 * (A + 1)) with hα
  have hα0 : 0 < α := by positivity
  set β : ℝ := (1 / α + 1 + Fintype.card (Fin n × Fin 3)) * M ^ 4 +
    4 * Fintype.card (Fin n × Fin 3) / c * M ^ 6 with hβ
  have hβ0 : 0 ≤ β := by positivity
  set ε : ℝ := c / (16 * (β + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : α * A + β * ε ≤ c / 8 := by
    have h1 : α * A ≤ c / 16 := by
      rw [hα, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : β * ε ≤ c / 16 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨N, χ, θ, L₀, hcubes⟩ := exists_smallCubes (Fin n × Fin 3) hε0
  set L : ℝ := L₀ * (N₀ + 2 * C + |C / Y|) with hL
  -- The radii.
  have hN₀0 : 0 ≤ N₀ := (abs_nonneg _).trans (hN₀ 0)
  have hL0 : 0 ≤ L := by
    have hN : Nonempty (Fin N) := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using hcubes.sum_eq_one 0
    have h1 : 0 ≤ L₀ := (abs_nonneg _).trans (hcubes.bounded hN.some 0).1
    positivity
  set ρ₁ : ℝ := 1 / (16 * (1 + C * T) ^ 2 * (C + 1)) with hρ₁
  set r₁ : ℝ := 1 / (16 * (1 + C * T) ^ 2 * (L + 1)) with hr₁
  have hρ₁0 : 0 < ρ₁ := by positivity
  have hr₁0 : 0 < r₁ := by positivity
  have hρ₁1 : ρ₁ ≤ 1 := by
    rw [hρ₁, div_le_one (by positivity)]
    nlinarith [mul_nonneg hκ hκ, mul_nonneg (sq_nonneg (1 + C * T)) hC]
  have e1 : 8 * (1 + C * T) ^ 2 * (ρ₁ * C) ≤ 1 / 2 := by
    have : 8 * (1 + C * T) ^ 2 * (ρ₁ * C) = 1 / 2 * (C / (C + 1)) := by
      rw [hρ₁]
      field_simp
      ring
    rw [this]
    have h1 : C / (C + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have e2 : 8 * (1 + C * T) ^ 2 * (r₁ * L) ≤ 1 / 2 := by
    have : 8 * (1 + C * T) ^ 2 * (r₁ * L) = 1 / 2 * (L / (L + 1)) := by
      rw [hr₁]
      field_simp
      ring
    rw [this]
    have h1 : L / (L + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hb : ∀ m, IsBend C L Y T ρ₁ r₁ σ fun y => χ m y * σ y := fun m =>
    { smooth_left := hσ.smooth
      smooth_right := (hcubes.smooth m).mul hσ.smooth
      zero_left := hσ.zero
      zero_right := fun s hs => by rw [hσ.zero s hs, mul_zero]
      deriv_nonneg := hσ.deriv_nonneg
      deriv_le := hσ.deriv_le
      abs_deriv_le := fun s => (hσ.bounds_mul hN₀ (hcubes.smooth m) (hcubes.bounded m) s).1
      second_left := hσ.second_le
      second_right := fun s => (hσ.bounds_mul hN₀ (hcubes.smooth m) (hcubes.bounded m) s).2
      C_nonneg := hC
      T_nonneg := hT
      ρ_le := hρ₁1
      small := by linarith }
  have hbend := hσ.isBend (r := r₁) hT hL0 hρ₁1 (by linarith)
  set ρ : ℝ := min ρ₁ (r₁ / 4) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁0 (by positivity)
  refine ⟨g, ρ, hρ0, hσ.isBend hT le_rfl ((min_le_left _ _).trans hρ₁1) ?_, fun r hr hrD => ?_⟩
  · have h1 : 8 * (1 + C * T) ^ 2 * (ρ * C) ≤ 8 * (1 + C * T) ^ 2 * (ρ₁ * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hC) (by positivity)
    linarith
  have hdecay : HasDecay r Ψ g := ⟨hr, hg, (hdec r hr hrD).1, (hdec r hr hrD).2⟩
  refine ⟨hdecay, ?_⟩
  have hW : ∀ s : ℝ, ∃ v : JetField (Fin n × Fin 3), |s| < ρ₁ →
      v =ᵐ[volume] stretchedField mol r Ψ g (bendMap σ 0 s 0) ∧
        v ∈ jetSpace (mol.nearness : Config n → ℝ) ∅ := by
    intro s
    by_cases hs : |s| < ρ₁
    · obtain ⟨v, hv⟩ := hdecay.exists_field (mol := mol)
        (hbend.isStretch (t := 0) hs.le (by simpa using hr₁0.le)) (B := |s| * N₀) fun y => by
          have : bendMap σ 0 s 0 y - y = s * σ y := by
            simp only [bendMap, Pi.zero_apply]
            ring
          rw [this, abs_mul]
          exact mul_le_mul_of_nonneg_left (hN₀ y) (abs_nonneg _)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose W hW using hW
  have hprob := isContinuationProblem_curve (mol := mol) (E := E) hcubes hb hbend hρ₁0 hr₁0 hN₀ hY
    hdecay hΨ.equation (K := (1 + Fintype.card (Fin n × Fin 3)) * M ^ 3) (fun m w hw x => by
      obtain ⟨-, hE, hx⟩ := hcoef L ρ₁ r₁ r _ _ (hb m) hY hr hrD.le w hw
      exact norm_formMatrix_le hM (hx x).1 (hx x).2.1 (hx x).2.2.1 (hx x).2.2.2 hE)
    (fun m w hw => (hb m).isCoerciveOn hM hw (hcoef L ρ₁ r₁ r _ _ (hb m) hY hr hrD.le w hw) hA rfl
      hα0 hε0.le hsmall fun v hv => hcubes.integral_sq_le m _ _ hv.1 hv.2.2) hW
  obtain ⟨u, hu⟩ := hprob.exists_family isOpen_stadium hρ0
    (by linarith [min_le_right ρ₁ (r₁ / 4)]) (by simp) hT
    (Metric.thickening_mono (min_le_left ρ₁ (r₁ / 4)) _)
  refine ⟨u, hu.differentiableOn, hu.mem, ?_⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, |s| < ρ₁ := by
    have := (continuous_abs (G := ℝ)).tendsto 0
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hρ₁0)
  filter_upwards [hu.real, h1] with s hs hs1
  rw [hs]
  exact (hW s hs1).1

end MolecularGround
