module

public import MolecularGround.Analysis.CurvePieces

/-!
# The weight on the curve

The function `slopeRadius` is at most `1 + |x|` (`slopeRadius_le`), and on the configurations of a
piece it is `√(1 + r²)`, where `r` is the common radius of all electrons but `j`
(`slopeRadius_turn`). So the weighted norm of a function on the curve bounds its norm with the
weight `e^{Dr}` on a shell (`lintegral_curveSet_le`).
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {C L Y : ℝ} {σ : ℝ → ℝ} {T : R3 ≃ₗᵢ[ℝ] R3}

lemma continuous_slopeRadius (h : Continuous σ) :
    Continuous (slopeRadius σ : Config n → ℝ) := by
  have h1 := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => h.intervalIntegrable a b) 0
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun p _ => h1.comp (PiLp.continuous_apply 2 _ p))))

lemma slopeRadius_le (h : IsSlope C Y σ) (x : Config n) : slopeRadius σ x ≤ 1 + ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : 2 * ∑ p, ∫ r in (0 : ℝ)..x p, σ r ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => h.area_le (x p)
  nlinarith [norm_nonneg x]

lemma norm_others_turn (x : Config n) : ‖others j (turn T x)‖ = ‖others j x‖ := by
  have h1 := norm_sq_eq_others (j := j) (turn T x)
  rw [pos_turn, T.norm_map, LinearIsometryEquiv.norm_map, norm_sq_eq_others (j := j) x] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

lemma slopeRadius_turn (h : IsSlope C Y σ)
    (hσ : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → 2 * ∫ r in (0 : ℝ)..s, σ r = s ^ 2) {x : Config n}
    (hx : x ∈ curveSet j T L Y) : slopeRadius σ (turn T x) = √(1 + ‖others j x‖ ^ 2) := by
  have h1 : 2 * ∑ p, ∫ r in (0 : ℝ)..turn T x p, σ r = ‖others j x‖ ^ 2 := by
    rw [← norm_others_turn (T := T), EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h2 := hx p
    rw [others_apply]
    split_ifs with hp
    · rw [ite_eq_left hp] at h2
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => h.zero r ?_]
      · simp
      · rcases le_total 0 (turn T x p) with h3 | h3
        · rw [uIcc_of_le h3] at hr
          rw [abs_of_nonneg hr.1]
          exact hr.2.trans ((le_abs_self _).trans h2.le)
        · rw [uIcc_of_ge h3] at hr
          rw [abs_of_nonpos hr.2]
          linarith [neg_abs_le (turn T x p), hr.1]
    · rw [ite_eq_right hp] at h2
      exact hσ _ h2.1.le h2.2.le
  rw [slopeRadius, h1]

/-- The weighted squares are integrable. -/
lemma integrable_exp_slopeRadius (h : IsSlope C Y σ) {D c : ℝ} (hD : 0 < D) (hc : c < D)
    {f : Config n → ℂ} (hfm : AEStronglyMeasurable f volume)
    (hf : ∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • f x) 2 volume) :
    Integrable fun x => Real.exp (2 * c * slopeRadius σ x) * ‖f x‖ ^ 2 := by
  have h1 := ((hf (max c 0) (max_lt hc hD)).integrable_norm_pow two_ne_zero).const_mul
    (Real.exp (2 * max c 0))
  refine h1.mono' ?_ (.of_forall fun x => ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_slopeRadius h.smooth.continuous))).aestronglyMeasurable.mul (hfm.norm.pow 2)
  · have h2 := slopeRadius_le h x
    have h3 : 0 ≤ slopeRadius σ x := Real.sqrt_nonneg _
    have h4 : c * slopeRadius σ x ≤ max c 0 * (1 + ‖x‖) :=
      (mul_le_mul_of_nonneg_right (le_max_left c 0) h3).trans
        (mul_le_mul_of_nonneg_left h2 (le_max_right c 0))
    rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_pow,
      ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    push_cast
    linarith

/-- **The bound on a shell.** From the energy estimate on the curve, whose rate has decreased by
`δ + ε`, to the weight with the rate `D` in the common radius. -/
theorem lintegral_curveSet_le {mol : Molecule} {E D N δ ε M Q t ρ : ℝ} {Ψ : Config n → ℂ}
    {u : ℝ → Config n → ℂ} {g : ℝ → Fin n × Fin 3 → Config n → ℂ} (hD : 0 < D) (h : IsSlope C Y σ)
    (hσ : ∀ s, 4 * Y ≤ |s| → |s| ≤ L * Y → 2 * ∫ r in (0 : ℝ)..s, σ r = s ^ 2)
    (hu : IsCurveFamily mol E D N σ (fun x => Ψ ((turn T).symm x)) u g) (hδ : 0 < δ)
    (hδD : 8 * δ < D) (hε : 0 ≤ ε) (ht : t ∈ Icc 0 N)
    (hle : ∫ x, Real.exp (2 * (D - δ - ε) * slopeRadius σ x) * ‖u t x‖ ^ 2 ≤ Real.exp Q *
      ∫ x, Real.exp (2 * (D - δ) * slopeRadius σ x) * ‖Ψ ((turn T).symm x)‖ ^ 2)
    (hΨ : MemLp (fun x => Real.exp ((D - δ) * ‖x‖) • Ψ x) 2 volume)
    (hM : ∫ x, ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ ^ 2 ≤ M) (hρ : 1 ≤ ρ) :
    ∫⁻ x in curveSet j T L Y ∩ fastShell j ρ,
      ‖Real.exp (D * ‖others j x‖) • u t (turn T x)‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε) + Q + 2 * D) * M) := by
  let S : Config n ≃ₗᵢ[ℝ] Config n := turn T
  set c := D - δ - ε with hc
  let F : Config n → ℝ := fun x => Real.exp (2 * c * slopeRadius σ x) * ‖u t x‖ ^ 2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have hF : Integrable F := integrable_exp_slopeRadius h hD (by linarith)
    (hu.solution t ht).hasH1Gradient.memLp.aestronglyMeasurable fun r hr => (hu.decay r hr t ht).1
  have hshell : MeasurableSet (fastShell j ρ : Set (Config n)) :=
    (measurableSet_le measurable_const continuous_others.norm.measurable).inter
      (measurableSet_le continuous_others.norm.measurable measurable_const)
  have h1 : ∀ x ∈ curveSet j T L Y ∩ fastShell j ρ,
      ‖Real.exp (D * ‖others j x‖) • u t (S x)‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε)) * F (S x)) := fun x hx => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
    change _ ≤ ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε)) *
      (Real.exp (2 * c * slopeRadius σ (turn T x)) * ‖u t (S x)‖ ^ 2))
    rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (sq_nonneg _))
    rw [slopeRadius_turn h hσ hx.1]
    set r := ‖others j x‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h2 : r ≤ √(1 + r ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : √(1 + r ^ 2) ≤ 1 + r := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h4 : r ≤ 2 * ρ := hx.2.2
    have h5 : c * (r - √(1 + r ^ 2)) ≤ δ + ε := by
      rcases le_total 0 c with h6 | h6
      · nlinarith
      · nlinarith
    push_cast
    nlinarith [mul_nonneg (add_nonneg hδ.le hε) (by linarith : 0 ≤ 2 * ρ - r),
      mul_nonneg (add_nonneg hδ.le hε) (by linarith : 0 ≤ ρ - 1)]
  have h2 : ∫ x, Real.exp (2 * (D - δ) * slopeRadius σ x) * ‖Ψ (S.symm x)‖ ^ 2 ≤
      Real.exp (2 * D) * M := by
    have h3 := S.symm.measurePreserving.integral_comp S.symm.toHomeomorph.measurableEmbedding
      fun x => ‖Real.exp ((D - δ) * ‖x‖) • Ψ x‖ ^ 2
    have h4 := S.symm.measurePreserving.integrable_comp_of_integrable
      (hΨ.integrable_norm_pow two_ne_zero)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h3.trans_le hM) (Real.exp_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x => by positivity) (h4.const_mul _)
      (.of_forall fun x => ?_)
    have h5 := mul_le_mul_of_nonneg_left (slopeRadius_le h x) (by linarith : 0 ≤ D - δ)
    simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp, LinearIsometryEquiv.norm_map]
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    push_cast
    linarith
  calc _ ≤ ∫⁻ x in curveSet j T L Y ∩ fastShell j ρ,
        ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε)) * F (S x)) :=
        setLIntegral_mono' (isOpen_curveSet.measurableSet.inter hshell) h1
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε)) * F (S x)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (6 * ρ * (δ + ε)) * ∫ x, F x) := by
        have h3 : Integrable fun x => F (S x) :=
          S.measurePreserving.integrable_comp_of_integrable hF
        rw [← ofReal_integral_eq_lintegral_ofReal (h3.const_mul _)
          (.of_forall fun x => mul_nonneg (Real.exp_nonneg _) (hF0 _)), integral_const_mul,
          S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := hle.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
        refine (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)).trans_eq ?_
        rw [Real.exp_add, Real.exp_add]
        ring

end MolecularGround
