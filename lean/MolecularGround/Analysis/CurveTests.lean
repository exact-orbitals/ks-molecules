module

public import MolecularGround.Analysis.CurveEquation

/-!
# The equation on the curve for functions in `H¹`

A solution on the curve satisfies its equation not only against real test functions, but against
every complex function in `H¹` (`IsCurveSolution.integral_eq_zero`). So the function itself, times a
weight, can be used in the equation.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {E C Y T t ρ : ℝ} {σ : ℝ → ℝ}

/-- One slope is a bend for the parameters near the segment from `0` to `-iT`. -/
lemma IsSlope.exists_isBend (hσ : IsSlope C Y σ) (hT : 0 ≤ T) :
    ∃ ρ > 0, IsBend C 0 Y T ρ 1 σ 0 := by
  have hC := hσ.nonneg
  have h0 : 0 ≤ C * T := mul_nonneg hC hT
  have h1 : 1 ≤ 8 * (1 + C * T) ^ 2 * (C + 1) := by
    nlinarith [mul_nonneg hC (sq_nonneg (1 + C * T)), sq_nonneg (C * T)]
  have h2 : 0 < 8 * (1 + C * T) ^ 2 * (C + 1) := by positivity
  refine ⟨(8 * (1 + C * T) ^ 2 * (C + 1))⁻¹, inv_pos.2 h2,
    hσ.isBend hT le_rfl (inv_le_one_of_one_le₀ h1) ?_⟩
  rw [mul_zero, add_zero, ← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_one h2]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma slope_mem_bendDomain (hρ : 0 < ρ) (ht : 0 ≤ t) (htT : t ≤ T) :
    ((-(t * Complex.I), 0) : ℂ × ℂ) ∈ bendDomain T ρ 1 :=
  ⟨mem_stadium ht htT (by simpa using hρ), mem_ball_self one_pos⟩

/-- The form of the matrix at one configuration, on the curve. -/
lemma IsBend.sum_curveMatrix (h : IsBend C 0 Y T ρ 1 σ 0) (hY : ∀ b k, |mol.position b k| ≤ Y)
    (hw : ((-(t * Complex.I), 0) : ℂ × ℂ) ∈ bendDomain T ρ 1) (x : Config n) (a c : ℂ)
    (b d : Fin n × Fin 3 → ℂ) :
    ∑ i, star (jetPoint (mol.nearness x • star a) (star a) (fun p => star (b p)) i) *
      ∑ j, bentMatrix mol E 0 σ 0 (-(t * Complex.I), 0) x i j *
        jetPoint (mol.nearness x • c) c d j =
    ∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ * ((b p - curveDrift σ t (x p) * a) * d p) +
      (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * (a * c) := by
  rw [h.sum_bentMatrix hY hw]
  simp only [bentPoint_slope, bentSecond_slope, bentSpeed_slope, curveDrift]

/-- **The equation on the curve for functions in `H¹`.** -/
theorem IsCurveSolution.integral_eq_zero {u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : IsCurveSolution mol E σ t u g) (hσ : IsSlope C Y σ) (hY : ∀ b k, |mol.position b k| ≤ Y)
    (ht : 0 ≤ t) {η : Config n → ℂ} {dη : Fin n × Fin 3 → Config n → ℂ}
    (hη : HasH1Gradient η dη) :
    (Integrable fun x => ∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((dη p x - curveDrift σ t (x p) * η x) * g p x) +
      (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * (η x * u x)) ∧
    ∫ x, (∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((dη p x - curveDrift σ t (x p) * η x) * g p x) +
      (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * (η x * u x)) = 0 := by
  obtain ⟨ρ, hρ, hB⟩ := hσ.exists_isBend ht
  have hw := slope_mem_bendDomain hρ ht le_rfl
  obtain ⟨A, hA⟩ := exists_isHardyWeight_nearness mol n
  obtain ⟨M, hM, hcoef⟩ := exists_coefficient_bound mol n E C Y t 0
  have hL : MemLp (bentMatrix mol E 0 σ 0 (-(t * Complex.I), 0) : Config n → _) ∞ volume := by
    refine memLp_top_of_bound
      (measurable_bentMatrix mol E 0 hB.smooth_left hB.smooth_right _).aestronglyMeasurable
      ((1 + Fintype.card (Fin n × Fin 3)) * M ^ 3) (ae_of_all _ fun x => ?_)
    obtain ⟨-, hE, hx⟩ := hcoef 0 ρ 1 0 _ _ hB hY le_rfl le_rfl _ hw
    exact norm_formMatrix_le hM (hx x).1 (hx x).2.1 (hx x).2.2.1 (hx x).2.2.2 hE
  obtain ⟨U, hU⟩ := hA.exists_jet h.hasH1Gradient
  set W := matrixOperator (multiplier volume (bentMatrix mol E 0 σ 0 (-(t * Complex.I), 0))) U
  have hW : ∀ᵐ x, ∀ i, W x i = ∑ j, bentMatrix mol E 0 σ 0 (-(t * Complex.I), 0) x i j *
      jetPoint (mol.nearness x • u x) (u x) (fun p => g p x) j := by
    filter_upwards [matrixOperator_ae _ U, multiplier_ae hL, hU] with x h1 h2 h3 i
    rw [h1, matrixAction_apply, h2, h3]
  have h1 : HasH1Gradient (fun x => star (η x)) fun p x => star (dη p x) :=
    hη.clm Complex.conjCLE.toContinuousLinearMap
  obtain ⟨φ, hφ⟩ := hA.exists_jet h1
  have h2 := inner_eq_zero_of_isTest hA (w := W) (fun f hf => ?_)
    (mem_jetSpace_of_ae (S := ∅) h1 (ae_of_all _ fun x hx => False.elim hx) hφ)
  · have h3 : (fun x => ∑ p, (2 * curveSpeed σ t (x p) ^ 2)⁻¹ *
        ((dη p x - curveDrift σ t (x p) * η x) * g p x) +
        (mol.complexEnergy (fun p => curvePoint σ t (x p)) - E) * (η x * u x)) =ᵐ[volume]
        fun x => ⟪φ x, W x⟫_ℂ := by
      filter_upwards [hφ, hW] with x h3 h4
      rw [PiLp.inner_apply, ← hB.sum_curveMatrix hY hw x (η x) (u x) (fun p => dη p x)
        fun p => g p x]
      exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm, h3, h4]; rfl
    rw [L2.inner_def] at h2
    exact ⟨(L2.integrable_inner φ W).congr h3.symm, (integral_congr_ae h3).trans h2⟩
  · refine Eq.trans (integral_congr_ae ?_) (h.equation f hf)
    filter_upwards [hW] with x h4
    rw [← hB.sum_curveMatrix hY hw x (f x) (u x) (fun p => ((partialDeriv p f x : ℝ) : ℂ))
      fun p => g p x]
    simp only [← h4]
    simp only [Fintype.sum_option, jetPoint_none, jetPoint_some_none, jetPoint_some_some,
      RCLike.star_def, Complex.conj_ofReal, Complex.real_smul, map_mul]
    ring

end MolecularGround
