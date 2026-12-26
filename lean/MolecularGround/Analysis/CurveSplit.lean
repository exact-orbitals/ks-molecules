module

public import MolecularGround.Analysis.CurveTests

/-!
# The parts of the Coulomb energy on the curve

At the points of the curve `s ↦ s - i t σ(s)` the Coulomb energy is a sum of three parts
(`exists_energy_split`). The attraction of the electrons near the nuclei is real, because the curve
is real there. The attraction of the electrons far away is at most a constant times `1 / Y`. The
repulsion has a real part and an imaginary part that are both nonnegative, because `σ` is monotone.
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {C Y t : ℝ} {σ : ℝ → ℝ}

/-- The inverse square root maps the lower half-plane into the first quadrant. -/
lemma inverse_root_nonneg {S : ℂ} (h1 : S.im ≤ 0) (h2 : S.im = 0 → 0 ≤ S.re) :
    0 ≤ (S ^ (-(1 / 2) : ℂ)).re ∧ 0 ≤ (S ^ (-(1 / 2) : ℂ)).im := by
  rcases eq_or_ne S 0 with rfl | h0
  · simp
  have h3 : S.arg ≤ 0 := by
    rcases h1.lt_or_eq with h | h
    · exact (Complex.arg_neg_iff.2 h).le
    · exact (Complex.arg_eq_zero_iff.2 ⟨h2 h, h⟩).le
  have h4 := Complex.neg_pi_lt_arg S
  have h5 : (Complex.log S * (-(1 / 2) : ℂ)).im = -S.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]
    ring
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re, Complex.exp_im, h5]
  exact ⟨mul_nonneg (Real.exp_nonneg _)
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)),
    mul_nonneg (Real.exp_nonneg _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))⟩

/-- The inverse distance of two points of the curve lies in the first quadrant. -/
lemma IsSlope.inverseDistance_nonneg (hσ : IsSlope C Y σ) (ht : 0 ≤ t) (x y : Fin 3 → ℝ) :
    0 ≤ (complexInverseDistance (fun k => curvePoint σ t (x k))
        fun k => curvePoint σ t (y k)).re ∧
      0 ≤ (complexInverseDistance (fun k => curvePoint σ t (x k))
        fun k => curvePoint σ t (y k)).im := by
  have hm : Monotone σ :=
    monotone_of_deriv_nonneg (hσ.smooth.differentiable (by simp)) hσ.deriv_nonneg
  have h1 : ∀ s s', 0 ≤ t * ((s - s') * (σ s - σ s')) := fun s s' => mul_nonneg ht <| by
    rcases le_total s s' with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hm h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hm h))
  have h2 : ∀ s s', (curvePoint σ t s - curvePoint σ t s') ^ 2 =
      (((s - s') ^ 2 - (t * (σ s - σ s')) ^ 2 : ℝ) : ℂ) +
        ((-(2 * (t * ((s - s') * (σ s - σ s')))) : ℝ) : ℂ) * Complex.I := fun s s' => by
    rw [curvePoint, curvePoint]
    push_cast
    linear_combination (t * (σ s - σ s')) ^ 2 * Complex.I_sq
  have h3 : ∀ s s', ((curvePoint σ t s - curvePoint σ t s') ^ 2).im =
      -(2 * (t * ((s - s') * (σ s - σ s')))) := fun s s' => by
    rw [h2, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
    ring
  have h4 : ∀ s s', ((curvePoint σ t s - curvePoint σ t s') ^ 2).re =
      (s - s') ^ 2 - (t * (σ s - σ s')) ^ 2 := fun s s' => by
    rw [h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
    ring
  refine inverse_root_nonneg ?_ fun h => ?_
  · rw [Complex.im_sum]
    exact Finset.sum_nonpos fun k _ => by rw [h3]; linarith [h1 (x k) (y k)]
  · rw [Complex.im_sum, Finset.sum_eq_zero_iff_of_nonpos fun k _ => by
      rw [h3]; linarith [h1 (x k) (y k)]] at h
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k hk => ?_
    have h5 := h k hk
    rw [h3] at h5
    rw [h4]
    have h6 : (x k - y k) * (t * (σ (x k) - σ (y k))) = 0 := by linarith
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rw [sub_eq_zero.1 h7]
      simp
    · rw [h7]
      nlinarith [sq_nonneg (x k - y k)]

/-- The curve is real near the nuclei. -/
lemma IsSlope.curvePoint_eq (hσ : IsSlope C Y σ) (t : ℝ) {s : ℝ} (hs : |s| ≤ Y) :
    curvePoint σ t s = s := by
  rw [curvePoint, hσ.zero s hs]
  simp

/-- The inverse distance of a point of the curve from a nucleus. -/
lemma IsSlope.norm_inverseDistance_le (hσ : IsSlope C Y σ) (ht : 0 ≤ t) (x : R3) {y : R3}
    (hy : ∀ k, |y k| ≤ Y) :
    ‖complexInverseDistance (fun k => curvePoint σ t (x k)) fun k => (y k : ℂ)‖ ≤
      2 * (1 + C * t) * ‖x - y‖⁻¹ := by
  obtain ⟨ρ, hρ, hB⟩ := hσ.exists_isBend ht
  have h := (hB.inverseDistance x y).2 _ (slope_mem_bendDomain hρ ht le_rfl)
  simp only [bentPoint_slope, hσ.curvePoint_eq t (hy _)] at h
  rwa [← norm_sub_eq_sqrt] at h

/-- **The Coulomb energy on the curve** is the sum of a real attraction, a small attraction and a
repulsion in the first quadrant. -/
theorem exists_energy_split (mol : Molecule) (n : ℕ) (hC : 1 ≤ C) : ∃ P : ℝ, 1 ≤ P ∧
    (∀ b k, |mol.position b k| ≤ P) ∧ ∀ T ≥ 0, ∀ Y ≥ P * (1 + T) ^ P, ∀ σ, IsSlope C Y σ →
    ∀ t ∈ Icc 0 T, ∃ (v : Config n → ℝ) (N R : Config n → ℂ),
      Measurable v ∧ Measurable N ∧ Measurable R ∧
      (∀ x, mol.complexEnergy (fun p => curvePoint σ t (x p)) = v x + N x + R x) ∧
      (∀ x, |v x| ≤ P * ∑ j, ∑ b, ‖pos x j - mol.position b‖⁻¹) ∧
      (∀ x, ‖N x‖ ≤ P * (1 + T) ^ P / Y) ∧ ∀ x, 0 ≤ (R x).re ∧ 0 ≤ (R x).im := by
  classical
  have hZ : 0 ≤ ∑ b, mol.charge b := Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
  have hR : 0 ≤ ∑ b, ∑ k, |mol.position b k| :=
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hZb : ∀ b, mol.charge b ≤ ∑ b, mol.charge b := fun b =>
    Finset.single_le_sum (fun b _ => (mol.charge_pos b).le) (Finset.mem_univ b)
  have hRb : ∀ b k, |mol.position b k| ≤ ∑ b, ∑ k, |mol.position b k| := fun b k =>
    (Finset.single_le_sum (fun k _ => abs_nonneg (mol.position b k)) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun b => ∑ k, |mol.position b k|)
        (fun b _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ b))
  have hZn : 0 ≤ n * ((∑ b, mol.charge b) * (4 * C)) := by positivity
  set P : ℝ := 1 + ∑ b, mol.charge b + 2 * (∑ b, ∑ k, |mol.position b k|) +
    n * ((∑ b, mol.charge b) * (4 * C)) with hP
  have hP1 : 1 ≤ P := by linarith
  refine ⟨P, hP1, fun b k => by linarith [hRb b k], fun T hT Y hY σ hσ t ht => ?_⟩
  have h1T : 1 + T ≤ (1 + T) ^ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + T) hP1
  have hYP : P ≤ Y := (le_mul_of_one_le_right (by linarith) (by linarith)).trans hY
  have hY0 : 0 < Y := by linarith
  have hY2 : ∀ b k, |mol.position b k| ≤ Y / 2 := fun b k => by linarith [hRb b k]
  -- The curve does not move an electron with all coordinates below `Y`.
  let q : Config n → Fin n → Prop := fun x j => ∀ k, |x (j, k)| ≤ Y
  have hx : ∀ p, Measurable fun x : Config n => x p := fun p =>
    (EuclideanSpace.proj p : Config n →L[ℝ] ℝ).continuous.measurable
  have hq : ∀ j, MeasurableSet {x | q x j} := fun j => by
    simp only [q, ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (hx _).abs measurable_const
  have hc : ∀ p, Measurable fun x : Config n => curvePoint σ t (x p) := fun p => by
    have := Complex.measurable_ofReal.comp (hσ.smooth.continuous.measurable.comp (hx p))
    exact (Complex.measurable_ofReal.comp (hx p)).sub ((this.const_mul _).mul_const _)
  have hd : ∀ j b, Measurable fun x : Config n => ‖pos x j - mol.position b‖⁻¹ := fun j b => by
    simp only [norm_sub_eq_sqrt]
    exact (Finset.measurable_sum _ fun k _ => ((hx (j, k)).sub_const _).pow_const 2).sqrt.inv
  refine ⟨fun x => -∑ j, ∑ b, if q x j then mol.charge b * ‖pos x j - mol.position b‖⁻¹ else 0,
    fun x => -∑ j, ∑ b, if q x j then 0 else mol.charge b *
      complexInverseDistance (fun k => curvePoint σ t (x (j, k))) fun k => (mol.position b k : ℂ),
    fun x => ∑ j, ∑ k, if j < k then complexInverseDistance (fun i => curvePoint σ t (x (j, i)))
      fun i => curvePoint σ t (x (k, i)) else 0, ?_, ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun b _ =>
      ((hd j b).const_mul _).ite (hq j) measurable_const).neg
  · exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun b _ =>
      measurable_const.ite (hq j) (((Finset.measurable_sum _ fun k _ =>
        ((hc (j, k)).sub_const _).pow_const 2).pow_const _).const_mul _)).neg
  · refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    split_ifs
    · exact (Finset.measurable_sum _ fun i _ =>
        ((hc (j, i)).sub (hc (k, i))).pow_const 2).pow_const _
    · exact measurable_const
  · rw [Molecule.complexEnergy]
    congr 1
    push_cast
    rw [← neg_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : q x j
    · have h1 := complexInverseDistance_ofReal (pos x j) (mol.position b)
      simp only [h, ite_true, add_zero, hσ.curvePoint_eq t (h _)]
      rw [← dist_eq_norm, ← one_div, Complex.ofReal_mul]
      exact congrArg _ h1
    · simp only [h, ite_false, zero_add, Complex.ofReal_zero]
  · rw [abs_neg, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have h0 : 0 ≤ ‖pos x j - mol.position b‖⁻¹ := by positivity
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg (mol.charge_pos b).le h0)]
      exact mul_le_mul_of_nonneg_right (by linarith [hZb b]) h0
    · rw [abs_zero]
      exact mul_nonneg (by linarith) h0
  · have h1 : ∀ j b, ‖if q x j then 0 else mol.charge b * complexInverseDistance
        (fun k => curvePoint σ t (x (j, k))) fun k => (mol.position b k : ℂ)‖ ≤
        mol.charge b * (4 * C * (1 + T) / Y) := fun j b => by
      have h0 := (mol.charge_pos b).le
      split_ifs with h
      · rw [norm_zero]
        have := ht.1.trans ht.2
        positivity
      · obtain ⟨k, hk⟩ := not_forall.1 h
        have h2 : Y / 2 ≤ ‖pos x j - mol.position b‖ := by
          refine le_trans ?_ (PiLp.norm_apply_le (pos x j - mol.position b) k)
          have h3 := abs_sub_abs_le_abs_sub (x (j, k)) (mol.position b k)
          have h4 : ‖(pos x j - mol.position b) k‖ = |x (j, k) - mol.position b k| := rfl
          rw [h4]
          linarith [hY2 b k, not_le.1 hk]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ?_ h0
        refine (hσ.norm_inverseDistance_le ht.1 (pos x j) fun k => (hY2 b k).trans
          (by linarith)).trans ?_
        have h5 : ‖pos x j - mol.position b‖⁻¹ ≤ (Y / 2)⁻¹ := inv_anti₀ (by positivity) h2
        have h6 : 1 + C * t ≤ C * (1 + T) := by nlinarith [ht.2, ht.1]
        calc 2 * (1 + C * t) * ‖pos x j - mol.position b‖⁻¹
            ≤ 2 * (C * (1 + T)) * (Y / 2)⁻¹ := by gcongr
          _ = 4 * C * (1 + T) / Y := by field_simp; ring
    rw [norm_neg]
    refine (norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun b _ => h1 j b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hY0.le
    calc n * ((∑ b, mol.charge b) * (4 * C * (1 + T)))
        = n * ((∑ b, mol.charge b) * (4 * C)) * (1 + T) := by ring
      _ ≤ P * (1 + T) ^ P := mul_le_mul (by linarith) h1T (by linarith) (by linarith)
  · rw [Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_sum, Complex.im_sum]
    refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_,
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_⟩ <;> split_ifs
    · exact (hσ.inverseDistance_nonneg ht.1 _ _).1
    · simp
    · exact (hσ.inverseDistance_nonneg ht.1 _ _).2
    · simp

end MolecularGround
