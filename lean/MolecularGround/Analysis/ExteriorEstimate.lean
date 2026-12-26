module

public import MolecularGround.Analysis.GradientIdentity
public import MolecularGround.Analysis.ShiftedInverse
public import MolecularGround.Analysis.StateSpace

/-!
# The estimate outside a ball for one electron

Let `L < 0` and let `F` be a bounded weight with `|∇F| ≤ t`, `t²/2 < -L`. For `u` in `H²(ℝ³)` the
norms of `e^F u` and of its gradient are bounded by `e^F (h - L) u` and by `e^F u` on a ball
(`exists_exterior_estimate`). The constants do not depend on `F` or `u`. The reason is that the
potential is small outside a ball.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Parts

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] {f w l : EuclideanSpace ℝ ι → F} {g dw : ι → EuclideanSpace ℝ ι → F}

/-- Integration by parts for a function in `H²` and a function in `H¹`. -/
lemma HasH2Laplacian.integral_inner_gradient (h : HasH2Laplacian f g l)
    (hw : HasH1Gradient w dw) : ∑ i, ∫ x, ⟪g i x, dw i x⟫_ℝ = -∫ x, ⟪l x, w x⟫_ℝ := by
  obtain ⟨u, H, hu, hl⟩ := h.exists_testLimit
  obtain ⟨v, hv, v0, v1, -⟩ := hw.exists_smoothing
  replace v0 := v0.mono_univ
  replace v1 := fun i => (v1 i).mono_univ
  have h1 : ∀ k, ∑ i, ∫ x, ⟪partialDeriv i (u k) x, partialDeriv i (v k) x⟫_ℝ =
      -∫ x, ⟪Δ (u k) x, v k x⟫_ℝ := fun k => by
    have hi := fun i => (hu.isTest k).partialDeriv i
    simp only [laplacian_eq_sum_partialDeriv (hu.isTest k).smooth, sum_inner]
    rw [integral_finsetSum _ fun i _ => integrable_inner_of_memLp ((hi i).partialDeriv i).memLp
      (v0.memLp k), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => MolecularGround.integral_inner_partialDeriv
      ((hi i).smooth.differentiable (by simp)) ((hv k).differentiable (by simp)) i
      (integrable_inner_of_memLp ((hi i).partialDeriv i).memLp (v0.memLp k))
      (integrable_inner_of_memLp (hi i).memLp ((v1 i).memLp k))
      (integrable_inner_of_memLp (hi i).memLp (v0.memLp k))
  have h2 := tendsto_finsetSum Finset.univ fun i _ => (hu.gradient i).integral_inner (v1 i)
  simp only [h1] at h2
  rw [tendsto_nhds_unique h2 (hu.laplacian.integral_inner v0).neg]
  exact congrArg Neg.neg (integral_congr_ae (hl.mono fun x hx => by simp only [hx]))

/-- **Energy with a weight.** `∑ ∫ |∂ᵢ(a f)|² = ∑ ∫ |∂ᵢa|² |f|² - ∫ ⟨a Δf, a f⟩`. -/
lemma HasH2Laplacian.sum_integral_sq_mulGradient (h : HasH2Laplacian f g l)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsBoundedSmooth a) :
    ∑ i, ∫ x, ‖mulGradient a f g i x‖ ^ 2 =
      (∑ i, ∫ x, ‖partialDeriv i a x • f x‖ ^ 2) - ∫ x, ⟪a x • l x, a x • f x⟫_ℝ := by
  have hH := h.hasH1Gradient
  have h1 := h.integral_inner_gradient ((hH.mul ha).mul ha)
  simp only [real_inner_smul_left, ← real_inner_smul_right] at h1 ⊢
  rw [sub_eq_add_neg, ← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add ((ha.memLp_deriv hH.memLp i).integrable_norm_pow two_ne_zero)
    (integrable_inner_of_memLp (hH.memLp_gradient i) (((hH.mul ha).mul ha).memLp_gradient i))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mulGradient, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm (f x) (g i x)]
  ring

end Parts

/-- `H_q` is symmetric. -/
lemma integral_inner_shifted {mol : Molecule} {L : ℝ} {q : ℕ} {v w lv lw : Config q → ℂ}
    {dv dw : Fin q × Fin 3 → Config q → ℂ}
    (hv : HasH2Laplacian v dv lv) (hw : HasH2Laplacian w dw lw) :
    ∫ y, ⟪mol.shifted L w lw y, v y⟫_ℝ = ∫ y, ⟪w y, mol.shifted L v lv y⟫_ℝ := by
  have h1 := hw.integral_inner_gradient hv.hasH1Gradient
  have h2 := hv.integral_inner_gradient hw.hasH1Gradient
  have h3 : ∫ y, ⟪lw y, v y⟫_ℝ = ∫ y, ⟪w y, lv y⟫_ℝ := by
    simp only [real_inner_comm] at h1 h2 ⊢
    linarith
  rw [← sub_eq_zero, ← integral_sub (integrable_inner_of_memLp hw.memLp_shifted
    hv.hasH1Gradient.memLp) (integrable_inner_of_memLp hw.hasH1Gradient.memLp hv.memLp_shifted)]
  have h4 : ∀ y, ⟪mol.shifted L w lw y, v y⟫_ℝ - ⟪w y, mol.shifted L v lv y⟫_ℝ =
      -(1 / 2) * (⟪lw y, v y⟫_ℝ - ⟪w y, lv y⟫_ℝ) := fun y => by
    simp only [Molecule.shifted, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  simp only [h4]
  rw [integral_const_mul, integral_sub (integrable_inner_of_memLp hw.memLp_laplacian
    hv.hasH1Gradient.memLp) (integrable_inner_of_memLp hw.hasH1Gradient.memLp hv.memLp_laplacian),
    h3, sub_self, mul_zero]

/-- The function `(h - L) u`, where `l` is the Laplacian of `u`. -/
def Molecule.residual (mol : Molecule) (L : ℝ) (u l : R3 → ℂ) (y : R3) : ℂ :=
  -(1 / 2 : ℝ) • l y - (mol.potential y + L) • u y

variable {mol : Molecule} {L : ℝ} {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}

lemma HasH2Laplacian.memLp_residual (h : HasH2Laplacian u g l) (mol : Molecule) (L : ℝ) :
    MemLp (mol.residual L u l) 2 volume := by
  obtain ⟨C, -, hV⟩ := exists_potential_bound mol
  refine ((h.memLp_laplacian.const_smul (-(1 / 2 : ℝ))).sub
    ((hV ℂ _ _ h.hasH1Gradient).1.add (h.hasH1Gradient.memLp.const_smul L))).ae_eq
      (ae_of_all _ fun y => ?_)
  simp only [Molecule.residual, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, add_smul]

/-- The part of the gradient of `a u` in which the derivative falls on `a`. -/
lemma IsBoundedSmooth.sum_integral_sq_le {a : R3 → ℝ} {t : ℝ} (ha : IsBoundedSmooth a)
    (hu : MemLp u 2 volume)
    (hat : ∀ y, ∑ i, partialDeriv i a y ^ 2 ≤ t ^ 2 * a y ^ 2) :
    ∑ i, ∫ y, ‖partialDeriv i a y • u y‖ ^ 2 ≤ t ^ 2 * ∫ y, ‖a y • u y‖ ^ 2 := by
  have h1 := fun i => (ha.memLp_deriv hu i).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => h1 i]
  refine integral_mono (integrable_finsetSum _ fun i _ => h1 i)
    (((ha.memLp hu).integrable_norm_pow two_ne_zero).const_mul _) fun y => ?_
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hat y) (sq_nonneg _)

private lemma exterior_algebra {δ t L L₀ G W S J K C : ℝ} (hδ : 0 < δ) (hL : L ≤ L₀)
    (hδL : 4 * δ = -2 * L₀ - t ^ 2) (hG : 0 ≤ G) (hW : 0 ≤ W) (hS : 0 ≤ S) (hJ : 0 ≤ J)
    (hC : 0 ≤ C) (hK : K ≤ G / 4)
    (h : G ≤ t ^ 2 * W + (1 / δ * S + δ * W + 2 * K + δ * W + 2 * C * J + 2 * L * W)) :
    G + W ≤ (2 + 1 / (2 * δ)) * (1 / δ + 2 * C) * (S + J) := by
  have h1 : 1 / 2 * G + 2 * δ * W ≤ 1 / δ * S + 2 * C * J := by nlinarith
  have h2 : 1 / δ * S + 2 * C * J ≤ (1 / δ + 2 * C) * (S + J) := by
    have h3 : 0 ≤ 1 / δ * J := by positivity
    have h4 : 0 ≤ C * S := by positivity
    linarith
  have h3 : G + W ≤ (2 + 1 / (2 * δ)) * (1 / 2 * G + 2 * δ * W) := by
    have h4 : (2 + 1 / (2 * δ)) * (1 / 2 * G + 2 * δ * W) =
        G + W + (4 * δ * W + 1 / (4 * δ) * G) := by
      field_simp
      ring
    have h5 : 0 ≤ 4 * δ * W + 1 / (4 * δ) * G := by positivity
    linarith
  rw [mul_assoc]
  exact h3.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity))

private lemma exterior_pointwise {δ V L : ℝ} (hδ : 0 < δ) (r w : ℂ) :
    -⟪(-2 : ℝ) • r - (2 * (V + L)) • w, w⟫_ℝ ≤
      1 / δ * ‖r‖ ^ 2 + δ * ‖w‖ ^ 2 + 2 * (V * ‖w‖ ^ 2) + 2 * L * ‖w‖ ^ 2 := by
  have h5 := real_inner_le_norm r w
  have h6 : 0 ≤ 1 / δ * (‖r‖ - δ * ‖w‖) ^ 2 := by positivity
  have h7 : 1 / δ * (‖r‖ - δ * ‖w‖) ^ 2 =
      1 / δ * ‖r‖ ^ 2 + δ * ‖w‖ ^ 2 - 2 * (‖r‖ * ‖w‖) := by
    field_simp
    ring
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- **The estimate outside a ball.** -/
theorem exists_exterior_estimate (mol : Molecule) {L₀ t : ℝ} (h : t ^ 2 / 2 < -L₀) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ L ≤ L₀, ∀ {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, HasH2Laplacian u g l →
      ∀ {a : R3 → ℝ}, IsBoundedSmooth a →
        (∀ y, ∑ i, partialDeriv i a y ^ 2 ≤ t ^ 2 * a y ^ 2) →
        (∑ i, ∫ y, ‖mulGradient a u g i y‖ ^ 2) + ∫ y, ‖a y • u y‖ ^ 2 ≤
          C * ((∫ y, ‖a y • mol.residual L u l y‖ ^ 2) +
            ∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2) := by
  set δ : ℝ := (-2 * L₀ - t ^ 2) / 4 with hδ
  have hδ0 : 0 < δ := by linarith
  set ε : ℝ := 1 / (16 * (mol.numNuclei + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, R, hC, hV⟩ := exists_potential_le mol hε0 (by positivity : 0 < δ / 2)
  refine ⟨(2 + 1 / (2 * δ)) * (1 / δ + 2 * C), R, by positivity,
    fun L hL u l g hu a ha hat => ?_⟩
  have hw := hu.hasH1Gradient.mul ha
  have hr := ha.memLp (hu.memLp_residual mol L)
  have h1 := fun b => hw.hardy isRelative_id (mol.position b)
  simp only [ContinuousLinearMap.id_apply, id] at h1
  have iS := hr.integrable_norm_pow two_ne_zero
  have iW := hw.memLp.integrable_norm_pow two_ne_zero
  have iK := fun b => (h1 b).1.integrable_norm_pow two_ne_zero
  have iJ : Integrable ((Metric.ball 0 R).indicator fun y => ‖a y • u y‖ ^ 2) :=
    iW.indicator measurableSet_ball
  -- the terms of the equation
  have h2 : ∀ y, -⟪a y • l y, a y • u y⟫_ℝ ≤ 1 / δ * ‖a y • mol.residual L u l y‖ ^ 2 +
      δ * ‖a y • u y‖ ^ 2 + 2 * (ε * ∑ b, ‖‖y - mol.position b‖⁻¹ • a y • u y‖ ^ 2) +
      δ * ‖a y • u y‖ ^ 2 + 2 * C * (Metric.ball 0 R).indicator (fun y => ‖a y • u y‖ ^ 2) y +
      2 * L * ‖a y • u y‖ ^ 2 := fun y => by
    have e1 : a y • l y = (-2 : ℝ) • (a y • mol.residual L u l y) -
        (2 * (mol.potential y + L)) • (a y • u y) := by
      simp only [Molecule.residual]
      module
    have e2 : ∑ b, ‖‖y - mol.position b‖⁻¹ • a y • u y‖ ^ 2 =
        (∑ b, ‖y - mol.position b‖⁻¹ ^ 2) * ‖a y • u y‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [norm_smul (‖y - mol.position b‖⁻¹), mul_pow, Real.norm_eq_abs, sq_abs]
    have e3 : C * (Metric.ball 0 R).indicator (fun y => ‖a y • u y‖ ^ 2) y =
        (if ‖y‖ < R then C else 0) * ‖a y • u y‖ ^ 2 := by
      by_cases hy : ‖y‖ < R
      · rw [Set.indicator_of_mem (by simpa using hy), ite_eq_left hy]
      · rw [Set.indicator_of_notMem (by simpa using hy), ite_eq_right hy, mul_zero, zero_mul]
    have h3 := mul_le_mul_of_nonneg_right (hV y) (sq_nonneg ‖a y • u y‖)
    have h4 := exterior_pointwise (V := mol.potential y) (L := L) hδ0
      (a y • mol.residual L u l y) (a y • u y)
    rw [e1, e2, mul_assoc 2 C, e3]
    linarith
  have h3 := ha.sum_integral_sq_le hu.hasH1Gradient.memLp hat
  have h4 : -∫ y, ⟪a y • l y, a y • u y⟫_ℝ ≤
      1 / δ * (∫ y, ‖a y • mol.residual L u l y‖ ^ 2) + δ * (∫ y, ‖a y • u y‖ ^ 2) +
      2 * (ε * ∑ b, ∫ y, ‖‖y - mol.position b‖⁻¹ • a y • u y‖ ^ 2) +
      δ * (∫ y, ‖a y • u y‖ ^ 2) + 2 * C * (∫ y in Metric.ball 0 R, ‖a y • u y‖ ^ 2) +
      2 * L * ∫ y, ‖a y • u y‖ ^ 2 := by
    have i1 := iS.const_mul (1 / δ)
    have i2 := iW.const_mul δ
    have i3 := ((integrable_finsetSum Finset.univ fun b _ => iK b).const_mul ε).const_mul 2
    have i4 := iJ.const_mul (2 * C)
    have i5 := iW.const_mul (2 * L)
    have j1 := i1.add i2
    have j2 := j1.add i3
    have j3 := j2.add i2
    have j4 := j3.add i4
    rw [← integral_neg]
    refine (integral_mono (integrable_inner_of_memLp (ha.memLp hu.memLp_laplacian) hw.memLp).neg
      (j4.add i5) h2).trans_eq ?_
    rw [integral_add' j4 i5, integral_add' j3 i4, integral_add' j2 i2, integral_add' j1 i3,
      integral_add' i1 i2]
    simp only [integral_const_mul]
    rw [integral_finsetSum _ fun b _ => iK b, integral_indicator measurableSet_ball]
  have h5 := hu.sum_integral_sq_mulGradient ha
  refine exterior_algebra (t := t) (L := L) (L₀ := L₀)
    (K := ε * ∑ b, ∫ y, ‖‖y - mol.position b‖⁻¹ • a y • u y‖ ^ 2) hδ0 hL
    (by rw [hδ]; ring) (by positivity) (by positivity) (by positivity) (by positivity) hC ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => (h1 b).2) hε0.le).trans ?_
    have hG : 0 ≤ ∑ i, ∫ y, ‖mulGradient a u g i y‖ ^ 2 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε,
      div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · linarith

end MolecularGround
