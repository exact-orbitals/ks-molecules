module

public import MolecularGround.Analysis.PatchSource
public import MolecularGround.Analysis.LeavingRotations

/-!
# The difference quotients of a function in `H²`

Let `w` be in `H²`. If `w` and `(H_n - E) w` have an exponential weight near the direction `ν`, then
the difference quotients of `w` along rotations of the electrons that leave have every smaller
weight, uniformly in the angle (`exists_turnDiff_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {e : Division n m q} {a b : Fin m × Fin 3} {ν : Config m}

/-- **The difference quotients have every smaller weight.** -/
theorem exists_turnDiff_le (h : a ≠ b) (hν : ‖ν‖ = 1) (mol : Molecule) (E : ℝ) {t ρ ρ' β : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hρ : 0 ≤ ρ) (hρ' : ρ < ρ') (hβ : 0 ≤ β) :
    ∃ K : ℝ≥0, ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian w g l →
      MemLp (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) • w x) 2
        (volume.restrict (e.patch ν t)) →
      MemLp (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) • mol.shifted E w l x) 2
        (volume.restrict (e.patch ν t)) →
      ∀ s ∈ Set.Ioc 0 (t / 8),
        eLpNorm (fun x => Real.exp (ρ * ‖e.leaving x‖ + β * ‖e.staying x‖) •
          (s⁻¹ • (w (e.turn h s x) - w x))) 2 (volume.restrict (e.patch ν (t / 8))) ≤
        K * (eLpNorm (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) • w x) 2
            (volume.restrict (e.patch ν t)) +
          eLpNorm (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) •
            mol.shifted E w l x) 2 (volume.restrict (e.patch ν t))) := by
  have hρ'0 : 0 ≤ ρ' := hρ.trans hρ'.le
  set Ω := e.patch ν t with hΩ
  have mΩ : MeasurableSet Ω := e.measurableSet_patch
  obtain ⟨ψ, φ, C, hC, hφ, -⟩ := exists_isCutoff e ν ht (inv_pos.2 ht)
  set M := 1 + C * C with hM
  have hM0 : 0 ≤ M := by positivity
  have hφ0 : ∀ x, |φ x| ≤ M := fun x => by
    rw [abs_of_nonneg (hφ.nonneg x)]
    exact (hφ.le_one x).trans (by nlinarith)
  have hφ1 : ∀ i x, |partialDeriv i φ x| ≤ M := fun i x =>
    (hφ.deriv_le i x).trans ((mul_le_mul_of_nonneg_left (hφ.root_le x) hC).trans (by linarith))
  have hφz : ∀ x ∉ Ω, φ x = 0 := hφ.eq_zero
  have hφz' : ∀ i, ∀ x ∉ Ω, partialDeriv i φ x = 0 := fun i x hx => hφ.deriv_eq_zero i x (.inl hx)
  obtain ⟨C₁, hC₁⟩ := exists_weighted_gradient_le (n := n) hφ.smooth hφ0 hφ1 hφz hφz' mΩ mol E e
    hρ'0 hβ
  -- The two smooth weights.
  set Φ := e.bracket ρ β with hΦ
  set Φ' := e.bracket ρ' β with hΦ'
  have hΦs : ContDiff ℝ ∞ Φ := e.contDiff_bracket
  have hΦs' : ContDiff ℝ ∞ Φ' := e.contDiff_bracket
  have hexp : ContDiff ℝ ∞ fun x => Real.exp (Φ x) := Real.contDiff_exp.comp hΦs
  have hexp' : ContDiff ℝ ∞ fun x => Real.exp (Φ' x) := Real.contDiff_exp.comp hΦs'
  set A : Config n → ℝ := fun x => φ x * Real.exp (Φ x) with hA
  have hAs : ContDiff ℝ ∞ A := hφ.smooth.mul hexp
  set B := M + M * (ρ + β) with hB
  have hB0 : 0 ≤ B := by positivity
  have hAd : ∀ i x, |partialDeriv i A x| ≤ B * Ω.indicator (fun x => Real.exp (Φ x)) x := by
    intro i x
    rw [partialDeriv_mul (hφ.smooth.differentiable (by simp) x) (hexp.differentiable (by simp) x),
      partialDeriv_exp (hΦs.differentiable (by simp) x)]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, show φ x * (Real.exp (Φ x) * partialDeriv i Φ x) +
        partialDeriv i φ x * Real.exp (Φ x) =
          (φ x * partialDeriv i Φ x + partialDeriv i φ x) * Real.exp (Φ x) by ring, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (Real.exp_pos _).le
      rw [abs_mul]
      have h4 := mul_le_mul (hφ0 x) (e.abs_partialDeriv_bracket_le hρ hβ i x) (abs_nonneg _) hM0
      linarith [hφ1 i x]
    · rw [hφz x hx, hφz' i x hx, zero_mul, zero_mul, add_zero, abs_zero,
        Set.indicator_of_notMem hx, mul_zero]
  -- A factor `|X|` costs a small part of the weight.
  set K := 4 / (ρ' - ρ) with hK
  have hδ : 0 < ρ' - ρ := sub_pos.2 hρ'
  have hK0 : 0 < K := by positivity
  have hcost : ∀ x (c : ℝ), |c| ≤ 4 * ‖e.leaving x‖ →
      |c| * Real.exp (Φ x) ≤ K * Real.exp (Φ' x) := by
    intro x c hc
    set r := √(1 + ‖e.leaving x‖ ^ 2) with hr
    have h1 : ‖e.leaving x‖ ≤ r := norm_le_bracket _
    have h2 : Φ' x = (ρ' - ρ) * r + Φ x := by
      simp only [hΦ, hΦ', Division.bracket, Division.leavingL_apply, ← hr]
      ring
    have h3 : (ρ' - ρ) * r ≤ Real.exp ((ρ' - ρ) * r) := by
      linarith [Real.add_one_le_exp ((ρ' - ρ) * r)]
    have h4 : |c| ≤ K * Real.exp ((ρ' - ρ) * r) := by
      refine hc.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_)
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    rw [h2, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  refine ⟨Fintype.card (Fin n × Fin 3) * (K.toNNReal * (C₁ + (B * Real.exp (ρ' + β)).toNNReal)),
    fun w l g hw hP hQ s hs => ?_⟩
  set P := eLpNorm (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) • w x) 2
    (volume.restrict Ω) with hPdef
  set Q := eLpNorm (fun x => Real.exp (ρ' * ‖e.leaving x‖ + β * ‖e.staying x‖) •
    mol.shifted E w l x) 2 (volume.restrict Ω) with hQdef
  have mw := hw.hasH1Gradient.memLp.aestronglyMeasurable
  have mg := fun i => (hw.hasH1Gradient.memLp_gradient i).aestronglyMeasurable
  -- The function under the cutoff and its gradient.
  set f : Config n → ℂ := fun x => A x • w x with hf
  set G : Fin n × Fin 3 → Config n → ℂ := fun i x => A x • g i x + partialDeriv i A x • w x with hG
  set w' : Config n → ℂ := fun x => (B * Ω.indicator (fun x => Real.exp (Φ' x)) x) • w x with hw'
  have mw' : AEStronglyMeasurable w' volume :=
    ((hexp'.continuous.aestronglyMeasurable.indicator mΩ).const_mul B).smul mw
  have hw'P : eLpNorm w' 2 volume ≤ (B * Real.exp (ρ' + β)).toNNReal * P := by
    have h1 : w' = fun x => Ω.indicator (fun x => B * Real.exp (Φ' x)) x • w x := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hw', hx]
    rw [h1, eLpNorm_indicator_smul mΩ]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((continuous_const.mul hexp'.continuous).aestronglyMeasurable.smul mw.restrict)
        (ae_of_all _ fun x => ?_) 2
    change ‖(B * Real.exp (Φ' x)) • w x‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 := Real.exp_le_exp.2 (e.bracket_le hρ'0 hβ x)
    rw [Real.exp_add] at h2
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hB0) (norm_nonneg (w x))]
  -- One component of the gradient with a factor of the order `|X|`.
  have hcomp : ∀ i (c : Config n → ℝ), Continuous c → (∀ x ∈ Ω, |c x| ≤ 4 * ‖e.leaving x‖) →
      eLpNorm (fun x => c x • G i x) 2 volume ≤
        K.toNNReal * (C₁ + (B * Real.exp (ρ' + β)).toNNReal) * (P + Q) := by
    intro i c hc hcb
    have m1 : AEStronglyMeasurable (fun x => (φ x * Real.exp (Φ' x)) • g i x) volume :=
      (hφ.smooth.continuous.mul hexp'.continuous).aestronglyMeasurable.smul (mg i)
    have h1 : ∀ x, ‖c x • G i x‖ ≤ K * ‖‖(φ x * Real.exp (Φ' x)) • g i x‖ + ‖w' x‖‖ := by
      intro x
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖(φ x * Real.exp (Φ' x)) • g i x‖ + ‖w' x‖)]
      by_cases hx : x ∈ Ω
      · have h2 := hcost x (c x) (hcb x hx)
        have h3 := hAd i x
        rw [Set.indicator_of_mem hx] at h3
        simp only [hG, hw', Set.indicator_of_mem hx]
        rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hB0]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hA, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ |φ x| * ‖g i x‖)
        have h5 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ B * ‖w x‖)
        have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg (w x)))
          (abs_nonneg (c x))
        linarith
      · have h3 : partialDeriv i A x = 0 := by
          have := hAd i x
          rw [Set.indicator_of_notMem hx, mul_zero] at this
          exact abs_nonpos_iff.1 this
        have h4 : A x = 0 := by
          simp only [hA, hφz x hx, zero_mul]
        simp only [hG]
        rw [h3, h4, zero_smul, zero_smul, add_zero, smul_zero, norm_zero]
        exact mul_nonneg hK0.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have m2 : AEStronglyMeasurable (fun x => c x • G i x) volume :=
      hc.aestronglyMeasurable.smul ((hAs.continuous.aestronglyMeasurable.smul (mg i)).add
        ((contDiff_partialDeriv hAs i).continuous.aestronglyMeasurable.smul mw))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul m2 (ae_of_all _ h1) 2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ((eLpNorm_add_le one_le_two).trans ?_) _
    rw [eLpNorm_norm (fun x => (φ x * Real.exp (Φ' x)) • g i x) m1, eLpNorm_norm w' mw', add_mul]
    exact add_le_add (hC₁ w l g hw i) (hw'P.trans (mul_le_mul_right le_self_add _))
  have hr1 : ∀ x ∈ Ω, 1 ≤ ‖e.leaving x‖ ∧ ‖x‖ ≤ 2 * ‖e.leaving x‖ := fun x hx =>
    have := e.patch_geometry hν ht ht' hx
    ⟨this.1, this.2.1⟩
  have hfin : ∀ N : ℝ≥0, (N : ℝ≥0∞) * (P + Q) < ⊤ := fun N =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hP, hQ⟩)
  have hGm : ∀ i, MemLp (G i) 2 volume := fun i => by
    have h1 := hcomp i (fun _ => 1) continuous_const fun x hx => by
      rw [abs_one]
      linarith [(hr1 x hx).1]
    simp only [one_smul] at h1
    refine h1.trans_lt ?_
    have h2 := hfin (K.toNNReal * (C₁ + (B * Real.exp (ρ' + β)).toNNReal))
    push_cast at h2
    exact h2
  have hfm : MemLp f 2 volume := by
    have h1 : ∀ x, ‖f x‖ ≤ ‖w' x‖ := fun x => by
      by_cases hx : x ∈ Ω
      · simp only [hf, hw', hA, Set.indicator_of_mem hx]
        rw [norm_smul, norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hB0,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h2 : Φ x ≤ Φ' x := by
          simp only [hΦ, hΦ', Division.bracket]
          gcongr
        have h3 : M ≤ B := by
          rw [hB]
          nlinarith
        have h4 := mul_le_mul ((hφ0 x).trans h3) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le hB0
        exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      · simp only [hf, hA, hφz x hx, zero_mul, zero_smul, norm_zero]
        exact norm_nonneg _
    refine (eLpNorm_mono (hAs.continuous.aestronglyMeasurable.smul mw) h1).trans_lt
      (hw'P.trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hP
  have hH : HasH1Gradient f G := ⟨hfm, hGm, hw.hasH1Gradient.weak_smul hAs⟩
  -- The difference quotient of `f`.
  have h1 := hH.eLpNorm_rotation_sub_le (e.leavingIndex_injective.ne h) s
  have h2 : eLpNorm (fun x => ∑ i, rotationGenerator (e.leavingIndex a) (e.leavingIndex b) x i •
      G i x) 2 volume ≤ Fintype.card (Fin n × Fin 3) *
        (K.toNNReal * (C₁ + (B * Real.exp (ρ' + β)).toNNReal) * (P + Q)) := by
    have h3 : (fun x => ∑ i, rotationGenerator (e.leavingIndex a) (e.leavingIndex b) x i •
        G i x) = ∑ i, fun x => rotationGenerator (e.leavingIndex a) (e.leavingIndex b) x i •
          G i x := by
      funext x
      rw [Finset.sum_apply]
    rw [h3]
    refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun i _ => hcomp i _
      ((EuclideanSpace.proj i).continuous.comp (rotationGenerator _ _).continuous)
        fun x hx => (abs_rotationGenerator_le x i).trans (by linarith [(hr1 x hx).2])).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- On the small region the cutoff is one before and after the rotation.
  have hone : ∀ x ∈ e.patch ν (t / 4), φ x = 1 := fun x hx =>
    hφ.eq_one x (e.patch_subset_coneInterior ht hx)
  have hpt : ∀ x ∈ e.patch ν (t / 8),
      ‖Real.exp (ρ * ‖e.leaving x‖ + β * ‖e.staying x‖) • (s⁻¹ • (w (e.turn h s x) - w x))‖ ≤
        s⁻¹ * ‖f (e.turn h s x) - f x‖ := by
    intro x hx
    have h3 : e.turn h s x ∈ e.patch ν (t / 4) := by
      refine e.turn_mem_patch h hν (by positivity) ?_ ?_
      · rwa [show t / 4 / 2 = t / 8 by ring]
      · rw [abs_of_pos hs.1]
        linarith [hs.2]
    have h4 := hone x (e.patch_mono (by positivity) (by linarith) hx)
    have h5 : Φ (e.turn h s x) = Φ x := by
      simp only [hΦ, Division.bracket, Division.leavingL_apply, Division.stayingL_apply,
        e.norm_leaving_turn, e.staying_turn]
    simp only [hf, hA]
    rw [hone _ h3, h4, h5, one_mul, ← smul_sub, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (inv_pos.2 hs.1).le, ← mul_assoc, ← mul_assoc, mul_comm (s⁻¹)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (e.le_bracket hρ hβ x)) (inv_pos.2 hs.1).le) (norm_nonneg _)
  have mt : AEStronglyMeasurable (fun x => w (e.turn h s x)) volume :=
    mw.comp_measurePreserving (e.measurePreserving_turn h s)
  have hWc : Continuous fun x => Real.exp (ρ * ‖e.leaving x‖ + β * ‖e.staying x‖) :=
    Real.continuous_exp.comp ((continuous_const.mul e.continuous_leaving.norm).add
      (continuous_const.mul e.continuous_staying.norm))
  have md : AEStronglyMeasurable (fun x => w (e.turn h s x) - w x) volume := mt.sub mw
  have md' : AEStronglyMeasurable (fun x => s⁻¹ • (w (e.turn h s x) - w x)) volume :=
    md.const_smul s⁻¹
  have ml : AEStronglyMeasurable (fun x => Real.exp (ρ * ‖e.leaving x‖ + β * ‖e.staying x‖) •
      (s⁻¹ • (w (e.turn h s x) - w x))) volume :=
    hWc.aestronglyMeasurable.smul md'
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ml.restrict
    (ae_restrict_of_forall_mem e.measurableSet_patch hpt) 2).trans ?_
  refine (mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans (h1.trans
    (mul_le_mul_right h2 _))) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hs.1).le, abs_of_pos hs.1,
    inv_mul_cancel₀ hs.1.ne', ENNReal.ofReal_one, one_mul]
  push_cast
  ring

end MolecularGround
