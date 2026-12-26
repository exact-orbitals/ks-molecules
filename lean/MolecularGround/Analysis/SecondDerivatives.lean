module

public import MolecularGround.Analysis.UnitComparison
public import MolecularGround.Analysis.BoundedGradient

/-!
# Second derivatives of the unit vectors

A translate of a solution of the equation of the unit vectors is a solution as well. The comparison
of the two bounds the gradients of the difference quotients, so the solution has second derivatives
that are locally in `L²` (`IsUnitSolution.exists_second_derivatives`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ρ : R3 → ℝ} {D : H →L[ℝ] H} {u : R3 → H} {du : Fin 3 → R3 → H}

omit [CompleteSpace H] in
lemma IsUnitSolution.translate (h : IsUnitSolution ρ D u du) (a : R3) :
    IsUnitSolution (fun x => ρ (x + a)) D (fun x => u (x + a)) fun i x => du i (x + a) := by
  refine ⟨h.isLocalH1.translate a,
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h.norm_eq,
    fun z dz hz hc => ?_⟩
  have h1 := h.equation _ _ (hz.translate (-a)) (hc.comp_homeomorph (Homeomorph.addRight (-a)))
  rw [← integral_add_right_eq_self _ a] at h1
  simpa only [add_neg_cancel_right] using h1

omit [CompleteSpace H] in
lemma HasGap.translate {S S' : Set R3} {θ B : ℝ} (h : HasGap ρ du S' θ B) {a : R3}
    (hS : ∀ x ∈ S, x + a ∈ S') :
    HasGap (fun x => ρ (x + a)) (fun i x => du i (x + a)) S θ B := fun f df hf hc hfS => by
  have h1 := h _ _ (hf.translate (-a)) (hc.comp_homeomorph (Homeomorph.addRight (-a))) ?_
  · rw [← integral_add_right_eq_self _ a, ← integral_add_right_eq_self (fun x => ρ x * ∑ i, _) a,
      ← integral_add_right_eq_self (fun x => ρ x * ‖f (x + -a)‖ ^ 2) a] at h1
    simpa only [add_neg_cancel_right] using h1
  · intro x hx
    have h2 : x + -a ∈ tsupport f := by
      have h3 := tsupport_comp_eq_preimage f (Homeomorph.addRight (-a))
      exact h3.le hx
    simpa using hS _ (hfS h2)

omit [CompleteSpace H] in
lemma HasGap.mono {S S' : Set R3} {θ B : ℝ} (h : HasGap ρ du S' θ B)
    (hS : S ⊆ S') : HasGap ρ du S θ B := fun f df hf hc hfS => h f df hf hc (hfS.trans hS)

/-- **Second derivatives.** The unit vectors have second derivatives that are locally in `L²`, if
the strict inequality holds in every ball. -/
theorem IsUnitSolution.exists_second_derivatives [TopologicalSpace.SeparableSpace H]
    (h : IsUnitSolution ρ D u du) (hρ : LocallyLipschitz ρ) (h0 : ∀ x, 0 < ρ x)
    (gap : ∀ R, ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ HasGap ρ du (Metric.ball 0 R) θ B) :
    ∃ ddu : Fin 3 → Fin 3 → R3 → H, ∀ a, HasWeakGradientOn Set.univ (du a) (ddu a) ∧
      ∀ b, LocallyMemLp Set.univ (ddu a b) 2 := by
  refine Classical.axiomOfChoice fun b => exists_weakGradient_of_cutoff fun η hη hη1 => ?_
  obtain ⟨R, hR0, hR⟩ := hη.compact.isCompact.isBounded.subset_ball_lt 0 0
  obtain ⟨θ, B, hθ, hθ1, hB, hg⟩ := gap (R + 1)
  obtain ⟨C, δ, hδ, hC⟩ := h.exists_integral_le hρ.continuous h0 hη hη1 hθ hθ1 hB
    (hg.mono (hR.trans (Metric.ball_subset_ball (by linarith))))
  obtain ⟨L, hL⟩ := hρ.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : R3) (R + 1))
  obtain ⟨χ, hχ, -, -, V, hV, hBV, hχV⟩ := exists_cutoff_eq_one isOpen_univ
    (isCompact_closedBall (0 : R3) (R + 1)) (Set.subset_univ _)
  have hw := h.isLocalH1.weak.hasH1Gradient_smul h.isLocalH1.memLp_two h.isLocalH1.gradient hχ
    (Set.subset_univ _)
  set w : R3 → H := fun x => χ x • u x with hwdef
  set dw : Fin 3 → R3 → H := fun i x => χ x • du i x + partialDeriv i χ x • u x with hdw
  have hwu : ∀ x ∈ Metric.closedBall (0 : R3) (R + 1), w x = u x ∧ ∀ i, dw i x = du i x :=
    fun x hx => by
      have h1 := hχV x (hBV hx)
      have h2 := partialDeriv_eq_zero_of_eq_one hV hχV (hBV hx)
      simp [hwdef, hdw, h1, h2]
  have hSB : ∀ x ∈ tsupport η, x ∈ Metric.closedBall (0 : R3) (R + 1) := fun x hx =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hR hx))
  set J := ∫ x in Metric.closedBall (0 : R3) (R + 1), (1 + ∑ a, ‖du a x‖ ^ 2) with hJ
  have hG := hw.exists_smul_gradient b hη (C := |C| * ((∫ x, ‖dw b x‖ ^ 2) + L ^ 2 * J)) ?_
  · obtain ⟨G, hG⟩ := hG
    refine ⟨G, hG.congr_ae (ae_of_all _ fun x => ?_)⟩
    by_cases hx : x ∈ tsupport η
    · simp only [(hwu x (hSB x hx)).2 b]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hδ' : ∀ᶠ t in 𝓝[>] (0 : ℝ), L * t < δ := by
    have h1 : Tendsto (fun t : ℝ => (L : ℝ) * t) (𝓝[>] 0) (𝓝 (L * 0)) :=
      (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  filter_upwards [hδ', Ioo_mem_nhdsGT zero_lt_one] with t ht ht1 a
  have hst : ‖step b t‖ = t := by simp [step, norm_smul, abs_of_pos ht1.1]
  have hSB' : ∀ x ∈ tsupport η, x + step b t ∈ Metric.ball (0 : R3) (R + 1) := fun x hx => by
    have h1 := mem_ball_zero_iff.1 (hR hx)
    have h2 := norm_add_le x (step b t)
    exact mem_ball_zero_iff.2 (by linarith [ht1.2])
  have hSB'' := fun x hx => Metric.ball_subset_closedBall (hSB' x hx)
  have h1 := hC _ _ _ (L * t) (h.translate (step b t))
    (hρ.continuous.comp (continuous_id.add continuous_const)) ht.le (fun x hx => by
      have h2 := hL.dist_le_mul _ (hSB'' x hx) _ (hSB x hx)
      rwa [dist_self_add_left, hst, Real.dist_eq] at h2) (hg.translate hSB') a
  have hS := hη.compact.isCompact.measurableSet
  have hW : IntegrableOn (fun x => 1 + ∑ a, ‖du a x‖ ^ 2) (Metric.closedBall (0 : R3) (R + 1)) :=
    memLp_one_iff_integrable.1 (((LocallyMemLp.of_continuousOn continuousOn_const).add
      (.sum fun a _ => (h.isLocalH1.gradient a).sq_norm)) _ (Set.subset_univ _)
      (isCompact_closedBall _ _))
  have hmp := measurePreserving_add_right (volume : Measure R3) (step b t)
  have hem := measurableEmbedding_addRight (step b t)
  have k1 : ∫ x in tsupport η, ‖u (x + step b t) - u x‖ ^ 2 ≤ t ^ 2 * ∫ x, ‖dw b x‖ ^ 2 := by
    refine le_trans ?_ (hw.integral_sq_sub_le b t)
    rw [setIntegral_congr_fun (g := fun x => ‖w (x + step b t) - w x‖ ^ 2) hS fun x hx => by
      simp only [(hwu _ (hSB'' x hx)).1, (hwu _ (hSB x hx)).1]]
    exact setIntegral_le_integral (((hw.translate _).memLp.sub hw.memLp).integrable_norm_pow
      two_ne_zero) (ae_of_all _ fun x => sq_nonneg _)
  have k2 : ∫ x in tsupport η, (1 + ∑ a, ‖du a (x + step b t)‖ ^ 2) ≤ J := by
    rw [hJ, ← hmp.setIntegral_preimage_emb hem (fun x => 1 + ∑ a, ‖du a x‖ ^ 2)]
    refine setIntegral_mono_set ((hmp.integrableOn_comp_preimage hem).2 hW)
      (ae_of_all _ fun x => ?_) (.of_forall hSB'')
    positivity
  have k3 : 0 ≤ ∫ x in tsupport η, ‖u (x + step b t) - u x‖ ^ 2 :=
    setIntegral_nonneg hS fun x _ => sq_nonneg _
  have k4 : 0 ≤ ∫ x in tsupport η, (1 + ∑ a, ‖du a (x + step b t)‖ ^ 2) :=
    setIntegral_nonneg hS fun x _ => by positivity
  have k5 := mul_le_mul_of_nonneg_left k2 (sq_nonneg (L * t))
  rw [integral_congr_ae (g := fun x => ‖η x • (du a (x + step b t) - du a x) +
    partialDeriv a η x • (u (x + step b t) - u x)‖ ^ 2) (ae_of_all _ fun x => ?_)]
  · refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    linarith
  · by_cases hx : x ∈ tsupport η
    · simp only [(hwu _ (hSB'' x hx)).1, (hwu _ (hSB x hx)).1, (hwu _ (hSB'' x hx)).2,
        (hwu _ (hSB x hx)).2]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul,
        image_eq_zero_of_notMem_tsupport fun h5 => hx (tsupport_partialDeriv η a h5)]

end MolecularGround
