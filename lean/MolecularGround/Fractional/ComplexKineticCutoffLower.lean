module

public import MolecularGround.Fractional.CutoffTraceValues
public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Analysis.SobolevSpace

/-!
# Recovering the kinetic trace of the original complex competitor
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround.Fractional.DensityMatrix

private theorem tendsto_cos_cut_complex {θ : ℕ → R3 → ℝ}
    (h0 : ∀ x, ∀ᶠ k in atTop, θ k x = 0)
    {F : ℕ → Lp ℂ 2 (volume : Measure R3)} {f : Lp ℂ 2 (volume : Measure R3)}
    (hF : ∀ k, F k =ᵐ[volume] fun x => Real.cos (θ k x) • f x) :
    Tendsto F atTop (𝓝 f) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (L2Limit.of_dominated (Lp.memLp f).norm
    (fun k => Lp.aestronglyMeasurable _) (fun k => (hF k).mono fun x hx => ?_) ?_).tendsto
  · rw [hx, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · filter_upwards [ae_all_iff.2 hF] with x hx
    exact tendsto_const_nhds.congr' ((h0 x).mono fun k hk => by simp [hx, hk])

/-- Regard complex Sobolev space as a real Hilbert space without changing
its vectors or taking the real part of any orbital. -/
private lemma complex_kinetic_space :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (J : V →L[ℝ] Lp ℂ 2 (volume : Measure R3)),
      (∀ y, ∃ g, HasH1Gradient (J y) g) ∧
      (∀ f g, HasH1Gradient f g → ∃ y, J y =ᵐ[volume] f) ∧
      ∀ {y f g}, HasH1Gradient f g → J y =ᵐ[volume] f →
        ‖y‖ ^ 2 = (∫ x, ‖f x‖ ^ 2) + ∫ x, ∑ a, ‖g a x‖ ^ 2 := by
  obtain ⟨V, _, _, _, J, -, hJ, hV, heq⟩ := exists_sobolevSpace ℂ
  let := InnerProductSpace.rclikeToReal ℂ V
  refine ⟨V, inferInstance, inferInstance, inferInstance, J.restrictScalars ℝ, hJ, hV, ?_⟩
  intro y f g hg hy
  have h := heq hg hg hy hy
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_sum,
    integral_ofReal, ← RCLike.ofReal_add] at h
  exact_mod_cast h

variable {N : ℝ} (Y : DensityMatrix ℂ N)

/-- A finite upper threshold on the localized kinetic trace supplies gradients
and a bound on every partial sum of weighted Sobolev norms. -/
private lemma cut_kinetic_below {θ : R3 → ℝ} {A : ℝ}
    (ha : Y.localizedKineticTrace (fun x => Real.cos (θ x)) < (A : EReal)) :
    ∃ g : ℕ → Fin 3 → R3 → ℂ,
      (∀ i, Y.occupation i ≠ 0 →
        HasH1Gradient (fun x => Real.cos (θ x) • Y.orbital i x) (g i)) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, Y.occupation i *
        ((∫ x, ‖Real.cos (θ x) • Y.orbital i x‖ ^ 2) + ∫ x, ∑ a, ‖g i a x‖ ^ 2) ≤
          N + 2 * A := by
  unfold localizedKineticTrace extendedTrace at ha
  obtain ⟨⟨U, g, hg, hs⟩, hu⟩ := iInf_lt_iff.mp ha
  have hU : U < A := EReal.coe_lt_coe_iff.mp hu
  refine ⟨g, hg, fun s => ?_⟩
  have ht := Y.trace.add (hs.mul_left 2)
  refine le_trans ?_ ((sum_le_hasSum s (fun i _ => ?_) ht).trans (by linarith))
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : Y.occupation i = 0
    · simp [hi]
    have hmass : (∫ x, ‖Real.cos (θ x) • Y.orbital i x‖ ^ 2) ≤ 1 := by
      rw [← Y.integral_norm_sq_orbital hi]
      refine integral_mono ((hg i hi).memLp.integrable_norm_pow two_ne_zero)
        ((Y.memLp i hi).integrable_norm_pow two_ne_zero) fun x => ?_
      rw [norm_smul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) _
    linarith [mul_le_mul_of_nonneg_left hmass (Y.occupation_nonneg i)]
  · have := Y.occupation_nonneg i
    positivity

/-- The kinetic lower bound holds before any global gradient for the competitor
is known. If it failed, a real threshold separating the two traces would yield
a finite gradient witness for that same complex matrix below the threshold. -/
theorem le_liminf_localizedKineticTrace {θ : ℕ → R3 → ℝ}
    (h0 : ∀ x, ∀ᶠ k in atTop, θ k x = 0) :
    extendedTrace Y.HasKineticEnergy ≤
      liminf (fun k => Y.localizedKineticTrace (fun x => Real.cos (θ k x))) atTop := by
  by_contra! h
  obtain ⟨A, ha, hb⟩ := EReal.exists_between_coe_real h
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := ha))
  choose g hg hsum using fun k => Y.cut_kinetic_below (θ := θ (φ k)) (A := A) (he k)
  obtain ⟨V, _, _, _, J, hJ, hV, hn⟩ := complex_kinetic_space
  choose! z hz using fun k i hi => hV _ _ (hg k i hi)
  choose! x hx using fun i hi => (⟨_, (Y.memLp i hi).coeFn_toLp⟩ :
    ∃ x : Lp ℂ 2 (volume : Measure R3), x =ᵐ[volume] Y.orbital i)
  have ht : ∀ i, Y.occupation i ≠ 0 →
      Tendsto (fun k => J (z k i)) atTop (𝓝 (x i)) := fun i hi =>
    tendsto_cos_cut_complex (θ := fun k => θ (φ k)) (fun t => hφ.tendsto_atTop.eventually (h0 t))
      fun k => (hz k i hi).trans ((hx i hi).mono fun t ht => by simp only [ht])
  have hbound : ∀ k (s : Finset ℕ), ∑ i ∈ s, Y.occupation i * ‖z k i‖ ^ 2 ≤ N + 2 * A := by
    intro k s
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum k s)
    by_cases hi : Y.occupation i = 0
    · simp [hi]
    · rw [hn (hg k i hi) (hz k i hi)]
  obtain ⟨y, hy, hyS⟩ := exists_limit_of_sum_le J Y.occupation_nonneg
    (u := z) ht tendsto_const_nhds hbound
  have hp : ∀ i, 0 ≤ Y.occupation i * ‖y i‖ ^ 2 :=
    fun i => mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)
  choose G hG using fun i => hJ (y i)
  have hye : ∀ i, Y.occupation i ≠ 0 → J (y i) =ᵐ[volume] Y.orbital i :=
    fun i hi => hy i hi ▸ hx i hi
  have hgrad := fun i hi => (hG i).congr_ae (hye i hi).symm
  have hval : Y.HasKineticEnergy (((∑' i, Y.occupation i * ‖y i‖ ^ 2) - N) / 2) := by
    refine ⟨G, hgrad, (((summable_of_sum_le hp hyS).hasSum.sub Y.trace).div_const 2).congr_fun
      fun i => ?_⟩
    by_cases hi : Y.occupation i = 0
    · simp [hi]
    rw [hn (hgrad i hi) (hye i hi), Y.integral_norm_sq_orbital hi]
    ring
  have hle : ((∑' i, Y.occupation i * ‖y i‖ ^ 2) - N) / 2 ≤ A := by
    linarith [Real.tsum_le_of_sum_le hp hyS]
  exact hb.not_ge ((iInf_le _ ⟨_, hval⟩).trans (EReal.coe_le_coe_iff.mpr hle))

end MolecularGround.Fractional.DensityMatrix
