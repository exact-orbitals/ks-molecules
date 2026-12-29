module

public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Fractional.CutoffComparison

/-!
# Lower limit of localized real form traces

A strict gap admits a real threshold, even for an infinite uncut trace.
Along a subsequence below it the weighted shifted form norms are bounded.
Their weak limit gives a finite witness below the same threshold.
-/

open MeasureTheory Filter Topology UniformSpace

public section

namespace MolecularGround.Fractional.DensityMatrix

variable {N : ℝ} (X : DensityMatrix ℝ N)

/-- With a nonnegative shift the cut mass costs at most the shift times the full trace. -/
private noncomputable def shiftedForm (w : R3 → ℝ) (hw : InClosableClass ℝ w) :
    SemiboundedForm where
  v := w
  locallyIntegrable := hw.locallyIntegrable
  shift := |Classical.choose hw.bddBelow| + 1
  lower f hf := by
    refine le_trans ?_ (Classical.choose_spec hw.bddBelow f hf)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Classical.choose hw.bddBelow)])
      (integral_nonneg fun x => sq_nonneg _)

private lemma orbital_norm_sq {i : ℕ} (hi : X.occupation i ≠ 0) :
    ∫ x, ‖X.orbital i x‖ ^ 2 = 1 := by
  simpa only [Real.norm_eq_abs, sq_abs, Real.inner_apply, ite_true, ← sq] using
    X.orthonormal i i hi hi

private lemma cut_vectors_below (d : SemiboundedForm) (hd : 0 ≤ d.shift)
    {θ : R3 → ℝ} (ht : IsTest (fun x => Real.cos (θ x))) {A : ℝ}
    (ha : X.localizedFormTrace d.v (fun x => Real.cos (θ x)) < (A : EReal)) :
    ∃ z : ℕ → Completion d.Test,
      (∀ i, X.occupation i ≠ 0 →
        d.formEmbed (z i) =ᵐ[volume] fun x => Real.cos (θ x) * X.orbital i x) ∧
      ∀ s : Finset ℕ, ∑ i ∈ s, X.occupation i * ‖z i‖ ^ 2 ≤ A + d.shift * N := by
  unfold localizedFormTrace extendedTrace at ha
  obtain ⟨⟨E, e, he, hs⟩, hE⟩ := iInf_lt_iff.mp ha
  have hEA : E < A := EReal.coe_lt_coe_iff.mp hE
  have hf : ∀ i, X.occupation i ≠ 0 →
      MemLp (fun x => Real.cos (θ x) * X.orbital i x) 2 volume := fun i hi =>
    (LocallyMemLp.of_memLp (X.memLp i hi) (Ω := Set.univ)).memLp_smul
      ht.smooth.continuous ht.compact (Set.subset_univ _)
  choose! z hz hv using fun i hi => d.domain_of_closureValue (hf i hi) (he i hi)
  refine ⟨z, fun i hi => by rw [hz i hi]; exact (hf i hi).coeFn_toLp, fun s => ?_⟩
  have hle : ∀ i, X.occupation i * ‖z i‖ ^ 2 ≤
      X.occupation i * e i + d.shift * X.occupation i := by
    intro i
    by_cases hi : X.occupation i = 0
    · simp [hi]
    have hnorm : ‖(hf i hi).toLp _‖ ^ 2 ≤ 1 := by
      rw [← integral_norm_sq_eq_norm_toLp, ← X.orbital_norm_sq hi]
      refine integral_mono ((hf i hi).integrable_norm_pow two_ne_zero)
        ((X.memLp i hi).integrable_norm_pow two_ne_zero) fun x => ?_
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) _
    rw [mul_comm d.shift, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (X.occupation_nonneg i)
    linarith [hv i hi, mul_le_mul_of_nonneg_left hnorm hd]
  refine (Finset.sum_le_sum fun i _ => hle i).trans ?_
  exact (sum_le_hasSum s (fun i _ =>
    (mul_nonneg (X.occupation_nonneg i) (sq_nonneg _)).trans (hle i))
    (hs.add (X.trace.mul_left d.shift))).trans (by linarith)

/-- Lower semicontinuity with the original occupations, including infinite energy. -/
theorem le_liminf_localizedFormTrace {w : R3 → ℝ} (hw : InClosableClass ℝ w)
    {θ : ℕ → R3 → ℝ} (hθ : ∀ k, IsTest (fun x => Real.cos (θ k x)))
    (h0 : ∀ x, ∀ᶠ k in atTop, θ k x = 0) :
    extendedTrace (X.HasEnergy w) ≤
      liminf (fun k => X.localizedFormTrace w (fun x => Real.cos (θ k x))) atTop := by
  by_contra! h
  obtain ⟨A, ha, hb⟩ := EReal.exists_between_coe_real h
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := ha))
  let d := shiftedForm w hw
  have hd : 0 ≤ d.shift := add_nonneg (abs_nonneg _) zero_le_one
  choose z hz hsum using fun k => X.cut_vectors_below d hd (hθ (φ k)) (A := A) (he k)
  choose! x hx using fun i hi => (⟨_, (X.memLp i hi).coeFn_toLp⟩ :
    ∃ x : Lp ℝ 2 (volume : Measure R3), x =ᵐ[volume] X.orbital i)
  have ht : ∀ i, X.occupation i ≠ 0 →
      Tendsto (fun k => d.formEmbed (z k i)) atTop (𝓝 (x i)) := fun i hi =>
    tendsto_cut (θ := fun k => θ (φ k)) (fun t => hφ.tendsto_atTop.eventually (h0 t))
      fun k => (hz k i hi).trans ((hx i hi).mono fun t ht => by simp only [ht])
  obtain ⟨y, hy, hyS⟩ := exists_limit_of_sum_le d.formEmbed X.occupation_nonneg
    (u := z) ht tendsto_const_nhds hsum
  have hn : ∀ i, 0 ≤ X.occupation i * ‖y i‖ ^ 2 :=
    fun i => mul_nonneg (X.occupation_nonneg i) (sq_nonneg _)
  have hs := (summable_of_sum_le hn hyS).hasSum.sub (X.trace.mul_left d.shift)
  have hval : X.HasEnergy w ((∑' i, X.occupation i * ‖y i‖ ^ 2) - d.shift * N) := by
    refine ⟨fun i => ‖y i‖ ^ 2 - d.shift, fun i hi => ?_, hs.congr_fun fun i => by ring⟩
    have h1 := d.closureValue_of_domain (X.memLp i hi) (y := y i)
      ((hy i hi).trans (Lp.ext ((hx i hi).trans (X.memLp i hi).coeFn_toLp.symm)))
    rw [← integral_norm_sq_eq_norm_toLp, X.orbital_norm_sq hi, mul_one] at h1
    exact h1
  exact hb.not_ge ((iInf_le _ ⟨_, hval⟩).trans (EReal.coe_le_coe_iff.mpr
    (sub_le_iff_le_add.mpr (Real.tsum_le_of_sum_le hn hyS))))

end MolecularGround.Fractional.DensityMatrix
