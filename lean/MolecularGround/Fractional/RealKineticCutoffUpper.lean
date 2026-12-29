module

public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Fractional.CutoffComparison

/-!
# Upper bound for the real kinetic trace under localization

The gradient square estimate costs at most B/2 per unit of mass. The upper
bound needs only B tending to zero, with no exhaustion hypothesis.
-/

open MeasureTheory Filter Topology

public section

namespace MolecularGround.Fractional.DensityMatrix

variable {N T : ℝ} {X : DensityMatrix ℝ N}

/-- Keep the original occupations. The cut orbitals need not be orthogonal. -/
lemma exists_cut_kinetic_le (hT : X.HasKineticEnergy T)
    {θ : R3 → ℝ} {B : ℝ} (h : IsCosCutoff θ B) :
    ∃ (g : ℕ → Fin 3 → R3 → ℝ) (U : ℝ),
      (∀ i, X.occupation i ≠ 0 →
        HasH1Gradient (fun x => Real.cos (θ x) * X.orbital i x) (g i)) ∧
      HasSum (fun i => X.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) U ∧
      U ≤ T + N * (B / 2) := by
  obtain ⟨g, hg, hs⟩ := hT
  let G := fun i => cutGradient θ (X.orbital i) (g i)
  have hG : ∀ i, X.occupation i ≠ 0 →
      HasH1Gradient (fun x => Real.cos (θ x) * X.orbital i x) (G i) := by
    intro i hi
    have hw : HasWeakGradientOn Set.univ (X.orbital i) (g i) :=
      fun η hη _ => (hg i hi).weak η hη
    exact hw.hasH1Gradient_smul (.of_memLp (hg i hi).memLp)
      (fun a => .of_memLp ((hg i hi).memLp_gradient a)) h.isTest (Set.subset_univ _)
  simp only [Real.norm_eq_abs, sq_abs] at hs ⊢
  let K := fun i => X.occupation i * (1 / 2 * ∫ x, ∑ a, G i a x ^ 2)
  have hle : ∀ i, K i ≤ X.occupation i * (1 / 2 * ∫ x, ∑ a, g i a x ^ 2) +
      X.occupation i * (B / 2) := by
    intro i
    by_cases hi : X.occupation i = 0
    · simp [K, hi]
    have h1 : Integrable (fun x => ∑ a, g i a x ^ 2) volume :=
      integrable_finsetSum _ fun a _ => ((hg i hi).memLp_gradient a).integrable_sq
    have h2 := (X.memLp i hi).integrable_sq.const_mul B
    have h3 := integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      (h1.add h2) (ae_of_all _ (h.sum_sq_le (f := X.orbital i) (g := g i)))
    have h4 := X.orthonormal i i hi hi
    simp only [Real.inner_apply, ite_true, ← sq] at h4
    rw [integral_add' h1 h2, integral_const_mul, h4] at h3
    unfold K G
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (X.occupation_nonneg i)
  have h0 : ∀ i, 0 ≤ K i := fun i => mul_nonneg (X.occupation_nonneg i)
    (mul_nonneg (by norm_num) (integral_nonneg fun x => by positivity))
  have ht := hs.add (X.trace.mul_right (B / 2))
  have hk := (ht.summable.of_nonneg_of_le h0 hle).hasSum
  exact ⟨G, _, hG, hk, hasSum_le hle hk ht⟩

/-- The kinetic upper bound in the common-density comparison. -/
theorem limsup_localizedKineticTrace_le (hT : X.HasKineticEnergy T)
    {θ : ℕ → R3 → ℝ} {B : ℕ → ℝ} (h : ∀ k, IsCosCutoff (θ k) (B k))
    (hB : Tendsto B atTop (𝓝 0)) :
    limsup (fun k => X.localizedKineticTrace (fun x => Real.cos (θ k x))) atTop ≤
      (T : EReal) := by
  have hl : Tendsto (fun k => T + N * (B k / 2)) atTop (𝓝 T) := by
    simpa using ((hB.div_const 2).const_mul N).const_add T
  refine le_trans (limsup_le_limsup ?_) (EReal.tendsto_coe.mpr hl).limsup_eq.le
  refine .of_forall fun k => ?_
  obtain ⟨g, U, hg, hs, hu⟩ := exists_cut_kinetic_le hT (h k)
  exact (iInf_le _ ⟨U, g, hg, hs⟩).trans (EReal.coe_le_coe_iff.mpr hu)

end MolecularGround.Fractional.DensityMatrix
