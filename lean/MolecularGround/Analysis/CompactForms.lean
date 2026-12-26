module

public import MolecularGround.Analysis.HardyBounded
public import MolecularGround.Analysis.RealFormSpace

/-!
# The closed form on functions with compact support

A bounded function in `H¹` with compact support is in the domain of the closed form of every locally
integrable potential `v`, with the value `½ ∫ |∇f|² + ∫ v f²` (`IsLocalH1.hasClosedFormValue`). The
averages of `f` over small balls have the bounds of `f`, so the integrals against `v` converge.
In the completed form space the inner product of two such functions is the integral of
`formDensity` (`RealFormData.inner_of_compact`).
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ContDiff InnerProductSpace ENNReal

public section

namespace MolecularGround

variable {v a b : R3 → ℝ} {da db : Fin 3 → R3 → ℝ}

/-- **The value of the closed form** at a bounded function in `H¹` with compact support. -/
theorem IsLocalH1.hasClosedFormValue (ha : IsLocalH1 Set.univ a da)
    (hv : LocallyIntegrable v volume) (hc : HasCompactSupport a) :
    HasClosedFormValue v a (1 / 2 * (∫ x, ∑ i, da i x ^ 2) + ∫ x, v x * a x ^ 2) := by
  have hH := ha.hasH1Gradient hc
  obtain ⟨u, hu, h0, h1, -, hM, -, hae⟩ := hH.exists_smoothing
  obtain ⟨M, hM0, hM1⟩ := exists_norm_le_of_memLp_top (ha.memLp_top hc)
  replace hM := hM M hM1
  have hK : IsCompact (Metric.cthickening 1 (tsupport a)) := hc.isCompact.cthickening
  have hT : ∀ k, IsTest (u k) := fun k => ⟨hu k, .intro hK (h0.eq_zero k)⟩
  have e : ∀ {f : R3 → ℝ}, IsTest f → potentialForm v f =
      1 / 2 * (∑ i, ∫ x, ‖partialDeriv i f x‖ ^ 2) + ∫ x, v x * f x ^ 2 := fun hf => by
    rw [potentialForm, integral_finsetSum _ fun i _ => hf.integrable_partialDeriv_sq i]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨u, ⟨hT, ?_⟩, h0.tendsto, ?_⟩
  · have l1 := tendsto_finsetSum Finset.univ fun i _ =>
      TendstoL2.tendsto_integral_sub_sq (h1 i).memLp (h1 i).tendsto
    have l2 := tendsto_integral_mul_of_bounded hv hK (l := atTop)
      (w := fun (p : ℕ × ℕ) x => (u p.1 x - u p.2 x) ^ 2) (w₀ := fun _ => 0) (C := (2 * M) ^ 2)
      (fun p => ((hu p.1).continuous.sub (hu p.2).continuous).pow 2) (fun p x => ?_)
      (fun p x hx => by simp [h0.eq_zero _ x hx]) (hae.mono fun x hx => ?_)
    · refine ((l1.const_mul (1 / 2)).add l2).congr' (.of_forall fun p => ?_) |>.trans_eq (by simp)
      rw [e (isTest_sub (hT p.1) (hT p.2))]
      simp only [partialDeriv_sub (hT p.1) (hT p.2), Pi.sub_apply]
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [(abs_le.1 (hM p.1 x)).1, (abs_le.1 (hM p.2 x)).2])
        (by linarith [(abs_le.1 (hM p.1 x)).2, (abs_le.1 (hM p.2 x)).1])
    · have h2 := ((hx.comp tendsto_fst).sub (hx.comp tendsto_snd)).pow 2
      rw [prod_atTop_atTop_eq] at h2
      simpa using h2
  · have l1 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).tendsto_integral_sq
    have l2 := tendsto_integral_mul_of_bounded hv hK (l := atTop) (w := fun k x => u k x ^ 2)
      (w₀ := fun x => a x ^ 2) (C := M ^ 2) (fun k => (hu k).continuous.pow 2) (fun k x => ?_)
      (fun k x hx => by simp [h0.eq_zero _ x hx]) (hae.mono fun x hx => hx.pow 2)
    · rw [integral_finsetSum _ fun i _ => (hH.memLp_gradient i).integrable_sq]
      simpa only [e (hT _), Real.norm_eq_abs, sq_abs] using (l1.const_mul (1 / 2)).add l2
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (abs_le.1 (hM k x)).1 (abs_le.1 (hM k x)).2

/-- **The inner product** of two functions with compact support in the completed form space. -/
lemma RealFormData.inner_of_compact (d : RealFormData) (ha : IsLocalH1 Set.univ a da)
    (hb : IsLocalH1 Set.univ b db) (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {y z : Completion d.Test} (hy : d.formEmbed y = (ha.hasH1Gradient hca).memLp.toLp a)
    (hz : d.formEmbed z = (hb.hasH1Gradient hcb).memLp.toLp b) :
    ⟪y, z⟫_ℝ = ∫ x, formDensity d.v (-d.shift) a da b db x := by
  have h : ∀ {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ} (hf : IsLocalH1 Set.univ f df)
      (hc : HasCompactSupport f) {w : Completion d.Test},
      d.formEmbed w = (hf.hasH1Gradient hc).memLp.toLp f →
      ‖w‖ ^ 2 = ∫ x, formDensity d.v (-d.shift) f df f df x := fun hf hc _ hw => by
    rw [d.norm_sq_of_closureValue _ (hf.hasClosedFormValue d.locallyIntegrable hc) hw,
      (integral_formDensity d.locallyIntegrable _ hf hc hf).2]
    simp only [← sq]
    ring
  have h1 := h (ha.add hb) (hca.add hcb) (w := y + z) (by
    rw [map_add, hy, hz]
    exact (MemLp.toLp_add _ _).symm)
  have h2 := integral_formDensity_add d.locallyIntegrable (-d.shift) hb hcb ha hca 1
  simp only [one_smul, mul_one, one_pow, one_mul, add_comm (b _), add_comm (db _ _)] at h2
  rw [h2, ← h ha hca hy, ← h hb hcb hz, norm_add_sq_real] at h1
  linarith

end MolecularGround
