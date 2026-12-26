module

public import MolecularGround.Analysis.LocalH1

/-!
# The bilinear form of a potential

`formDensity v ε a ∇a b ∇b` is the density of the form `½ ∫ ∇a·∇b + ∫ (v - ε) a b`. Let `a` and `b`
be locally bounded and locally in `H¹`, one of them with compact support. Then the density is
integrable for every locally integrable `v` (`integral_formDensity`). The integrals against `v`
converge along bounded functions with supports in one compact set
(`tendsto_integral_mul_of_bounded`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace MolecularGround

variable {v : R3 → ℝ}

/-- A bounded function with compact support times a locally integrable function. -/
lemma integrable_mul_of_bounded (hv : LocallyIntegrable v volume) {a : R3 → ℝ}
    (ha : MemLp a ∞ volume) (hc : HasCompactSupport a) : Integrable fun x => v x * a x := by
  have h1 : (fun x => v x * a x) = (tsupport a).indicator fun x => v x * a x := by
    ext x
    by_cases hx : x ∈ tsupport a
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [h1, integrable_indicator_iff (isClosed_tsupport a).measurableSet]
  exact (memLp_one_iff_integrable.1 (MemLp.mul (p := ∞) (q := 1) (ha.restrict _)
    (memLp_one_iff_integrable.2 (hv.integrableOn_isCompact hc.isCompact)))).congr
      (ae_of_all _ fun x => mul_comm _ _)

/-- The density of the form `½ ∫ ∇a·∇b + ∫ (v - ε) a b`. -/
@[expose] noncomputable def formDensity (v : R3 → ℝ) (ε : ℝ) (a : R3 → ℝ) (da : Fin 3 → R3 → ℝ)
    (b : R3 → ℝ) (db : Fin 3 → R3 → ℝ) (x : R3) : ℝ :=
  1 / 2 * ∑ k, da k x * db k x + (v x - ε) * (a x * b x)

/-- Integrals against `v` converge along bounded functions with supports in one compact set. -/
lemma tendsto_integral_mul_of_bounded (hv : LocallyIntegrable v volume) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {K : Set R3} (hK : IsCompact K) {w : ι → R3 → ℝ} {w₀ : R3 → ℝ} {C : ℝ}
    (hm : ∀ i, Continuous (w i)) (hC : ∀ i x, |w i x| ≤ C) (h0 : ∀ i, ∀ x ∉ K, w i x = 0)
    (h : ∀ᵐ x, Tendsto (fun i => w i x) l (𝓝 (w₀ x))) :
    Tendsto (fun i => ∫ x, v x * w i x) l (𝓝 (∫ x, v x * w₀ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun x => ‖v x‖ * C)
    (.of_forall fun i => hv.aestronglyMeasurable.mul (hm i).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ fun x => ?_)
    ((integrable_indicator_iff hK.measurableSet).2
      ((hv.integrableOn_isCompact hK).norm.mul_const C))
    (h.mono fun x hx => hx.const_mul _)
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC i x) (norm_nonneg _)
  · simp [hx, h0 i x hx]

variable {a b : R3 → ℝ} {da db : Fin 3 → R3 → ℝ}

lemma integral_formDensity (hv : LocallyIntegrable v volume) (ε : ℝ)
    (ha : IsLocalH1 Set.univ a da) (hc : HasCompactSupport a) (hb : IsLocalH1 Set.univ b db) :
    Integrable (formDensity v ε a da b db) ∧
      ∫ x, formDensity v ε a da b db x = 1 / 2 * (∫ x, ∑ k, da k x * db k x) +
        (∫ x, v x * (a x * b x)) - ε * ∫ x, a x * b x := by
  have hm := (ha.mul isOpen_univ hb).memLp_top hc.mul_right
  have i1 := integrable_mul_of_bounded hv hm hc.mul_right
  have i2 : Integrable fun x => a x * b x := by
    simpa using integrable_mul_of_bounded (v := fun _ => 1) (locallyIntegrable_const 1) hm
      hc.mul_right
  have i3 : ∀ k, Integrable fun x => da k x * db k x := fun k => by
    obtain ⟨ζ, z1, -, -, V, z3, z4, z5⟩ :=
      exists_cutoff_eq_one isOpen_univ hc.isCompact (Set.subset_univ _)
    have h1 := (ha.hasH1Gradient hc).memLp_gradient k
    have h2 := (hb.gradient k).memLp_smul z1.smooth.continuous z1.compact (Set.subset_univ _)
    refine (h1.integrable_mul h2).congr ((ha.gradient_eq_zero k).mono fun x hx => ?_)
    by_cases hx' : x ∈ tsupport a
    · simp [z5 x (z4 hx')]
    · simp [hx hx']
  have i4 : Integrable fun x => ∑ k, da k x * db k x := integrable_finsetSum _ fun k _ => i3 k
  have i5 : Integrable fun x => (v x - ε) * (a x * b x) := by
    simp only [sub_mul]
    exact i1.sub (i2.const_mul ε)
  refine ⟨(i4.const_mul _).add i5, ?_⟩
  simp only [formDensity]
  rw [integral_add (i4.const_mul _) i5, integral_const_mul]
  simp only [sub_mul]
  rw [integral_sub i1 (i2.const_mul ε), integral_const_mul]
  ring

/-- The form of a sum `a + s b`. -/
lemma integral_formDensity_add (hv : LocallyIntegrable v volume) (ε : ℝ)
    (ha : IsLocalH1 Set.univ a da) (hca : HasCompactSupport a) (hb : IsLocalH1 Set.univ b db)
    (hcb : HasCompactSupport b) (s : ℝ) :
    ∫ x, formDensity v ε (fun x => a x + s • b x) (fun i x => da i x + s • db i x)
      (fun x => a x + s • b x) (fun i x => da i x + s • db i x) x =
    (∫ x, formDensity v ε a da a da x) + 2 * s * (∫ x, formDensity v ε b db a da x) +
      s ^ 2 * ∫ x, formDensity v ε b db b db x := by
  have i1 := (integral_formDensity hv ε ha hca ha).1
  have i2 := (integral_formDensity hv ε hb hcb ha).1.const_mul (2 * s)
  have i3 := integral_add (i1.add i2) ((integral_formDensity hv ε hb hcb hb).1.const_mul (s ^ 2))
  simp only [Pi.add_apply] at i3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← i3]
  congr 1
  ext x
  simp only [formDensity, Fin.sum_univ_three, smul_eq_mul]
  ring

end MolecularGround
