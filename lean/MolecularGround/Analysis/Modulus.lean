module

public import MolecularGround.Analysis.ChainRule

/-!
# The length of a function in `H¹`

If `f` is in `H¹` with the weak gradient `g`, then `|f|` is in `H¹` with the weak gradient
`⟪f, gᵢ⟫ / |f|`, which is zero where `f` is zero (`HasH1Gradient.norm`). So the gradient of `|f|`
is at most as long as `g`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]

omit [DecidableEq ι] in
/-- Integrals against the distance to the limit tend to zero. -/
lemma tendsto_integral_mul_norm_sub {f : EuclideanSpace ℝ ι → F}
    {K : Set (EuclideanSpace ℝ ι)} {u : ℕ → EuclideanSpace ℝ ι → F} (h : L2Limit K u f)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : MemLp a 2 volume) :
    (∀ k, Integrable fun x => a x * ‖u k x - f x‖) ∧
      Tendsto (fun k => ∫ x, a x * ‖u k x - f x‖) atTop (𝓝 0) := by
  have h1 : L2Limit Set.univ (fun k x => ‖u k x - f x‖) fun _ => (0 : ℝ) :=
    ⟨fun k => ((h.memLp k).sub h.memLp_limit).norm, MemLp.zero, by
      refine h.tendsto.congr fun k => ?_
      rw [← eLpNorm_norm _ ((h.memLp k).sub h.memLp_limit).aestronglyMeasurable]
      congr 1
      ext x
      simp, fun _ x hx => absurd (Set.mem_univ x) hx,
      ae_of_all _ fun x hx => absurd (Set.mem_univ x) hx⟩
  refine ⟨fun k => L2Limit.integrable_smul ha (h1.memLp k), ?_⟩
  simpa using h1.tendsto_integral_smul ha

section Pointwise

/-- The smooth length `√(ε² + |a|²)`. -/
private noncomputable def softAbs (ε : ℝ) (a : F) : ℝ := √(ε ^ 2 + ‖a‖ ^ 2)

variable {ε : ℝ} (a b p q : F)

private lemma le_softAbs : ε ≤ softAbs ε a := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖a‖])

private lemma norm_le_softAbs : ‖a‖ ≤ softAbs ε a :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

variable (hε : 0 < ε)

include hε

private lemma softAbs_pos : 0 < softAbs ε a := hε.trans_le (le_softAbs a)

variable [InnerProductSpace ℝ F]

omit hε in
private lemma abs_inner_div_le : |⟪a, p⟫_ℝ / softAbs ε a| ≤ ‖p‖ := by
  rw [abs_div, abs_of_nonneg (show 0 ≤ softAbs ε a from Real.sqrt_nonneg _)]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (norm_nonneg _) ?_
  rw [mul_comm]
  exact (abs_real_inner_le_norm a p).trans
    (mul_le_mul_of_nonneg_right (norm_le_softAbs a) (norm_nonneg _))

private lemma contDiff_softAbs : ContDiff ℝ ∞ (softAbs ε : F → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

private lemma fderiv_softAbs : fderiv ℝ (softAbs ε : F → ℝ) a p = ⟪a, p⟫_ℝ / softAbs ε a := by
  have h1 := (((hasStrictFDerivAt_norm_sq a).hasFDerivAt).const_add (ε ^ 2)).sqrt (by positivity)
  have h2 := softAbs_pos a hε
  unfold softAbs at *
  rw [h1.fderiv]
  simp
  field_simp

end Pointwise

variable [InnerProductSpace ℝ F] [CompleteSpace F] {f : EuclideanSpace ℝ ι → F}
  {g : ι → EuclideanSpace ℝ ι → F}

/-- **The length of a function in `H¹`.** -/
theorem HasH1Gradient.norm (h : HasH1Gradient f g) :
    HasH1Gradient (fun x => ‖f x‖) fun i x => ‖f x‖⁻¹ * ⟪f x, g i x⟫_ℝ := by
  have hle : ∀ i x, |‖f x‖⁻¹ * ⟪f x, g i x⟫_ℝ| ≤ ‖g i x‖ := fun i x => by
    rw [abs_mul, abs_inv, abs_norm]
    refine inv_mul_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
  have hm := h.memLp.aestronglyMeasurable
  have hmi := fun i => (h.memLp_gradient i).aestronglyMeasurable
  refine ⟨h.memLp.norm, fun i => (h.memLp_gradient i).mono
    ((hm.norm.aemeasurable.inv.aestronglyMeasurable).mul (hm.inner (hmi i)))
    (ae_of_all _ (hle i)), fun η hη i => ?_⟩
  -- the limit of small `ε`
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : ∀ x, Tendsto (fun k => softAbs (ε k) (f x)) atTop (𝓝 ‖f x‖) := fun x => by
    have h1 : Continuous fun e : ℝ => softAbs e (f x) := by
      unfold softAbs
      fun_prop
    have h2 := (h1.tendsto 0).comp hε0
    simpa [softAbs, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2
  have hc := fun k => (contDiff_softAbs (F := F) (hε k)).continuous
  have hη1 := hη.partialDeriv i
  have l1 : Tendsto (fun k => ∫ x, partialDeriv i η x • softAbs (ε k) (f x)) atTop
      (𝓝 (∫ x, partialDeriv i η x • ‖f x‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |partialDeriv i η x| * 1 + |partialDeriv i η x| * ‖f x‖)
      (fun k => hη1.smooth.continuous.aestronglyMeasurable.smul
        ((hc k).comp_aestronglyMeasurable hm))
      (((hη1.smooth.continuous.integrable_of_hasCompactSupport hη1.compact).abs.mul_const 1).add
        (L2Limit.integrable_smul hη1.memLp.abs h.memLp.norm)) (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (hs x).const_smul _)
    rw [norm_smul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_pos (softAbs_pos _ (hε k))]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (f x), hε k, hε1 k]
  have l2 : Tendsto (fun k => ∫ x, η x • (⟪f x, g i x⟫_ℝ / softAbs (ε k) (f x))) atTop
      (𝓝 (∫ x, η x • (‖f x‖⁻¹ * ⟪f x, g i x⟫_ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |η x| * ‖g i x‖)
      (fun k => hη.smooth.continuous.aestronglyMeasurable.smul ((hm.inner (hmi i)).div₀
        ((hc k).comp_aestronglyMeasurable hm)))
      (L2Limit.integrable_smul hη.memLp.abs (h.memLp_gradient i).norm)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => Tendsto.const_smul ?_ _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (abs_inner_div_le _ _) (abs_nonneg _)
    · rcases eq_or_ne (f x) 0 with h0 | h0
      · simp [h0]
      · rw [mul_comm]
        exact ((hs x).inv₀ (norm_ne_zero_iff.2 h0)).const_mul _
  refine tendsto_nhds_unique l1 (l2.neg.congr fun k => ?_)
  simp only [← fderiv_softAbs _ _ (hε k)]
  refine (h.weak_comp (contDiff_softAbs (hε k)) (C := 1) (fun y => ?_) η hη i).symm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [fderiv_softAbs _ _ (hε k), one_mul]
  exact abs_inner_div_le _ _

end MolecularGround
