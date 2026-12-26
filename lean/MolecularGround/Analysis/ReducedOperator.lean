module

public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Statements.Shared

/-!
# Below the threshold the inverse of `h - L` is missing only on the kernel

Let `B = (h + c)⁻¹`, `L < 0` and `κ = c + L`. For `v` in `L²` the function `u = B v` satisfies
`(h - L) u = v - κ B v`. By the estimate outside a ball and local compactness, a bounded sequence
with `v - κ B v → 0` has a convergent subsequence (`IsShiftedInverse.exists_tendsto`). For a
symmetric operator this gives a bounded inverse off the kernel (`exists_inverse_off_kernel`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- A symmetric operator `A` for which `A v → 0` along a bounded sequence gives a convergent
subsequence has a bounded inverse on the complement of its kernel. -/
theorem exists_inverse_off_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsSymmetric)
    (hc : ∀ v : ℕ → H, (∀ k, ‖v k‖ ≤ 1) → Tendsto (fun k => A (v k)) atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 w)) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ f ∈ A.kerᗮ, ∃ v ∈ A.kerᗮ, A v = f ∧ ‖v‖ ≤ m * ‖f‖ := by
  have hK : IsClosed (A.kerᗮ : Set H) := Submodule.isClosed_orthogonal _
  have h1 : ∃ m : ℕ, ∀ v ∈ A.kerᗮ, ‖v‖ ≤ m * ‖A v‖ := by
    by_contra! h
    choose v hv hv' using h
    have h0 : ∀ k, 0 < ‖v k‖ := fun k => (by positivity : 0 ≤ k * ‖A (v k)‖).trans_lt (hv' k)
    set w : ℕ → H := fun k => ((‖v k‖⁻¹ : ℝ) : ℂ) • v k
    have hw : ∀ k, ‖w k‖ = 1 := fun k => by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (h0 k).ne']
    have h2 : Tendsto (fun k => A (w k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_inv_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ (h0 k),
        ← div_eq_mul_inv, le_div_iff₀ hk', mul_comm]
      exact (hv' k).le
    obtain ⟨φ, x, hφ, hx⟩ := hc w (fun k => (hw k).le) h2
    have h3 : ‖x‖ = 1 := tendsto_nhds_unique hx.norm (by simp [hw])
    have h4 : x ∈ A.kerᗮ := hK.mem_of_tendsto hx (Eventually.of_forall fun k =>
      Submodule.smul_mem _ _ (hv _))
    have h5 : x ∈ A.ker := tendsto_nhds_unique ((A.continuous.tendsto x).comp hx)
      (h2.comp hφ.tendsto_atTop)
    rw [inner_self_eq_zero.1 (h4 x h5), norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m, hm⟩ := h1
  set T : A.kerᗮ →L[ℂ] H := A ∘L A.kerᗮ.subtypeL
  have h2 : IsClosed (T.range : Set H) := by
    have h3 : AntilipschitzWith m T := T.antilipschitz_of_bound fun v => by
      rw [NNReal.coe_natCast]
      exact hm v v.2
    exact h3.isClosed_range T.uniformContinuous
  have h3 : T.rangeᗮ ≤ A.ker := fun x hx => by
    refine ext_inner_right ℂ fun y => ?_
    obtain ⟨y₁, h4, y₂, h5, rfl⟩ := A.ker.exists_add_mem_mem_orthogonal y
    have h6 : A y₁ = 0 := h4
    rw [ContinuousLinearMap.coe_coe, hA.apply_clm, map_add, h6, zero_add, inner_zero_left,
      ← inner_conj_symm, hx (A y₂) ⟨⟨y₂, h5⟩, rfl⟩, map_zero]
  refine ⟨m, m.cast_nonneg, fun f hf => ?_⟩
  have h4 : f ∈ T.range := by
    have h5 := Submodule.orthogonal_le h3 hf
    rwa [Submodule.orthogonal_orthogonal_eq_closure, h2.submodule_topologicalClosure_eq] at h5
  obtain ⟨v, rfl⟩ := h4
  exact ⟨v, v.2, rfl, hm v v.2⟩

lemma sq_norm_Lp (v : Lp ℂ 2 (volume : Measure R3)) : ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm_sq (Lp.memLp v)]

variable {mol : Molecule} {c L : ℝ}
  {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3)}

/-- `B v` is in `H²`, and `(h - L) B v = v - (c + L) B v`. -/
lemma IsShiftedInverse.exists_hasH2Laplacian (hB : IsShiftedInverse mol c B)
    (v : Lp ℂ 2 (volume : Measure R3)) : ∃ g l, HasH2Laplacian (B v) g l ∧
      ∀ L y, mol.residual L (B v) l y = v y - (c + L) • B v y := by
  obtain ⟨g, hg⟩ := hB.exists_isFormSolution v
  refine ⟨g, _, hg.hasH2Laplacian (Lp.memLp v), fun L y => ?_⟩
  simp only [Molecule.residual]
  module

/-- `B v` is bounded in `H¹` by `(h - L) B v` and by its values on a ball. -/
lemma IsShiftedInverse.exists_bound (hB : IsShiftedInverse mol c B) (hL : L < 0) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ v, ∃ g, HasH1Gradient (B v) g ∧
      (∑ i, ∫ y, ‖g i y‖ ^ 2) + ‖B v‖ ^ 2 ≤
        C * (‖v - ((c + L : ℝ) : ℂ) • B v‖ ^ 2 + ∫ y in Metric.ball 0 R, ‖B v y‖ ^ 2) := by
  obtain ⟨C, R, hC, h⟩ := exists_exterior_estimate mol (L₀ := L) (t := 0) (by simpa using hL)
  refine ⟨C, R, hC, fun v => ?_⟩
  obtain ⟨g, l, hg, hr⟩ := hB.exists_hasH2Laplacian v
  have h0 : ∀ i (y : R3), partialDeriv i (fun _ => (1 : ℝ)) y = 0 := fun i y => by
    simp [partialDeriv]
  have h1 := h L le_rfl hg (a := fun _ => 1) ⟨contDiff_const, ⟨1, by simp⟩, ⟨0, by simp [h0]⟩⟩
    (by simp [h0])
  simp only [mulGradient, h0, one_smul, zero_smul, add_zero, hr] at h1
  refine ⟨g, hg.hasH1Gradient, ?_⟩
  rw [sq_norm_Lp, sq_norm_Lp]
  refine h1.trans_eq ?_
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub v (((c + L : ℝ) : ℂ) • B v),
    Lp.coeFn_smul ((c + L : ℝ) : ℂ) (B v)] with y h2 h3
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, Complex.coe_smul]

/-- A sequence with distances bounded by sums of a sequence that tends to zero. -/
lemma cauchySeq_of_dist_le_add {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ j k, dist (x j) (x k) ≤ b j + b k) : CauchySeq x := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually_lt_const (half_pos hε))
  exact ⟨N, fun j hj k hk => (h j k).trans_lt (by linarith [hN j hj, hN k hk])⟩

/-- A bounded sequence in `H¹` has a subsequence with small distances on a ball. -/
lemma LocalCompactness.exists_dist_ball_le (hLC : LocalCompactness)
    {f : ℕ → Lp ℂ 2 (volume : Measure R3)} {g : ℕ → Fin 3 → R3 → ℂ}
    (hf : ∀ k, HasH1Gradient (f k) (g k)) {K : ℝ}
    (hK : ∀ k, (∑ i, ∫ y, ‖g k i y‖ ^ 2) + ‖f k‖ ^ 2 ≤ K) (R : ℝ) :
    ∃ (φ : ℕ → ℕ) (e : ℕ → ℝ), StrictMono φ ∧ Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ j k, ∫ y in Metric.ball 0 R, ‖(f (φ j) - f (φ k)) y‖ ^ 2 ≤ (e j + e k) ^ 2 := by
  obtain ⟨φ, u, hφ, hu, hlim⟩ := hLC 3 (fun k => f k) g (Real.toNNReal √K) hf fun k => by
    have h0 : ∀ i, 0 ≤ ∫ y, ‖g k i y‖ ^ 2 := fun i => by positivity
    refine ⟨?_, fun i => ?_⟩
    · rw [← ENNReal.ofReal_toReal (Lp.memLp (f k)).eLpNorm_ne_top, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => h0 i)).trans (hK k)))
    · have h2 := (hf k).memLp_gradient i
      rw [← ENNReal.ofReal_toReal h2.eLpNorm_ne_top]
      refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
      rw [toReal_eLpNorm_sq h2]
      exact (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (hK k))
  have m1 := fun k => ((Lp.memLp (f (φ k))).sub hu).restrict (Metric.ball 0 R)
  refine ⟨φ, fun k => (eLpNorm (⇑(f (φ k)) - u) 2 (volume.restrict (Metric.ball 0 R))).toReal,
    hφ, ?_, fun k => ENNReal.toReal_nonneg, fun j k => ?_⟩
  · rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim R)
  rw [← toReal_eLpNorm_sq ((Lp.memLp _).restrict _),
    ← ENNReal.toReal_add (m1 j).eLpNorm_ne_top (m1 k).eLpNorm_ne_top]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨(m1 j).eLpNorm_ne_top, (m1 k).eLpNorm_ne_top⟩) ((eLpNorm_congr_ae (ae_restrict_of_ae
      ?_)).trans_le (eLpNorm_sub_le (by norm_num)))) 2
  filter_upwards [Lp.coeFn_sub (f (φ j)) (f (φ k))] with y hy
  rw [hy]
  simp

/-- **Compactness below the threshold.** If `v k` is bounded and `v k - (c + L) B v k → 0`, then a
subsequence converges. -/
theorem IsShiftedInverse.exists_tendsto (hB : IsShiftedInverse mol c B) (hL : L < 0)
    (hLC : LocalCompactness) {v : ℕ → Lp ℂ 2 (volume : Measure R3)} {M : ℝ} (hM : ∀ k, ‖v k‖ ≤ M)
    (hv : Tendsto (fun k => v k - ((c + L : ℝ) : ℂ) • B (v k)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : Lp ℂ 2 (volume : Measure R3)), StrictMono φ ∧
      Tendsto (v ∘ φ) atTop (𝓝 w) := by
  obtain ⟨C, R, hC, h⟩ := hB.exists_bound hL
  generalize ((c + L : ℝ) : ℂ) = κ at h hv ⊢
  choose g hg hgb using fun k => h (v k)
  obtain ⟨M', hM'⟩ := hv.norm.bddAbove_range
  have h0 : ∀ k, ∫ y in Metric.ball 0 R, ‖B (v k) y‖ ^ 2 ≤ (‖B‖ * M) ^ 2 := fun k => by
    refine (setIntegral_le_integral ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun y => sq_nonneg _)).trans ?_
    rw [← sq_norm_Lp]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _))) 2
  obtain ⟨φ, e, hφ, he, he0, h1⟩ := hLC.exists_dist_ball_le hg
    (K := C * (M' ^ 2 + (‖B‖ * M) ^ 2)) (fun k => (hgb k).trans (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM' ⟨k, rfl⟩) 2) (h0 k)) hC)) R
  have h3 : CauchySeq fun k => B (v (φ k)) := by
    refine cauchySeq_of_dist_le_add
      (b := fun k => √C * (‖v (φ k) - κ • B (v (φ k))‖ + e k)) ?_ fun j k => ?_
    · simpa using ((hv.norm.comp hφ.tendsto_atTop).add he).const_mul √C
    · obtain ⟨g₁, -, h4⟩ := h (v (φ j) - v (φ k))
      have h5 : ‖v (φ j) - v (φ k) - κ • B (v (φ j) - v (φ k))‖ ≤
          ‖v (φ j) - κ • B (v (φ j))‖ + ‖v (φ k) - κ • B (v (φ k))‖ := by
        rw [map_sub, smul_sub, sub_sub_sub_comm]
        exact norm_sub_le _ _
      rw [map_sub] at h4
      have h6 := h1 j k
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      rw [map_sub] at h7
      have h8 := he0 j
      have h9 := he0 k
      have h10 : 0 ≤ ∑ i, ∫ y, ‖g₁ i y‖ ^ 2 := by positivity
      rw [dist_eq_norm, ← mul_add]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hC]
      refine (le_add_of_nonneg_left h10).trans (h4.trans (mul_le_mul_of_nonneg_left ?_ hC))
      nlinarith [norm_nonneg (v (φ j) - κ • B (v (φ j))), norm_nonneg (v (φ k) - κ • B (v (φ k)))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete h3
  refine ⟨φ, 0 + κ • w, hφ, ((hv.comp hφ.tendsto_atTop).add (hw.const_smul κ)).congr fun k => ?_⟩
  simp

end MolecularGround
