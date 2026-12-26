module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Derivatives of homogeneous functions

If `h` is smooth away from zero and homogeneous of degree `d`, up to a constant that depends on the
scale, then its derivative of order `k ≥ 1` is at most `C ‖x‖^(d - k)`
(`exists_norm_iteratedFDeriv_le`). A function that is smooth away from zero is equal, outside any
ball around zero, to a function that is smooth everywhere (`exists_smooth_extension`).
-/

open Filter Topology
open scoped ContDiff

public section

namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of `h` at `t x` in terms of the derivatives of `x ↦ h (t x)`. -/
lemma norm_iteratedFDeriv_smul_le (h : E → ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k h (t • x)‖ ≤ (t ^ k)⁻¹ * ‖iteratedFDeriv ℝ k (fun y => h (t • y)) x‖ := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))
  have hg : ∀ y, g y = t⁻¹ • y := fun y => rfl
  have h1 : (fun y => h (t • y)) ∘ g = h := by
    funext y
    simp [hg, smul_smul, ht.ne']
  have h2 := g.iteratedFDerivWithin_comp_right (𝕜 := ℝ) (fun y => h (t • y)) uniqueDiffOn_univ
    (x := t • x) (by simp) k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, h1] at h2
  rw [h2, hg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, mul_comm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun y => ?_) k
  change ‖t⁻¹ • y‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- The derivatives of a homogeneous function. -/
lemma exists_norm_iteratedFDeriv_le [FiniteDimensional ℝ E] {h : E → ℝ}
    (hh : ContDiffOn ℝ ∞ h {0}ᶜ) {d : ℝ} {c : ℝ → ℝ}
    (hom : ∀ t > 0, ∀ x ≠ 0, h (t • x) = t ^ d * h x + c t) {k : ℕ} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ‖iteratedFDeriv ℝ k h x‖ ≤ C * ‖x‖ ^ (d - k) := by
  have ho : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have h1 : ContinuousOn (iteratedFDeriv ℝ k h) {0}ᶜ :=
    (hh.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
      ho.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen k ho hx).symm
  have hs : Metric.sphere (0 : E) 1 ⊆ {0}ᶜ := fun x hx h0 => by
    rw [Set.mem_singleton_iff.1 h0] at hx
    simp at hx
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (h1.mono hs)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have ht : 0 < ‖x‖ := norm_pos_iff.2 hx
  set e : E := ‖x‖⁻¹ • x with he
  have hes : e ∈ Metric.sphere (0 : E) 1 := by simp [he, norm_smul, ht.ne']
  have hxe : x = ‖x‖ • e := by simp [he, smul_smul, ht.ne']
  have h2 : iteratedFDeriv ℝ k (fun y => h (‖x‖ • y)) e =
      ‖x‖ ^ d • iteratedFDeriv ℝ k h e := by
    have h3 : (fun y => h (‖x‖ • y)) =ᶠ[𝓝 e] ‖x‖ ^ d • h + fun _ => c ‖x‖ := by
      filter_upwards [ho.mem_nhds (hs hes)] with y hy
      simp [hom ‖x‖ ht y hy]
    have h4 : ContDiffAt ℝ k h e :=
      (hh.contDiffAt (ho.mem_nhds (hs hes))).of_le (by exact_mod_cast le_top)
    have h5 : ContDiffAt ℝ k (‖x‖ ^ d • h) e := contDiffAt_const.smul h4
    rw [(h3.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_add_apply h5 contDiffAt_const,
      iteratedFDeriv_const_of_ne hk, Pi.zero_apply, add_zero, iteratedFDeriv_const_smul_apply h4]
  have h5 := norm_iteratedFDeriv_smul_le h ht k e
  rw [← hxe, h2, norm_smul, Real.norm_of_nonneg (by positivity)] at h5
  refine h5.trans ?_
  rw [Real.rpow_sub ht, Real.rpow_natCast]
  calc _ ≤ (‖x‖ ^ k)⁻¹ * (‖x‖ ^ d * max C 0) := by
        gcongr
        exact (hC e hes).trans (le_max_left _ _)
    _ = _ := by ring

/-- A function that is smooth away from zero agrees outside a ball with a smooth function. -/
lemma exists_smooth_extension [FiniteDimensional ℝ E] {h : E → ℝ} (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    {R : ℝ} (hR : 0 < R) : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, R < ‖x‖ → g x = h x := by
  let b : ContDiffBump (0 : E) := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨fun x => (1 - b x) * h x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = 0
    · have h1 : (fun x => (1 - b x) * h x) =ᶠ[𝓝 x] fun _ => 0 := by
        have : Metric.closedBall (0 : E) (R / 2) ∈ 𝓝 x := by
          rw [hx]
          exact Metric.closedBall_mem_nhds _ (by positivity)
        filter_upwards [this] with y hy
        rw [b.one_of_mem_closedBall hy]
        ring
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul
        (hh.contDiffAt (isOpen_compl_singleton.mem_nhds hx))
  · have h1 : b x = 0 := b.zero_of_le_dist (by simpa [b] using hx.le)
    simp [h1]

end MolecularGround
