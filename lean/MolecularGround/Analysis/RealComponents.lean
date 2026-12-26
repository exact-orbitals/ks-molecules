module

public import MolecularGround.Analysis.Slices
public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.Analysis.NearlyIon

/-!
# Components of a function in the electrons that stay

The component of a function `U(X, y)` along a real function `φ(y)` of the electrons that stay is
`∫ φ(y) U(X, y) dy`. For `U` and `φ` in `H²` it is in `H²`
(`Division.hasH2Laplacian_realComponent`). If `φ` solves `H_q φ = L φ`, then `-½Δ` of the component
is the component of `-½ΔU + (W(y) - L) U` (`Division.hasH2Laplacian_realComponent_residual`).
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

namespace Division

variable {n m q : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The averages against a function in `L²`. -/
lemma memLp_average_of_memLp (e : Division n m q) {ζ : Config m → ℝ} (hζ : MemLp ζ 2 volume)
    {u : Config n → F} (hu : MemLp u 2 volume) :
    (∀ᵐ y, Integrable fun X => ζ X • u (e.join X y)) ∧ MemLp (e.average ζ u) 2 volume ∧
      ∫ y, ‖e.average ζ u y‖ ^ 2 ≤ (∫ X, ‖ζ X‖ ^ 2) * ∫ x, ‖u x‖ ^ 2 := by
  have hζ2 := hζ.integrable_norm_pow two_ne_zero
  obtain ⟨h4, h5⟩ := e.integrable_join (hu.integrable_norm_pow two_ne_zero)
  have h1 : ∀ᵐ y, (Integrable fun X => ζ X • u (e.join X y)) ∧ ‖e.average ζ u y‖ ^ 2 ≤
      (∫ X, ‖ζ X‖ ^ 2) * ∫ X, ‖u (e.join X y)‖ ^ 2 := by
    filter_upwards [h4.prod_left_ae,
      (e.aestronglyMeasurable_join hu.aestronglyMeasurable).prodMk_right] with y hy hy'
    have h2 : MemLp (fun X => u (e.join X y)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hy').2 hy
    refine ⟨L2Limit.integrable_smul hζ h2, ?_⟩
    have h3 : ‖e.average ζ u y‖ ≤ ∫ X, ‖ζ X‖ * ‖u (e.join X y)‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_smul]
    have h6 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config m)))
      Real.HolderConjugate.two_two (f := fun X => ‖ζ X‖) (g := fun X => ‖u (e.join X y)‖)
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
      (by simpa using hζ.norm) (by simpa using h2.norm)
    have h7 := pow_le_pow_left₀ (norm_nonneg _) (h3.trans h6) 2
    refine h7.trans (le_of_eq ?_)
    simp only [Real.rpow_two]
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have h3 : AEStronglyMeasurable (e.average ζ u) volume :=
    ((hζ.aestronglyMeasurable.comp_fst.smul
      (e.aestronglyMeasurable_join hu.aestronglyMeasurable)).prod_swap).integral_prod_right'
  have h6 : Integrable fun y => (∫ X, ‖ζ X‖ ^ 2) * ∫ X, ‖u (e.join X y)‖ ^ 2 :=
    h4.integral_prod_right.const_mul _
  have h7 := h1.mono fun y hy => hy.2
  have h8 : Integrable fun y => ‖e.average ζ u y‖ ^ 2 :=
    h6.mono' (h3.norm.pow 2) (h7.mono fun y hy => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨h1.mono fun y hy => hy.1, (memLp_two_iff_integrable_sq_norm h3).2 h8,
    (integral_mono_ae h8 h6 h7).trans ?_⟩
  rw [integral_const_mul, h5]

/-- The averages depend continuously on the weight. -/
lemma l2Limit_average (e : Division n m q) {ζ : ℕ → Config m → ℝ} {ζ₀ : Config m → ℝ}
    (hζ : L2Limit Set.univ ζ ζ₀) {u : Config n → F} (hu : MemLp u 2 volume) :
    L2Limit Set.univ (fun k => e.average (ζ k) u) (e.average ζ₀ u) := by
  have h1 := fun k => e.memLp_average_of_memLp (hζ.memLp k) hu
  have h2 := e.memLp_average_of_memLp hζ.memLp_limit hu
  refine ⟨fun k => (h1 k).2.1, h2.2.1, ?_, fun _ _ h => (h trivial).elim,
    ae_of_all _ fun _ h => (h trivial).elim⟩
  have h3 : ∀ k, eLpNorm (e.average (ζ k) u - e.average ζ₀ u) 2 volume ≤
      ENNReal.ofReal (√((∫ X, ‖ζ k X - ζ₀ X‖ ^ 2) * ∫ x, ‖u x‖ ^ 2)) := fun k => by
    have h4 := e.memLp_average_of_memLp ((hζ.memLp k).sub hζ.memLp_limit) hu
    have h5 : e.average (ζ k) u - e.average ζ₀ u =ᵐ[volume] e.average (ζ k - ζ₀) u := by
      filter_upwards [(h1 k).1, h2.1] with y hy hy'
      simp only [Pi.sub_apply, average, sub_smul]
      rw [integral_sub hy hy']
    rw [eLpNorm_congr_ae h5, ← ENNReal.ofReal_toReal h4.2.1.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [toReal_eLpNorm_sq h4.2.1]
    exact h4.2.2
  have h6 := ((hζ.tendsto_integral_sq_sub.mul_const (∫ x, ‖u x‖ ^ 2)).sqrt)
  rw [zero_mul, Real.sqrt_zero] at h6
  have h7 := ENNReal.tendsto_ofReal h6
  rw [ENNReal.ofReal_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => zero_le) h3

/-- The component of `U(X, y)` along the function `φ(y)`. -/
def realComponent (e : Division n m q) (φ : Config q → ℝ) (U : Config n → F) (X : Config m) : F :=
  ∫ y, φ y • U (e.join X y)

/-- The electrons that stay change places with the electrons that leave. -/
def swap (e : Division n m q) : Division n q m := (Equiv.sumComm _ _).trans e

lemma swap_join (e : Division n m q) (X : Config m) (y : Config q) :
    e.swap.join y X = e.join X y := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [join, swap]

lemma realComponent_eq (e : Division n m q) (φ : Config q → ℝ) (U : Config n → F) :
    e.realComponent φ U = e.swap.average φ U := by
  funext X
  simp only [realComponent, average, swap_join]

lemma memLp_realComponent (e : Division n m q) {φ : Config q → ℝ} (hφ : MemLp φ 2 volume)
    {u : Config n → F} (hu : MemLp u 2 volume) :
    (∀ᵐ X, Integrable fun y => φ y • u (e.join X y)) ∧ MemLp (e.realComponent φ u) 2 volume ∧
      ∫ X, ‖e.realComponent φ u X‖ ^ 2 ≤ (∫ y, ‖φ y‖ ^ 2) * ∫ x, ‖u x‖ ^ 2 := by
  rw [realComponent_eq]
  simpa only [swap_join] using e.swap.memLp_average_of_memLp hφ hu

/-- **A component in `H²`.** -/
theorem hasH2Laplacian_realComponent [CompleteSpace F] (e : Division n m q) {φ lφ : Config q → ℝ}
    {dφ : Fin q × Fin 3 → Config q → ℝ} (hφ : HasH2Laplacian φ dφ lφ) {U lU : Config n → F}
    {G : Fin n × Fin 3 → Config n → F} (h : HasH2Laplacian U G lU) :
    HasH2Laplacian (e.realComponent φ U) (fun p => e.realComponent φ (G (e (.inl p.1), p.2)))
      fun X => e.realComponent φ lU X - e.realComponent lφ U X := by
  obtain ⟨ζ, d2, hζ, hl⟩ := hφ.exists_testLimit
  have h0 := h.hasH1Gradient.memLp
  have hG := h.hasH1Gradient.memLp_gradient
  have hl' : L2Limit Set.univ (fun k => Δ (ζ k)) lφ := by
    have h1 := hζ.laplacian
    refine ⟨h1.memLp, hφ.memLp_laplacian, ?_, h1.eq_zero, ae_of_all _ fun _ h => (h trivial).elim⟩
    refine h1.tendsto.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hl] with y hy
    simp only [Pi.sub_apply, hy]
  simp only [realComponent_eq]
  refine HasH2Laplacian.of_limit (fun k => e.swap.hasH2Laplacian_average_sub (hζ.isTest k) h)
    (e.swap.l2Limit_average hζ.limit h0) (fun p => e.swap.l2Limit_average hζ.limit (hG _)) ?_
  have h2 := (e.swap.l2Limit_average hζ.limit h.memLp_laplacian).add
    ((e.swap.l2Limit_average hl' h0).const_smul (-1))
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h2

/-- **The equation of a component.** Let `φ` solve `H_q φ = L φ`. Then `-½Δ` of the component of
`U` is the component of `-½ΔU + (W(y) - L) U`. -/
theorem hasH2Laplacian_realComponent_residual (e : Division n m q) {mol : Molecule} {L : ℝ}
    {φ lφ : Config q → ℝ} {dφ : Fin q × Fin 3 → Config q → ℝ} (hφ : HasH2Laplacian φ dφ lφ)
    (hφL : lφ =ᵐ[volume] fun y => 2 * ((mol.coulombEnergy y - L) * φ y)) {U lU : Config n → ℂ}
    {G : Fin n × Fin 3 → Config n → ℂ} (h : HasH2Laplacian U G lU) :
    HasH2Laplacian (e.realComponent φ U) (fun p => e.realComponent φ (G (e (.inl p.1), p.2)))
      fun X => -(2 : ℝ) • e.realComponent φ (e.residual mol L U lU) X := by
  have h1 := e.hasH2Laplacian_realComponent hφ h
  have h0 := h.hasH1Gradient.memLp
  have hφ0 := hφ.hasH1Gradient.memLp
  have h2 : (fun X => e.realComponent φ lU X - e.realComponent lφ U X) =ᵐ[volume]
      fun X => -(2 : ℝ) • e.realComponent φ (e.residual mol L U lU) X := by
    filter_upwards [(e.memLp_realComponent hφ0 h.memLp_laplacian).1,
      (e.memLp_realComponent hφ.memLp_laplacian h0).1] with X hX hX'
    simp only [realComponent]
    rw [← integral_sub hX hX', ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hφL] with y hy
    simp only [residual, e.staying_join, hy]
    module
  exact ⟨h1.hasH1Gradient, h1.memLp_laplacian.ae_eq h2, fun η hη => (h1.weak η hη).trans
    (integral_congr_ae (h2.mono fun X hX => by simp only [hX]))⟩

end Division

end MolecularGround
