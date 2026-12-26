module

public import MolecularGround.Analysis.Coulomb
public import MolecularGround.Statements.Removal

/-!
# Proof of the weighted identity

For `u = e^F v` the function `e^F (H_n - E) v` is `-½ Δu + 𝒜u + φ u` with the drift `𝒜u` of the
weight and `φ = W - E - ½ |∇F|²`. The identity is twice its inner product with `𝒜u`. The part with
`Δu` gives the Hessian and the bilaplacian of `F`, and the part with `φ` gives the force.
-/

open MeasureTheory
open scoped ContDiff Laplacian InnerProductSpace Gradient

public section

namespace MolecularGround

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : EuclideanSpace ℝ ι → ℝ}

private lemma fderiv_normSq_gradient (hF : ContDiff ℝ ∞ F) (E : ℝ) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y => -E - 1 / 2 * ∑ j, partialDeriv j F y ^ 2) x (∇ F x) =
      -∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x := by
  have hd : ∀ j, DifferentiableAt ℝ (partialDeriv j F) x := fun j =>
    (contDiff_partialDeriv hF j).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => -E - 1 / 2 * ∑ j, partialDeriv j F y ^ 2)
      (-((1 / 2 : ℝ) • ∑ j, (2 * partialDeriv j F x) • fderiv ℝ (partialDeriv j F) x)) x := by
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hd j).hasFDerivAt.pow 2)
    simpa using (h2.const_mul (1 / 2 : ℝ)).const_sub (-E)
  rw [h1.fderiv, Finset.sum_comm]
  simp only [neg_apply, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum,
    fderiv_apply_eq_sum, gradient_apply, hessian]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Algebra

/-- The weighted identity holds. -/
theorem weightedIdentity : WeightedIdentity := by
  intro mol n E F v lv dv hF h hc
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have ha : ContDiff ℝ ∞ fun x => Real.exp (F x) := Real.contDiff_exp.comp hF
  have hF1 := fun i => contDiff_partialDeriv hF i
  -- The function `u = e^F v`, its gradient and its Laplacian.
  set u : Config n → ℂ := fun x => Real.exp (F x) • v x with hu
  have huc : HasCompactSupport u := HasCompactSupport.intro hc.isCompact fun x hx => by
    simp [hu, image_eq_zero_of_notMem_tsupport hx]
  have hu2 := h.smul hc ha
  have hgrad : (fun i x => Real.exp (F x) • dv i x +
      partialDeriv i (fun x => Real.exp (F x)) x • v x) = weightedGradient F v dv := by
    ext1 i
    ext1 x
    rw [partialDeriv_exp (hFd x), weightedGradient, smul_add, smul_smul]
  rw [hgrad] at hu2
  set lu : Config n → ℂ := fun x => Real.exp (F x) • lv x +
    (2 : ℝ) • ∑ i, partialDeriv i (fun x => Real.exp (F x)) x • dv i x +
      Δ (fun x => Real.exp (F x)) x • v x with hlu
  have hdrift : weightedDrift F v dv = drift F u (weightedGradient F v dv) := by
    ext1 x
    rw [weightedDrift, drift, hu, smul_smul]
  have hu1 := hu2.hasH1Gradient
  obtain ⟨K, hK, w, -, h0, h1, -⟩ := hu1.exists_smoothing_compact huc
  have hA := (h0.drift hK hF h1).memLp_limit
  -- The parts of the potential.
  have hW : HasForce F u (weightedGradient F v dv) mol.coulombEnergy :=
    HasForce.coulombEnergy mol huc hu1 hF
  have hφs : ContDiff ℝ ∞ fun y => -E - 1 / 2 * ∑ j, partialDeriv j F y ^ 2 :=
    contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun j _ => (hF1 j).pow 2))
  have hφ := HasForce.of_contDiff huc hu1 hF hφs
  have hre : ∀ a b : ℂ, (inner ℂ a b).re = ⟪a, b⟫_ℝ := fun a b => by
    simp [Complex.inner, RCLike.inner_apply, mul_comm]
  have hsource : ∀ x, ⟪Real.exp (F x) • mol.shifted E v lv x,
      drift F u (weightedGradient F v dv) x⟫_ℝ =
      -(1 / 2) * ⟪lu x, drift F u (weightedGradient F v dv) x⟫_ℝ +
        ‖drift F u (weightedGradient F v dv) x‖ ^ 2 +
        (mol.coulombEnergy x * ⟪u x, drift F u (weightedGradient F v dv) x⟫_ℝ +
          (-E - 1 / 2 * ∑ j, partialDeriv j F x ^ 2) *
            ⟪u x, drift F u (weightedGradient F v dv) x⟫_ℝ) := by
    intro x
    have e1 : Real.exp (F x) • mol.shifted E v lv x = (-(1 / 2 : ℝ)) • lu x +
        drift F u (weightedGradient F v dv) x + (mol.coulombEnergy x • u x +
          (-E - 1 / 2 * ∑ j, partialDeriv j F x ^ 2) • u x) := by
      have e2 : ∑ i, partialDeriv i F x • weightedGradient F v dv i x =
          Real.exp (F x) • ∑ i, partialDeriv i F x • dv i x +
            (Real.exp (F x) * ∑ i, partialDeriv i F x ^ 2) • v x := by
        rw [Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weightedGradient]
        module
      have e3 : ∑ i, partialDeriv i (fun x => Real.exp (F x)) x • dv i x =
          Real.exp (F x) • ∑ i, partialDeriv i F x • dv i x := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [partialDeriv_exp (hFd x), mul_smul]
      simp only [hlu, hu, drift, e2, e3, laplacian_exp hF, Molecule.shifted]
      module
    rw [e1, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left (lu x),
      real_inner_smul_left (u x), real_inner_smul_left (u x), real_inner_self_eq_norm_sq]
  -- Integrals that converge.
  have i1 : Integrable fun x => ⟪lu x, drift F u (weightedGradient F v dv) x⟫_ℝ :=
    integrable_inner_of_memLp hu2.memLp_laplacian hA
  have i2 : Integrable fun x => ‖drift F u (weightedGradient F v dv) x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).1 hA
  have i3 : ∀ {b : Config n → ℝ}, Continuous b → Integrable fun x => b x * ‖u x‖ ^ 2 := fun hb => by
    simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK hb h0.memLp_limit
  have hhess : ∀ i j, Continuous (hessian F i j) := fun i j =>
    (contDiff_partialDeriv (hF1 j) i).continuous
  have i4 : ∀ i j, Integrable fun x => hessian F i j x *
      ⟪weightedGradient F v dv i x, weightedGradient F v dv j x⟫_ℝ := fun i j =>
    (h1 i).integrable_mul_inner hK (hhess i j) (h1 j).memLp_limit
  have i5 : Integrable fun x =>
      (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x) * ‖u x‖ ^ 2 :=
    i3 (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hhess i j).mul (hF1 i).continuous).mul (hF1 j).continuous)
  have i6 : Integrable fun x => 1 / 4 * Δ (Δ F) x * ‖u x‖ ^ 2 :=
    i3 (continuous_const.mul (contDiff_laplacian (contDiff_laplacian hF)).continuous)
  have hcomm := hu2.integral_inner_drift hF huc
  refine ⟨hW.integrable_force, ?_⟩
  simp only [hre, hdrift, hsource]
  -- The Hessian as a sum of integrals.
  have e1 : ∫ x, ∑ i, ∑ j, hessian F i j x *
      ⟪weightedGradient F v dv i x, weightedGradient F v dv j x⟫_ℝ =
      ∑ i, ∑ j, ∫ x, ⟪partialDeriv i (partialDeriv j F) x • weightedGradient F v dv i x,
        weightedGradient F v dv j x⟫_ℝ := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i4 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i4 i j]
    simp only [hessian, real_inner_smul_left]
  have e2 : ∫ x, (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x -
      1 / 4 * Δ (Δ F) x) * ‖Real.exp (F x) • v x‖ ^ 2 =
      (∫ x, (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x) * ‖u x‖ ^ 2) -
        1 / 4 * ∫ x, ⟪Δ (Δ F) x • u x, u x⟫_ℝ := by
    rw [← integral_const_mul]
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, ← mul_assoc]
    rw [← integral_sub i5 i6]
    simp only [sub_mul, hu]
  have e3 := hφ.integral_eq
  simp only [fderiv_normSq_gradient hF, neg_mul, integral_neg, neg_neg] at e3
  have i12 : Integrable fun x => -(1 / 2) * ⟪lu x, drift F u (weightedGradient F v dv) x⟫_ℝ +
      ‖drift F u (weightedGradient F v dv) x‖ ^ 2 := (i1.const_mul _).add i2
  have i7 : Integrable fun x => mol.coulombEnergy x *
      ⟪u x, drift F u (weightedGradient F v dv) x⟫_ℝ +
        (-E - 1 / 2 * ∑ j, partialDeriv j F x ^ 2) *
          ⟪u x, drift F u (weightedGradient F v dv) x⟫_ℝ := hW.integrable.add hφ.integrable
  rw [e1, e2, integral_add i12 i7, integral_add (i1.const_mul _) i2,
    integral_add hW.integrable hφ.integrable, integral_const_mul]
  linarith [hW.integral_eq, hcomm, e3]

end MolecularGround
