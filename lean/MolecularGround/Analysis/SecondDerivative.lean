module

public import MolecularGround.Analysis.WeightedInequality

/-!
# Second derivatives along a vector

`secondAlong F x w` is the second derivative of `F` at `x` along the vector `w`. This file has its
rules for sums, products and compositions. The terms of the weighted identity are such derivatives
(`hessianForm_eq`, `weightPotential_eq`), and all derivatives of a weight that occur there are
bounded by the norms of `iteratedFDeriv`.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

section Rules

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F G : E → ℝ} {x : E}

/-- The second derivative of `F` at `x` along `w`. -/
def secondAlong (F : E → ℝ) (x w : E) : ℝ := fderiv ℝ (fderiv ℝ F) x w w

lemma secondAlong_congr (h : F =ᶠ[𝓝 x] G) (w : E) : secondAlong F x w = secondAlong G x w := by
  rw [secondAlong, secondAlong, h.fderiv.fderiv_eq]

private lemma eventually_differentiableAt (hF : ContDiffAt ℝ 2 F x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
  (hF.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

private lemma differentiableAt_fderiv (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

lemma secondAlong_add (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (w : E) :
    secondAlong (fun y => F y + G y) x w = secondAlong F x w + secondAlong G x w := by
  have h1 : fderiv ℝ (fun y => F y + G y) =ᶠ[𝓝 x] fun y => fderiv ℝ F y + fderiv ℝ G y := by
    filter_upwards [eventually_differentiableAt hF, eventually_differentiableAt hG] with y h2 h3
    exact fderiv_fun_add h2 h3
  rw [secondAlong, h1.fderiv_eq,
    fderiv_fun_add (differentiableAt_fderiv hF) (differentiableAt_fderiv hG)]
  rfl

lemma secondAlong_mul (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) (w : E) :
    secondAlong (fun y => F y * G y) x w = F x * secondAlong G x w +
      2 * (fderiv ℝ F x w * fderiv ℝ G x w) + G x * secondAlong F x w := by
  have h1 : fderiv ℝ (fun y => F y * G y) =ᶠ[𝓝 x]
      fun y => F y • fderiv ℝ G y + G y • fderiv ℝ F y := by
    filter_upwards [eventually_differentiableAt hF, eventually_differentiableAt hG] with y h2 h3
    exact fderiv_fun_mul h2 h3
  have dF := hF.differentiableAt (by simp)
  have dG := hG.differentiableAt (by simp)
  have dF' := differentiableAt_fderiv hF
  have dG' := differentiableAt_fderiv hG
  rw [secondAlong, h1.fderiv_eq, fderiv_fun_add (dF.fun_smul dG') (dG.fun_smul dF'),
    fderiv_fun_smul dF dG', fderiv_fun_smul dG dF']
  simp only [secondAlong, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

lemma secondAlong_const (c : ℝ) (w : E) : secondAlong (fun _ => c) x w = 0 := by
  have h1 : fderiv ℝ (fun _ : E => c) = fun _ => 0 := by
    ext y
    simp
  rw [secondAlong, h1]
  simp

lemma secondAlong_const_mul (hF : ContDiffAt ℝ 2 F x) (c : ℝ) (w : E) :
    secondAlong (fun y => c * F y) x w = c * secondAlong F x w := by
  rw [secondAlong_mul contDiffAt_const hF, secondAlong_const]
  simp

/-- The rule for a function of `F`, where `ψ₁` and `ψ₂` are its first two derivatives. -/
lemma secondAlong_comp (hF : ContDiffAt ℝ 2 F x) {ψ ψ₁ : ℝ → ℝ} {ψ₂ : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (F x), HasDerivAt ψ (ψ₁ t) t) (h2 : HasDerivAt ψ₁ ψ₂ (F x)) (w : E) :
    secondAlong (fun y => ψ (F y)) x w =
      ψ₂ * fderiv ℝ F x w ^ 2 + ψ₁ (F x) * secondAlong F x w := by
  have dF := hF.differentiableAt (by simp)
  have h3 : fderiv ℝ (fun y => ψ (F y)) =ᶠ[𝓝 x] fun y => ψ₁ (F y) • fderiv ℝ F y := by
    filter_upwards [eventually_differentiableAt hF, hF.continuousAt.eventually h1] with y h4 h5
    exact (h5.comp_hasFDerivAt y h4.hasFDerivAt).fderiv
  have h4 : HasFDerivAt (fun y => ψ₁ (F y)) (ψ₂ • fderiv ℝ F x) x :=
    h2.comp_hasFDerivAt x dF.hasFDerivAt
  rw [secondAlong, h3.fderiv_eq, fderiv_fun_smul h4.differentiableAt (differentiableAt_fderiv hF),
    h4.fderiv]
  simp only [secondAlong, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

lemma secondAlong_comp_clm (L : E →L[ℝ] E') {F : E' → ℝ} (hF : ContDiffAt ℝ 2 F (L x)) (w : E) :
    secondAlong (fun y => F (L y)) x w = secondAlong F (L x) (L w) := by
  have h1 : fderiv ℝ (fun y => F (L y)) =ᶠ[𝓝 x] fun y => (fderiv ℝ F (L y)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually (eventually_differentiableAt hF)]
      with y hy
    exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun y => fderiv ℝ F (L y)) ((fderiv ℝ (fderiv ℝ F) (L x)).comp L) x :=
    (differentiableAt_fderiv hF).hasFDerivAt.comp x L.hasFDerivAt
  rw [secondAlong, h1.fderiv_eq, (h2.clm_comp (hasFDerivAt_const L x)).fderiv]
  simp [secondAlong]

/-- The second derivative along `w` is bounded by the norm of the second derivative. -/
lemma abs_secondAlong_le (F : E → ℝ) (x w : E) :
    |secondAlong F x w| ≤ ‖iteratedFDeriv ℝ 2 F x‖ * ‖w‖ ^ 2 := by
  have h1 := (iteratedFDeriv ℝ 2 F x).le_opNorm ![w, w]
  rw [iteratedFDeriv_two_apply] at h1
  simpa [secondAlong, Fin.prod_univ_two, pow_two] using h1

end Rules

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : EuclideanSpace ℝ ι → ℝ}

/-- An entry of the Hessian as a value of the second derivative. -/
lemma hessian_eq (hF : ContDiff ℝ ∞ F) (i j : ι) (x : EuclideanSpace ℝ ι) :
    hessian F i j x = fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  unfold hessian partialDeriv
  rw [fderiv_clm_apply (differentiableAt_fderiv (hF.contDiffAt.of_le (by simp)))
    (differentiableAt_const _)]
  simp

/-- The second derivative along `w` in coordinates. -/
lemma secondAlong_eq_sum (hF : ContDiff ℝ ∞ F) (x w : EuclideanSpace ℝ ι) :
    secondAlong F x w = ∑ i, ∑ j, hessian F i j x * w i * w j := by
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∀ A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ, A w w = ∑ i, ∑ j,
      A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * w i * w j := by
    intro A
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [secondAlong, h1]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hessian_eq hF]

lemma norm_iteratedFDeriv_partialDeriv_le (hF : ContDiff ℝ ∞ F) (i : ι) (k : ℕ)
    (x : EuclideanSpace ℝ ι) :
    ‖iteratedFDeriv ℝ k (partialDeriv i F) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) F x‖ := by
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.single i (1 : ℝ)) (n := k)
    (hF.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  change ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ F y (EuclideanSpace.single i 1)) x‖ ≤ _
  simpa using h1

lemma abs_hessian_le (hF : ContDiff ℝ ∞ F) (i j : ι) (x : EuclideanSpace ℝ ι) :
    |hessian F i j x| ≤ ‖iteratedFDeriv ℝ 2 F x‖ := by
  have h1 := (norm_iteratedFDeriv_partialDeriv_le (contDiff_partialDeriv hF j) i 0 x).trans
    (norm_iteratedFDeriv_partialDeriv_le hF j 1 x)
  rwa [norm_iteratedFDeriv_zero] at h1

lemma abs_laplacian_le_norm (hF : ContDiff ℝ ∞ F) (x : EuclideanSpace ℝ ι) :
    |Δ F x| ≤ Fintype.card ι * ‖iteratedFDeriv ℝ 2 F x‖ := by
  rw [laplacian_eq_sum_partialDeriv hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => abs_hessian_le hF i i x).trans ?_)
  simp

lemma abs_bilaplacian_le_norm (hF : ContDiff ℝ ∞ F) (x : EuclideanSpace ℝ ι) :
    |Δ (Δ F) x| ≤ (Fintype.card ι : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 4 F x‖ := by
  have h1 := fun j => contDiff_partialDeriv hF j
  have h2 : Δ F = fun x => ∑ j, partialDeriv j (partialDeriv j F) x :=
    funext (laplacian_eq_sum_partialDeriv hF)
  have h3 : ∀ i, partialDeriv i (partialDeriv i (Δ F)) x =
      ∑ j, partialDeriv i (partialDeriv i (partialDeriv j (partialDeriv j F))) x := by
    intro i
    have h4 : partialDeriv i (Δ F) =
        fun x => ∑ j, partialDeriv i (partialDeriv j (partialDeriv j F)) x := by
      funext y
      rw [h2]
      exact partialDeriv_sum (fun j _ =>
        (contDiff_partialDeriv (h1 j) j).differentiable (by simp) y) i
    rw [h4]
    exact partialDeriv_sum (fun j _ => (contDiff_partialDeriv
      (contDiff_partialDeriv (h1 j) j) i).differentiable (by simp) x) i
  rw [laplacian_eq_sum_partialDeriv (contDiff_laplacian hF)]
  simp only [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans (b := ∑ _i :
      ι, ∑ _j : ι, ‖iteratedFDeriv ℝ 4 F x‖) (le_of_eq ?_))
  · refine (abs_hessian_le (contDiff_partialDeriv (h1 j) j) i i x).trans ?_
    exact (norm_iteratedFDeriv_partialDeriv_le (h1 j) j 2 x).trans
      (norm_iteratedFDeriv_partialDeriv_le hF j 3 x)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

lemma sum_partialDeriv_sq (F : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i, partialDeriv i F x ^ 2 = ‖∇ F x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [gradient_apply, Real.norm_eq_abs, sq_abs]

variable {n : ℕ} {F : Config n → ℝ}

/-- The form `F''[v, v̄]` is the sum of the second derivatives along the real and the imaginary part
of `v`. -/
lemma hessianForm_eq (hF : ContDiff ℝ ∞ F) (x : Config n) (v : Fin n × Fin 3 → ℂ) :
    hessianForm F x v = secondAlong F x (WithLp.toLp 2 fun i => (v i).re) +
      secondAlong F x (WithLp.toLp 2 fun i => (v i).im) := by
  rw [secondAlong_eq_sum hF, secondAlong_eq_sum hF, hessianForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma weightPotential_eq (hF : ContDiff ℝ ∞ F) (x : Config n) :
    weightPotential F x = secondAlong F x (∇ F x) - 1 / 4 * Δ (Δ F) x := by
  simp only [weightPotential, secondAlong_eq_sum hF, gradient_apply]

/-- A weight is tame on a set if its derivatives of order one, two and four are bounded there. -/
lemma isTameOn_of_norm_le (hF : ContDiff ℝ ∞ F) {s : Set (Config n)} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ x ∈ s, ‖∇ F x‖ ≤ B) (h2 : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 F x‖ ≤ B)
    (h4 : ∀ x ∈ s, ‖iteratedFDeriv ℝ 4 F x‖ ≤ B) :
    IsTameOn s F (B ^ 2 + B + (Fintype.card (Fin n × Fin 3) : ℝ) ^ 2 * B) where
  smooth := hF
  gradient_le x hx := by
    rw [sum_partialDeriv_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) (h1 x hx) 2
    have : 0 ≤ (Fintype.card (Fin n × Fin 3) : ℝ) ^ 2 * B := by positivity
    linarith
  hessian_le i j x hx := by
    have := (abs_hessian_le hF i j x).trans (h2 x hx)
    have : 0 ≤ (Fintype.card (Fin n × Fin 3) : ℝ) ^ 2 * B := by positivity
    nlinarith [sq_nonneg B]
  bilaplacian_le x hx := by
    have := (abs_bilaplacian_le_norm hF x).trans
      (mul_le_mul_of_nonneg_left (h4 x hx) (by positivity))
    nlinarith [sq_nonneg B]

end Coordinates

end MolecularGround
