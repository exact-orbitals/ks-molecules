module

public import MolecularGround.Analysis.Exchange
public import MolecularGround.Analysis.SoftForm

/-!
# The weight for a touching ball

`coneWeight c R s x = c · x + R w(x / R)`, where `w` is the weight of `SoftSlope`. It grows like
`c · x + τ |x|`. This file computes its derivatives, shows that the repulsion of the electrons has
the right sign for it, and bounds the function `F''[∇F, ∇F] - ¼ Δ²F` minus the force of the nuclei
from below.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {T : ℝ}

/-- The weight `c · x + R w(x / R)`. -/
def coneWeight (c : Config n) (R : ℝ) (s : SoftSlope T) (x : Config n) : ℝ :=
  ⟪c, x⟫_ℝ + R * s.weight (R⁻¹ • x)

section Derivatives

lemma partialDeriv_comp_smul_fun (r : ℝ) (f : Config n → ℝ) (i : Fin n × Fin 3) :
    partialDeriv i (fun y => f (r • y)) = fun x => r * partialDeriv i f (r • x) :=
  funext fun x => partialDeriv_comp_smul r f i x

lemma contDiff_comp_smul {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ fun x => f (r • x) := hf.comp (contDiff_const_smul r)

lemma hessian_comp_smul {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (p q : Fin n × Fin 3)
    (x : Config n) : hessian (fun y => f (r • y)) p q x = r ^ 2 * hessian f p q (r • x) := by
  rw [hessian, partialDeriv_comp_smul_fun, partialDeriv_const_mul
    (contDiff_comp_smul (contDiff_partialDeriv hf q) r), partialDeriv_comp_smul_fun]
  simp only [hessian]
  ring

lemma laplacian_comp_smul {f : Config n → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    Δ (fun y => f (r • y)) = fun x => r ^ 2 * Δ f (r • x) := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (contDiff_comp_smul hf r), laplacian_eq_sum_partialDeriv hf,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hessian_comp_smul hf r i i x

variable (c : Config n)

lemma contDiff_inner_left : ContDiff ℝ ∞ fun x : Config n => ⟪c, x⟫_ℝ :=
  contDiff_const.inner ℝ contDiff_id

lemma partialDeriv_inner_left (p : Fin n × Fin 3) :
    partialDeriv p (fun x : Config n => ⟪c, x⟫_ℝ) = fun _ => c p := by
  ext x
  have h1 : (fun x : Config n => ⟪c, x⟫_ℝ) = fun x => innerSL ℝ c x := rfl
  rw [h1, partialDeriv, ContinuousLinearMap.fderiv, innerSL_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

lemma hessian_inner_left (p q : Fin n × Fin 3) (x : Config n) :
    hessian (fun x : Config n => ⟪c, x⟫_ℝ) p q x = 0 := by
  rw [hessian, partialDeriv_inner_left]
  simp [partialDeriv]

lemma laplacian_inner_left : Δ (fun x : Config n => ⟪c, x⟫_ℝ) = fun _ => 0 := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (contDiff_inner_left c)]
  exact Finset.sum_eq_zero fun i _ => hessian_inner_left c i i x

variable (R : ℝ) (s : SoftSlope T)

lemma contDiff_coneWeight : ContDiff ℝ ∞ (coneWeight c R s) :=
  (contDiff_inner_left c).add (contDiff_const.mul (contDiff_comp_smul s.contDiff_weight _))

variable {R}

lemma partialDeriv_coneWeight (hR : R ≠ 0) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (coneWeight c R s) x =
      c p + s.slope (R⁻¹ • x) * softUnit p (R⁻¹ • x) := by
  have h1 := contDiff_comp_smul (n := n) s.contDiff_weight R⁻¹
  refine (partialDeriv_add ((contDiff_inner_left c).differentiable (by simp) x)
    ((contDiff_const.mul h1).differentiable (by simp) x) p).trans ?_
  rw [partialDeriv_const_mul h1, partialDeriv_inner_left, partialDeriv_comp_smul,
    s.partialDeriv_weight, smul_eq_mul, mul_inv_cancel_left₀ hR]

lemma hessian_coneWeight (hR : R ≠ 0) (p q : Fin n × Fin 3) (x : Config n) :
    hessian (coneWeight c R s) p q x = R⁻¹ * hessian s.weight p q (R⁻¹ • x) := by
  have h1 := contDiff_comp_smul (n := n) s.contDiff_weight R⁻¹
  refine (hessian_add (contDiff_inner_left c) (contDiff_const.mul h1) p q x).trans ?_
  rw [hessian_inner_left, hessian_const_mul h1, hessian_comp_smul s.contDiff_weight]
  field_simp
  ring

lemma bilaplacian_coneWeight (hR : R ≠ 0) (x : Config n) :
    Δ (Δ (coneWeight c R s)) x = R⁻¹ ^ 3 * Δ (Δ s.weight) (R⁻¹ • x) := by
  have h1 := contDiff_comp_smul (n := n) s.contDiff_weight R⁻¹
  have h2 : Δ (coneWeight c R s) = fun x => 0 + R * (R⁻¹ ^ 2 * Δ s.weight (R⁻¹ • x)) := by
    refine (laplacian_add_fun (contDiff_inner_left c) (contDiff_const.mul h1)).trans ?_
    rw [laplacian_inner_left, laplacian_const_mul_fun h1, laplacian_comp_smul s.contDiff_weight]
  have h3 := contDiff_laplacian (s.contDiff_weight (n := n))
  have h4 := contDiff_comp_smul h3 R⁻¹
  rw [h2]
  simp only [zero_add]
  rw [laplacian_const_mul_fun (contDiff_const.mul h4), laplacian_const_mul_fun h4,
    laplacian_comp_smul h3]
  field_simp

end Derivatives

/-! ## The slope -/

namespace SoftSlope

variable (s : SoftSlope T)

lemma slope_mem (x : Config n) : s.τ ≤ s.slope x ∧ s.slope x ≤ s.τ + s.γ := by
  have h1 := s.mul_relax_pos x
  have h2 := s.mul_relax_le x
  refine ⟨le_add_of_nonneg_right (mul_nonneg s.γ_nonneg (mul_self_nonneg _)), ?_⟩
  exact add_le_add_right (mul_le_of_le_one_right s.γ_nonneg (by nlinarith)) _

/-- The second derivative of the weight along `v`. -/
lemma sum_hessian (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    ∑ p, ∑ q, hessian s.weight p q x * (v p * v q) =
      s.slope x * (softNorm x)⁻¹ * softQuad x v -
        2 * s.γ * (s.μ * s.relax x) ^ 2 * s.relax x * (∑ p, softUnit p x * v p) ^ 2 := by
  rw [softQuad, pow_two (∑ p, softUnit p x * v p), Finset.sum_mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [s.hessian_weight]
  ring

lemma le_sum_hessian (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    (softNorm x)⁻¹ * (s.slope x * softQuad x v - 2 * s.γ * ∑ p, v p ^ 2) ≤
      ∑ p, ∑ q, hessian s.weight p q x * (v p * v q) := by
  have h1 : (s.μ * s.relax x) ^ 2 * s.relax x * (∑ p, softUnit p x * v p) ^ 2 ≤
      (softNorm x)⁻¹ * ∑ p, v p ^ 2 := by
    refine mul_le_mul ?_ (dot_sq_le x v) (sq_nonneg _) (inv_pos.2 (softNorm_pos x)).le
    calc _ ≤ 1 * s.relax x := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (s.mul_relax_pos x).le (s.mul_relax_le x)) (s.relax_pos x).le
      _ ≤ _ := by rw [one_mul]; exact s.relax_le x
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two s.γ_nonneg)
  rw [s.sum_hessian]
  linarith

lemma neg_le_sum_hessian (x : Config n) (v : Fin n × Fin 3 → ℝ) :
    -(2 * s.γ * (softNorm x)⁻¹ * ∑ p, v p ^ 2) ≤
      ∑ p, ∑ q, hessian s.weight p q x * (v p * v q) := by
  have h1 := s.le_sum_hessian x v
  have h2 : 0 ≤ (softNorm x)⁻¹ * (s.slope x * softQuad x v) :=
    mul_nonneg (inv_pos.2 (softNorm_pos x)).le (mul_nonneg (s.τ_nonneg.trans (s.slope_mem x).1)
      (softQuad_nonneg x v))
  linarith

end SoftSlope

/-- The Hessian of the weight is bounded below by a small multiple of `-1 / N`. -/
lemma le_hessianForm_coneWeight (c : Config n) {R : ℝ} (hR : 0 < R) (s : SoftSlope T)
    (x : Config n) (v : Fin n × Fin 3 → ℂ) :
    -(2 * s.γ * (R⁻¹ * (softNorm (R⁻¹ • x))⁻¹) * ∑ p, ‖v p‖ ^ 2) ≤
      hessianForm (coneWeight c R s) x v := by
  have h1 : hessianForm (coneWeight c R s) x v =
      R⁻¹ * (∑ p, ∑ q, hessian s.weight p q (R⁻¹ • x) * ((v p).re * (v q).re) +
        ∑ p, ∑ q, hessian s.weight p q (R⁻¹ • x) * ((v p).im * (v q).im)) := by
    simp only [hessianForm, hessian_coneWeight c s hR.ne', ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have h2 : ⟪v p, v q⟫_ℝ = (v p).re * (v q).re + (v p).im * (v q).im := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h2]
    ring
  have h2 : ∑ p, ‖v p‖ ^ 2 = ∑ p, (v p).re ^ 2 + ∑ p, (v p).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 := add_le_add (s.neg_le_sum_hessian (R⁻¹ • x) fun p => (v p).re)
    (s.neg_le_sum_hessian (R⁻¹ • x) fun p => (v p).im)
  rw [h1, h2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (inv_pos.2 hR).le)
  ring

/-! ## Repulsion -/

lemma permute_smul (π : Equiv.Perm (Fin n)) (r : ℝ) (x : Config n) :
    permute π (r • x) = r • permute π x := rfl

lemma powerAt_permute (π : Equiv.Perm (Fin n)) (j : Fin n) (p : ℝ) (x : Config n) :
    powerAt j p (permute π x) = powerAt (π j) p x := by
  rw [powerAt, pos_permute, powerAt]

lemma softNorm_permute (π : Equiv.Perm (Fin n)) (x : Config n) :
    softNorm (permute π x) = softNorm x := by
  simp only [softNorm, powerAt_permute]
  rw [Equiv.sum_comp π fun j => (powerAt j (1 / 2) x - 1) ^ 2]

/-- The gradient of the weight in the position of electron `j`. -/
lemma pos_gradient_coneWeight (c : Config n) {R : ℝ} (hR : R ≠ 0) (s : SoftSlope T)
    (x : Config n) (j : Fin n) : pos (∇ (coneWeight c R s) x) j = pos c j +
      (s.slope (R⁻¹ • x) * (softNorm (R⁻¹ • x))⁻¹ * (1 - powerAt j (-1 / 2) (R⁻¹ • x))) •
        pos (R⁻¹ • x) j := by
  ext a
  simp only [pos, gradient_apply, partialDeriv_coneWeight c s hR, softUnit, sat, coordAt,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ite_true]
  ring

lemma pairPush_coneWeight_nonneg (c : Config n) {R : ℝ} (hR : 0 < R) (s : SoftSlope T)
    (j k : Fin n) (x : Config n) :
    0 ≤ Real.exp (coneWeight c R s x) ^ 2 * pairPush (coneWeight c R s) j k x +
      Real.exp (coneWeight c R s (permute (Equiv.swap j k) x)) ^ 2 *
        pairPush (coneWeight c R s) j k (permute (Equiv.swap j k) x) := by
  set F := coneWeight c R s with hF
  set x' := permute (Equiv.swap j k) x with hx'
  have hj : ∀ y : Config n, pos (permute (Equiv.swap j k) y) j = pos y k := fun y => by
    rw [pos_permute, Equiv.swap_apply_left]
  have hk : ∀ y : Config n, pos (permute (Equiv.swap j k) y) k = pos y j := fun y => by
    rw [pos_permute, Equiv.swap_apply_right]
  set y := R⁻¹ • x with hy
  have hy' : R⁻¹ • x' = permute (Equiv.swap j k) y := (permute_smul _ _ _).symm
  have hN : softNorm (R⁻¹ • x') = softNorm y := by rw [hy', softNorm_permute]
  have hS : s.slope (R⁻¹ • x') = s.slope y := by
    simp only [SoftSlope.slope, SoftSlope.relax, hN]
  have hS0 : 0 ≤ s.slope y * (softNorm y)⁻¹ :=
    mul_nonneg (s.τ_nonneg.trans (s.slope_mem y).1) (inv_pos.2 (softNorm_pos y)).le
  -- The radial part pushes the electrons apart.
  set A : R3 := (1 - powerAt j (-1 / 2) y) • pos y j - (1 - powerAt k (-1 / 2) y) • pos y k
    with hA
  have hmono : ∀ i l : Fin n, ‖pos y i‖ ≤ ‖pos y l‖ →
      (1 - powerAt i (-1 / 2) y) * ‖pos y i‖ ≤ (1 - powerAt l (-1 / 2) y) * ‖pos y l‖ := by
    intro i l h
    have h1 : powerAt l (-1 / 2) y ≤ powerAt i (-1 / 2) y :=
      Real.rpow_le_rpow_of_nonpos (by linarith [one_le_base i y]) (by gcongr) (by norm_num)
    exact mul_le_mul (by linarith) h (norm_nonneg _) (by linarith [(inv_mem l y).2])
  have h1 : 0 ≤ ⟪pos x j - pos x k, A⟫_ℝ := by
    have h2 : pos x j - pos x k = R • (pos y j - pos y k) := by
      have h3 : x = R • y := by rw [hy, smul_inv_smul₀ hR.ne']
      conv_lhs => rw [h3]
      rw [smul_sub]
      rfl
    rw [h2, real_inner_smul_left]
    exact mul_nonneg hR.le (radial_inner_nonneg (sub_nonneg.2 (inv_mem j y).2)
      (sub_nonneg.2 (inv_mem k y).2) (hmono k j) (hmono j k))
  set t := ⟪pos x j - pos x k, pos c j - pos c k⟫_ℝ with ht
  set r := s.slope y * (softNorm y)⁻¹ * ⟪pos x j - pos x k, A⟫_ℝ with hr
  have hr0 : 0 ≤ r := mul_nonneg hS0 h1
  have e1 : pairPush F j k x = t + r := by
    rw [pairPush, pos_gradient_coneWeight c hR.ne', pos_gradient_coneWeight c hR.ne', ← hy, ht, hr,
      ← real_inner_smul_right, ← inner_add_right]
    congr 1
    rw [hA]
    module
  have e2 : pairPush F j k x' = -t + r := by
    rw [pairPush, pos_gradient_coneWeight c hR.ne', pos_gradient_coneWeight c hR.ne', hS, hN, hy',
      hx', hj, hk, hj, hk, powerAt_permute, powerAt_permute, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ht, hr, ← real_inner_smul_right, ← inner_neg_left,
      ← inner_neg_neg (pos x j - pos x k), neg_sub, hA,
      show pos c j - pos c k = pos c j - pos c k from rfl, ← inner_add_right]
    congr 1
    module
  have e3 : F x - F x' = t := by
    have h2 : s.weight (R⁻¹ • x') = s.weight y := by
      simp only [SoftSlope.weight, SoftSlope.relax, hN]
    have h3 : F x - F x' = ⟪c, x - x'⟫_ℝ := by
      rw [hF, coneWeight, coneWeight, h2, inner_sub_right]
      ring
    have h4 : ⟪c, x - x'⟫_ℝ = ∑ i, ⟪pos c i, pos x i - pos x' i⟫_ℝ := by
      simp only [PiLp.inner_apply, Fintype.sum_prod_type]
      rfl
    rw [h3, h4]
    by_cases hjk : j = k
    · subst hjk
      simp [hx', ht, Equiv.swap_self, permute, pos]
    rw [Finset.sum_eq_add j k hjk (fun i _ hi => ?_) (by simp) (by simp), hx', hj, hk, ht]
    · simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    · rw [hx', pos_permute, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self, inner_zero_right]
  rw [e1, e2]
  have h5 : 0 ≤ (Real.exp (F x) ^ 2 - Real.exp (F x') ^ 2) * t := by
    rw [← e3]
    rcases le_total (F x) (F x') with h6 | h6
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ?_) (sub_nonpos.2 h6)
      gcongr
    · refine mul_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 h6)
      gcongr
  have h6 : 0 ≤ (Real.exp (F x) ^ 2 + Real.exp (F x') ^ 2) * r := by positivity
  linarith

end MolecularGround
