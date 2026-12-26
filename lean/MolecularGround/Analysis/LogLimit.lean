module
public import MolecularGround.Analysis.PairAdmissibleAlgebra
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomials in the logarithm as limits

A function of `t > 0` can be close to a polynomial in `log t` as `t → 0`, with an error that stays
small after a multiplication by any power of `log t`. This polynomial is unique, and it respects
sums and products. A function that has a finite expansion in `log t` with smooth coefficients has
such a limit, and the limit respects derivatives.
-/

open Filter Topology Polynomial Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-! ### Functions of one variable -/

/-- `f` tends to zero as `t → 0`, faster than any power of `1 / log t`. -/
def IsLogSmall (f : ℝ → ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun t => (Real.log t ^ k : ℝ) • f t) (𝓝[>] 0) (𝓝 0)

/-- `f` is close to the polynomial `P` in `log t` as `t → 0`. -/
def HasLogLimit (f : ℝ → ℂ) (P : ℂ[X]) : Prop :=
  IsLogSmall fun t => f t - P.eval (Real.log t : ℂ)

namespace IsLogSmall

variable {f g : ℝ → ℂ}

lemma congr (hf : IsLogSmall f) (h : ∀ᶠ t in 𝓝[>] 0, g t = f t) : IsLogSmall g := fun k =>
  (hf k).congr' (h.mono fun t ht => by simp only [ht])

lemma add (hf : IsLogSmall f) (hg : IsLogSmall g) : IsLogSmall fun t => f t + g t := fun k => by
  simpa only [smul_add, add_zero] using (hf k).add (hg k)

lemma mul (hf : IsLogSmall f) (hg : IsLogSmall g) : IsLogSmall fun t => f t * g t := fun k => by
  simpa only [pow_zero, one_smul, smul_mul_assoc, mul_zero] using (hf k).mul (hg 0)

lemma mul_eval (hf : IsLogSmall f) (P : ℂ[X]) :
    IsLogSmall fun t => f t * P.eval (Real.log t : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [eval_add, mul_add] using hP.add hQ
  | monomial n c =>
    refine fun k => (((hf (k + n)).const_mul c).congr fun t => ?_).trans_eq (by rw [mul_zero])
    simp only [eval_monomial, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul, pow_add]
    ring

/-- A factor `t` makes any function with a limit small. -/
lemma of_mul_tendsto {c : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    IsLogSmall fun t => (t : ℂ) * f t := fun k => by
  have h1 : Tendsto (fun t : ℝ => Real.log t ^ k * t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
      (by norm_num : (-1 : ℝ) < 0)).tendsto_div_nhds_zero)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.rpow_neg_one, div_inv_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht, Real.rpow_natCast]
  refine (((Complex.continuous_ofReal.tendsto 0).comp h1).mul hf |>.congr fun t => ?_).trans_eq
    (by simp)
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.real_smul]
  ring

end IsLogSmall

namespace HasLogLimit

variable {f g : ℝ → ℂ} {P Q : ℂ[X]}

lemma congr (hf : HasLogLimit f P) (h : ∀ᶠ t in 𝓝[>] 0, g t = f t) : HasLogLimit g P :=
  IsLogSmall.congr hf (h.mono fun t ht => by rw [ht])

lemma trans_poly (hf : HasLogLimit f P) (h : P = Q) : HasLogLimit f Q := h ▸ hf

lemma add (hf : HasLogLimit f P) (hg : HasLogLimit g Q) :
    HasLogLimit (fun t => f t + g t) (P + Q) :=
  IsLogSmall.congr (IsLogSmall.add hf hg) (.of_forall fun t => by rw [eval_add]; ring)

lemma mul (hf : HasLogLimit f P) (hg : HasLogLimit g Q) :
    HasLogLimit (fun t => f t * g t) (P * Q) :=
  IsLogSmall.congr (((IsLogSmall.mul hf hg).add (IsLogSmall.mul_eval hf Q)).add
    (IsLogSmall.mul_eval hg P)) (.of_forall fun t => by rw [eval_mul]; ring)

lemma of_small (hf : IsLogSmall f) : HasLogLimit f 0 :=
  IsLogSmall.congr hf (.of_forall fun t => by simp)

lemma const (c : ℂ) : HasLogLimit (fun _ => c) (C c) :=
  IsLogSmall.congr (f := fun _ => 0) (fun k => by simp) (.of_forall fun t => by simp)

lemma log : HasLogLimit (fun t => (Real.log t : ℂ)) X :=
  IsLogSmall.congr (f := fun _ => 0) (fun k => by simp) (.of_forall fun t => by simp)

lemma pow (hf : HasLogLimit f P) (n : ℕ) : HasLogLimit (fun t => f t ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma const_mul (hf : HasLogLimit f P) (c : ℂ) : HasLogLimit (fun t => c * f t) (C c * P) :=
  (const c).mul hf

lemma const_smul (hf : HasLogLimit f P) (c : ℝ) :
    HasLogLimit (fun t => c • f t) (C (c : ℂ) * P) := by
  simpa only [Complex.real_smul] using hf.const_mul c

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {P : ι → ℂ[X]}
    (hf : ∀ i ∈ s, HasLogLimit (f i) (P i)) :
    HasLogLimit (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi h =>
    simp only [Finset.sum_insert hi]
    exact (hf i (s.mem_insert_self i)).add (h fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A function that is differentiable at zero is close to its value. -/
lemma of_differentiableAt (hf : DifferentiableAt ℝ f 0) : HasLogLimit f (C (f 0)) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf.hasDerivAt).mono_left
    (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => ne_of_gt ht)
  refine (IsLogSmall.of_mul_tendsto h1).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt ht)
  rw [slope_def_module, sub_zero, eval_C, Complex.real_smul, Complex.ofReal_inv,
    mul_inv_cancel_left₀ h2]

lemma ofReal {l : ℝ → ℝ} (hl : DifferentiableAt ℝ l 0) :
    HasLogLimit (fun t => (l t : ℂ)) (C (l 0 : ℂ)) :=
  of_differentiableAt (f := fun t => (l t : ℂ))
    (Complex.ofRealCLM.differentiableAt.comp (0 : ℝ) hl)

/-- A change of the scale of `t` is a shift of the logarithm. -/
lemma comp_mul_right (hf : HasLogLimit f P) {c : ℝ} (hc : 0 < c) :
    HasLogLimit (fun t => f (t * c)) (P.comp (X + C (Real.log c : ℂ))) := fun k => by
  have h1 : Tendsto (fun t => t * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_mul_const c).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hc
  refine ((IsLogSmall.mul_eval hf ((X - C (Real.log c : ℂ)) ^ k) 0).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h2 : (Real.log (t * c) : ℂ) = Real.log t + Real.log c := by
    rw [Real.log_mul (ne_of_gt ht) hc.ne', Complex.ofReal_add]
  simp only [Function.comp_apply, h2, pow_zero, one_smul, eval_pow, eval_sub, eval_X, eval_C,
    add_sub_cancel_right, eval_comp, eval_add, Complex.real_smul, Complex.ofReal_pow]
  ring

lemma tendsto_log : Tendsto (fun t => ‖(Real.log t : ℂ)‖) (𝓝[>] 0) atTop := by
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- A limit in the usual sense is a constant polynomial. -/
lemma eq_C_of_tendsto (hf : HasLogLimit f P) {c : ℂ} (hc : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    P = C c := by
  have h1 : Tendsto (fun t => (P - C c).eval (Real.log t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine ((hc.sub (hf 0)).sub_const c |>.congr fun t => ?_).trans_eq (by simp)
    simp
  by_contra h
  rcases lt_or_ge 0 (P - C c).degree with h2 | h2
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_atTop _ h2 tendsto_log) _ h1.norm
  · rw [eq_C_of_degree_le_zero h2] at h1
    simp only [eval_C] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    exact h (sub_eq_zero.1 (by rw [eq_C_of_degree_le_zero h2, ← h3, map_zero]))

theorem unique (hf : HasLogLimit f P) (hf' : HasLogLimit f Q) : P = Q := by
  have h1 := (hf.add (hf'.const_mul (-1))).congr (g := fun _ => 0) (.of_forall fun t => by ring)
  have h2 := h1.eq_C_of_tendsto tendsto_const_nhds
  rwa [map_neg, map_one, neg_one_mul, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h2

end HasLogLimit

/-- The polynomial in `log t` to which `f` is close, or zero if there is none. -/
def logLimit (f : ℝ → ℂ) : ℂ[X] :=
  open Classical in if h : ∃ P, HasLogLimit f P then h.choose else 0

lemma HasLogLimit.logLimit_eq {f : ℝ → ℂ} {P : ℂ[X]} (hf : HasLogLimit f P) : logLimit f = P := by
  have h : ∃ P, HasLogLimit f P := ⟨P, hf⟩
  rw [logLimit, dite_eq_left h]
  exact h.choose_spec.unique hf

lemma logLimit_const_smul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) :
    logLimit (fun t => c • f t) = C (c : ℂ) * logLimit f := by
  by_cases h : ∃ P, HasLogLimit f P
  · obtain ⟨P, hP⟩ := h
    rw [(hP.const_smul c).logLimit_eq, hP.logLimit_eq]
  · have h1 : ¬∃ P, HasLogLimit (fun t => c • f t) P := fun ⟨P, hP⟩ => h ⟨_,
      (hP.const_smul c⁻¹).congr (.of_forall fun t => (inv_smul_smul₀ hc _).symm)⟩
    rw [logLimit, logLimit, dite_eq_right h, dite_eq_right h1, mul_zero]

end MolecularGround
