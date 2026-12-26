module

public import MolecularGround.Analysis.FarRegion
public import MolecularGround.Analysis.Homogeneous
public import MolecularGround.Analysis.SecondDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The weight in the electrons that leave

The weight is `D|X| + f(X) + κ log |X|`. Its derivatives are bounded by powers of `|X|`
(`exists_radialWeight_bound`), and its second derivative is nonnegative up to `O(δ/|X| + 1/|X|²)`,
with the term `D|X|''` that is positive across the direction of `X`
(`le_secondAlong_radialWeight`).
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

section Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : E}

lemma contDiffOn_norm : ContDiffOn ℝ ∞ (fun X : E => ‖X‖) {0}ᶜ :=
  fun _ hX => (contDiffAt_norm ℝ hX).contDiffWithinAt

lemma contDiffOn_log_norm : ContDiffOn ℝ ∞ (fun X : E => Real.log ‖X‖) {0}ᶜ :=
  contDiffOn_norm.log fun _ hX => norm_ne_zero_iff.2 hX

/-- The derivatives of the logarithm of the norm. -/
lemma exists_norm_iteratedFDeriv_log_norm_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (j ≠ 0 →
      ∀ X : E, X ≠ 0 →
        ‖iteratedFDeriv ℝ j (fun X : E => Real.log ‖X‖) X‖ ≤ C * ‖X‖ ^ (0 - j : ℝ)) := by
  by_cases hj : j = 0
  · exact ⟨0, le_rfl, fun h => absurd hj h⟩
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le (E := E) (d := 0) (c := Real.log)
    contDiffOn_log_norm (fun t ht X hX => by
      rw [norm_smul, Real.norm_of_nonneg ht.le, Real.log_mul ht.ne' (norm_ne_zero_iff.2 hX),
        Real.rpow_zero]
      ring) hj
  exact ⟨C, hC, fun _ => h⟩

lemma fderiv_norm_apply (hX : X ≠ 0) (w : E) :
    fderiv ℝ (fun X : E => ‖X‖) X w = ⟪X, w⟫_ℝ / ‖X‖ := by
  have h1 : HasFDerivAt (fun X : E => ‖X‖ ^ 2) (2 • innerSL ℝ X) X :=
    (hasStrictFDerivAt_norm_sq X).hasFDerivAt
  have h2 := ((contDiffAt_norm (n := 1) ℝ hX).differentiableAt (by simp)).hasFDerivAt.pow 2
  have h3 := congrArg (fun A => A w) (h1.unique h2)
  have h4 : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  simp only [smul_apply, innerSL_apply_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul] at h3
  rw [eq_div_iff h4]
  linarith

lemma secondAlong_norm (hX : X ≠ 0) (w : E) :
    secondAlong (fun X : E => ‖X‖) X w = (‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖ := by
  have h4 : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have h1 : ContDiffAt ℝ 2 (fun X : E => ‖X‖) X := contDiffAt_norm ℝ hX
  have h2 := secondAlong_mul h1 h1 w
  have h3 : secondAlong (fun X : E => ‖X‖ * ‖X‖) X w = 2 * ‖w‖ ^ 2 := by
    have h5 : fderiv ℝ (fun X : E => ‖X‖ * ‖X‖) = fun X => (2 • innerSL ℝ X : E →L[ℝ] ℝ) := by
      funext Y
      simp only [← pow_two]
      exact (hasStrictFDerivAt_norm_sq Y).hasFDerivAt.fderiv
    have h6 : HasFDerivAt (fun X => (2 • innerSL ℝ X : E →L[ℝ] ℝ)) (2 • innerSL ℝ) X :=
      (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
    rw [secondAlong, h5, h6.fderiv]
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [h3, fderiv_norm_apply hX] at h2
  rw [eq_div_iff h4]
  linarith

end Norm

variable {m : ℕ} {D κ δ R : ℝ} {f : Config m → ℝ} {X : Config m}

/-- The weight `D|X| + f(X) + κ log |X|`. -/
def radialWeight (D κ : ℝ) (f : Config m → ℝ) (X : Config m) : ℝ :=
  D * ‖X‖ + f X + κ * Real.log ‖X‖

lemma contDiffOn_radialWeight (hf : ContDiffOn ℝ ∞ f {0}ᶜ) :
    ContDiffOn ℝ ∞ (radialWeight D κ f) {0}ᶜ :=
  ((contDiffOn_const.mul contDiffOn_norm).add hf).add (contDiffOn_const.mul contDiffOn_log_norm)

/-- The derivatives of the weight. -/
lemma exists_radialWeight_bound (m : ℕ) (D κ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Config m → ℝ)
    (δ : ℝ) (X : Config m), 1 ≤ ‖X‖ → δ ≤ 1 → ContDiffOn ℝ ∞ f {0}ᶜ →
    ∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j f X‖ ≤ δ * ‖X‖ ^ (1 - j : ℤ) →
      ‖iteratedFDeriv ℝ j (radialWeight D κ f) X‖ ≤ C * ‖X‖ ^ (1 - j : ℤ) := by
  have h1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (j ≠ 0 → ∀ X : Config m, X ≠ 0 →
      ‖iteratedFDeriv ℝ j (fun X : Config m => ‖X‖) X‖ ≤ C * ‖X‖ ^ (1 - j : ℝ)) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, le_rfl, fun h => absurd hj h⟩
    obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le (E := Config m) (d := 1) (c := fun _ => 0)
      contDiffOn_norm (fun t ht X _ => by simp [norm_smul, abs_of_pos ht]) hj
    exact ⟨C, hC, fun _ => h⟩
  choose C₁ hC₁ h1 using h1
  choose C₂ hC₂ h2 using exists_norm_iteratedFDeriv_log_norm_le (Config m)
  have hC : ∀ j, 0 ≤ |D| * C₁ j + 1 + |κ| * C₂ j := fun j => by
    have := hC₁ j
    have := hC₂ j
    positivity
  refine ⟨∑ j ∈ Finset.Icc 1 4, (|D| * C₁ j + 1 + |κ| * C₂ j), Finset.sum_nonneg fun j _ => hC j,
    fun f δ X hX hδ hf j hj hfj => ?_⟩
  have hr : 0 < ‖X‖ := by linarith
  have hX0 : X ≠ 0 := norm_pos_iff.1 hr
  have hj0 : j ≠ 0 := by
    have := (Finset.mem_Icc.1 hj).1
    omega
  have hn : ({0}ᶜ : Set (Config m)) ∈ 𝓝 X := isOpen_compl_singleton.mem_nhds hX0
  have s1 : ContDiffAt ℝ j (fun X : Config m => ‖X‖) X :=
    (contDiffOn_norm.contDiffAt hn).of_le (by exact_mod_cast le_top)
  have s2 : ContDiffAt ℝ j f X := (hf.contDiffAt hn).of_le (by exact_mod_cast le_top)
  have s3 : ContDiffAt ℝ j (fun X : Config m => Real.log ‖X‖) X :=
    (contDiffOn_log_norm.contDiffAt hn).of_le (by exact_mod_cast le_top)
  have s1' : ContDiffAt ℝ j (D • fun X : Config m => ‖X‖) X := contDiffAt_const.smul s1
  have s3' : ContDiffAt ℝ j (κ • fun X : Config m => Real.log ‖X‖) X := contDiffAt_const.smul s3
  have e1 : radialWeight D κ f = ((D • fun X : Config m => ‖X‖) + f) +
      κ • fun X : Config m => Real.log ‖X‖ := rfl
  have s12 : ContDiffAt ℝ j ((D • fun X : Config m => ‖X‖) + f) X := s1'.add s2
  rw [e1, iteratedFDeriv_add_apply s12 s3', iteratedFDeriv_add_apply s1' s2,
    iteratedFDeriv_const_smul_apply s1, iteratedFDeriv_const_smul_apply s3]
  have b1 := h1 j hj0 X hX0
  have b2 := h2 j hj0 X hX0
  have e2 : ‖X‖ ^ (1 - j : ℝ) = ‖X‖ ^ (1 - j : ℤ) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  have e3 : ‖X‖ ^ (0 - j : ℝ) ≤ ‖X‖ ^ (1 - j : ℤ) := by
    rw [← e2]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  rw [e2] at b1
  replace b2 := b2.trans (mul_le_mul_of_nonneg_left e3 (hC₂ j))
  have hz : 0 ≤ ‖X‖ ^ (1 - j : ℤ) := by positivity
  replace hfj := hfj.trans (mul_le_mul_of_nonneg_right hδ hz)
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ |D| * (C₁ j * ‖X‖ ^ (1 - j : ℤ)) + 1 * ‖X‖ ^ (1 - j : ℤ) +
        |κ| * (C₂ j * ‖X‖ ^ (1 - j : ℤ)) := by gcongr
    _ = (|D| * C₁ j + 1 + |κ| * C₂ j) * ‖X‖ ^ (1 - j : ℤ) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hz
      exact Finset.single_le_sum (f := fun j => |D| * C₁ j + 1 + |κ| * C₂ j)
        (fun j _ => hC j) hj

/-- The derivative of the weight along `w`. -/
lemma abs_fderiv_radialWeight_sub_le (hX : 0 < ‖X‖) (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (h1 : ‖iteratedFDeriv ℝ 1 f X‖ ≤ δ) (w : Config m) :
    |fderiv ℝ (radialWeight D κ f) X w - D * (⟪X, w⟫_ℝ / ‖X‖)| ≤ (δ + |κ| / ‖X‖) * ‖w‖ := by
  have hX0 : X ≠ 0 := norm_pos_iff.1 hX
  have hn : ({0}ᶜ : Set (Config m)) ∈ 𝓝 X := isOpen_compl_singleton.mem_nhds hX0
  have s1 : DifferentiableAt ℝ (fun X : Config m => ‖X‖) X :=
    (contDiffOn_norm.contDiffAt hn).differentiableAt (by simp)
  have s2 : DifferentiableAt ℝ f X := (hf.contDiffAt hn).differentiableAt (by simp)
  have h3 : HasFDerivAt (radialWeight D κ f) (D • fderiv ℝ (fun X : Config m => ‖X‖) X +
      fderiv ℝ f X + κ • (‖X‖⁻¹ • fderiv ℝ (fun X : Config m => ‖X‖) X)) X :=
    ((s1.hasFDerivAt.const_mul D).add s2.hasFDerivAt).add
      ((s1.hasFDerivAt.log hX.ne').const_mul κ)
  have h4 : |⟪X, w⟫_ℝ / ‖X‖| ≤ ‖w‖ := by
    rw [abs_div, abs_norm, div_le_iff₀ hX, mul_comm]
    exact abs_real_inner_le_norm X w
  have h5 : |fderiv ℝ f X w| ≤ δ * ‖w‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
    exact (fderiv ℝ f X).le_of_opNorm_le h1 w
  rw [h3.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_norm_apply hX0]
  have h6 : |κ * (‖X‖⁻¹ * (⟪X, w⟫_ℝ / ‖X‖))| ≤ |κ| / ‖X‖ * ‖w‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hX), ← mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ = |fderiv ℝ f X w + κ * (‖X‖⁻¹ * (⟪X, w⟫_ℝ / ‖X‖))| := by
        congr 1
        ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The second derivative of the weight. -/
lemma secondAlong_radialWeight (hX : 0 < ‖X‖) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (w : Config m) :
    secondAlong (radialWeight D κ f) X w = D * ((‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖) +
      secondAlong f X w + κ * ((‖w‖ ^ 2 - 2 * (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖ ^ 2) := by
  have hX0 : X ≠ 0 := norm_pos_iff.1 hX
  have hn : ({0}ᶜ : Set (Config m)) ∈ 𝓝 X := isOpen_compl_singleton.mem_nhds hX0
  have s1 : ContDiffAt ℝ 2 (fun X : Config m => ‖X‖) X :=
    (contDiffOn_norm.contDiffAt hn).of_le (by simp)
  have s2 : ContDiffAt ℝ 2 f X := (hf.contDiffAt hn).of_le (by simp)
  have s3 : ContDiffAt ℝ 2 (fun X : Config m => Real.log ‖X‖) X :=
    (contDiffOn_log_norm.contDiffAt hn).of_le (by simp)
  have e1 : secondAlong (radialWeight D κ f) X w = D * secondAlong (fun X : Config m => ‖X‖) X w +
      secondAlong f X w + κ * secondAlong (fun X : Config m => Real.log ‖X‖) X w := by
    unfold radialWeight
    rw [secondAlong_add ((contDiffAt_const.mul s1).add s2) (contDiffAt_const.mul s3),
      secondAlong_add (contDiffAt_const.mul s1) s2, secondAlong_const_mul s1,
      secondAlong_const_mul s3]
  have e2 : secondAlong (fun X : Config m => Real.log ‖X‖) X w =
      (‖w‖ ^ 2 - 2 * (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖ ^ 2 := by
    rw [secondAlong_comp s1 (ψ := Real.log) (ψ₁ := fun t => t⁻¹) (ψ₂ := -(‖X‖ ^ 2)⁻¹)
      ((eventually_ne_nhds hX.ne').mono fun t ht => Real.hasDerivAt_log ht)
      (hasDerivAt_inv hX.ne') w, secondAlong_norm hX0, fderiv_norm_apply hX0]
    field_simp
    ring
  rw [e1, e2, secondAlong_norm hX0]

/-- The second derivative of the weight from below. -/
lemma le_secondAlong_radialWeight (hX : 0 < ‖X‖) (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (h2 : ‖iteratedFDeriv ℝ 2 f X‖ ≤ δ * ‖X‖⁻¹) (w : Config m) :
    D * ((‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖) -
      (δ / ‖X‖ + |κ| / ‖X‖ ^ 2) * ‖w‖ ^ 2 ≤ secondAlong (radialWeight D κ f) X w := by
  have h4 : (⟪X, w⟫_ℝ / ‖X‖) ^ 2 ≤ ‖w‖ ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> rw [← sub_nonneg]
    · have := abs_le.1 (abs_real_inner_le_norm X w)
      rw [sub_neg_eq_add, div_add' _ _ _ hX.ne']
      exact div_nonneg (by nlinarith) hX.le
    · have := abs_le.1 (abs_real_inner_le_norm X w)
      rw [sub_div' hX.ne']
      exact div_nonneg (by nlinarith) hX.le
  have h5 : |secondAlong f X w| ≤ δ / ‖X‖ * ‖w‖ ^ 2 := by
    refine (abs_secondAlong_le f X w).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rwa [div_eq_mul_inv]
  have h6 : |κ * ((‖w‖ ^ 2 - 2 * (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖ ^ 2)| ≤ |κ| / ‖X‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < ‖X‖ ^ 2), ← mul_div_assoc,
      div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (⟪X, w⟫_ℝ / ‖X‖)]
  rw [secondAlong_radialWeight hX hf]
  have := (abs_le.1 h5).1
  have := (abs_le.1 h6).1
  rw [add_mul]
  linarith

end MolecularGround
