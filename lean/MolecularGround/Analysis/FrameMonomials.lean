module

public import MolecularGround.Analysis.PartialDeriv
public import MolecularGround.MainDefinitions

/-!
# Monomials in the coordinates of a complex null vector

For orthonormal vectors `e`, `f`, `n` in `ℝ³` the vector `ζ = e + if` is null, and `ξ = ζ · y`,
`η = conj ζ · y`, `t = n · y` are coordinates with `|y|² = ξη + t²` and `Δ = 4 ∂_ξ ∂_η + ∂_t²`.
-/

open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- The complex linear form `v · y`. -/
def linearForm (v : Fin 3 → ℂ) (y : R3) : ℂ := ∑ a, v a * y a

lemma linearForm_sub (v : Fin 3 → ℂ) (y y' : R3) :
    linearForm v (y - y') = linearForm v y - linearForm v y' := by
  simp [linearForm, mul_sub, Finset.sum_sub_distrib]

lemma linearForm_smul (v : Fin 3 → ℂ) (s : ℝ) (y : R3) :
    linearForm v (s • y) = s * linearForm v y := by
  simp only [linearForm, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Three orthonormal vectors `e`, `f`, `n` in space. -/
structure Frame where
  e : R3
  f : R3
  n : R3
  norm_e : ‖e‖ = 1
  norm_f : ‖f‖ = 1
  norm_n : ‖n‖ = 1
  inner_ef : inner ℝ e f = 0
  inner_en : inner ℝ e n = 0
  inner_fn : inner ℝ f n = 0

namespace Frame

variable (𝓕 : Frame)

/-- The null vector `ζ = e + if`. -/
def ζ (a : Fin 3) : ℂ := 𝓕.e a + 𝓕.f a * Complex.I

/-- The conjugate null vector `e - if`. -/
def ζ' (a : Fin 3) : ℂ := 𝓕.e a - 𝓕.f a * Complex.I

/-- The coordinate `ξ = ζ · y`. -/
def ξ (y : R3) : ℂ := linearForm 𝓕.ζ y

/-- The coordinate `η = conj ζ · y`. -/
def η (y : R3) : ℂ := linearForm 𝓕.ζ' y

/-- The coordinate `t = n · y`. -/
def t (y : R3) : ℂ := linearForm (fun a => 𝓕.n a) y

/-- The monomial `ξ^i η^j t^k`. -/
def mono (i j k : ℕ) (y : R3) : ℂ := 𝓕.ξ y ^ i * 𝓕.η y ^ j * 𝓕.t y ^ k

lemma linearForm_real (v : R3) (y : R3) : linearForm (fun a => v a) y = (inner ℝ v y : ℝ) := by
  simp [linearForm, PiLp.inner_apply, mul_comm]

lemma ξ_eq (y : R3) : 𝓕.ξ y = (inner ℝ 𝓕.e y : ℝ) + (inner ℝ 𝓕.f y : ℝ) * Complex.I := by
  rw [← linearForm_real, ← linearForm_real, ξ]
  simp only [linearForm, ζ, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

lemma η_eq (y : R3) : 𝓕.η y = (inner ℝ 𝓕.e y : ℝ) - (inner ℝ 𝓕.f y : ℝ) * Complex.I := by
  rw [← linearForm_real, ← linearForm_real, η]
  simp only [linearForm, ζ', sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

lemma t_eq (y : R3) : 𝓕.t y = (inner ℝ 𝓕.n y : ℝ) := linearForm_real _ _

lemma orthonormal : Orthonormal ℝ ![𝓕.e, 𝓕.f, 𝓕.n] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [𝓕.norm_e, 𝓕.norm_f, 𝓕.norm_n, 𝓕.inner_ef, 𝓕.inner_en, 𝓕.inner_fn,
      real_inner_comm 𝓕.e 𝓕.f, real_inner_comm 𝓕.e 𝓕.n, real_inner_comm 𝓕.f 𝓕.n]

/-- The frame as an orthonormal basis. -/
def basis : OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk 𝓕.orthonormal (by
    have h := 𝓕.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    exact h.ge)

lemma basis_apply (i : Fin 3) : 𝓕.basis i = ![𝓕.e, 𝓕.f, 𝓕.n] i := by simp [basis]

lemma norm_sq_eq (y : R3) :
    ‖y‖ ^ 2 = inner ℝ 𝓕.e y ^ 2 + inner ℝ 𝓕.f y ^ 2 + inner ℝ 𝓕.n y ^ 2 := by
  rw [← 𝓕.basis.sum_sq_norm_inner_right y]
  simp [Fin.sum_univ_three, basis_apply]

/-- `|y|² = ξη + t²`. -/
lemma norm_sq (y : R3) : ((‖y‖ ^ 2 : ℝ) : ℂ) = 𝓕.ξ y * 𝓕.η y + 𝓕.t y ^ 2 := by
  rw [norm_sq_eq 𝓕, ξ_eq, η_eq, t_eq]
  push_cast
  linear_combination (inner ℝ 𝓕.f y : ℂ) ^ 2 * Complex.I_sq

lemma norm_ξ_le (y : R3) : ‖𝓕.ξ y‖ ≤ ‖y‖ := by
  have h : ‖𝓕.ξ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [ξ_eq, Complex.sq_norm, Complex.normSq_add_mul_I, 𝓕.norm_sq_eq y]
    nlinarith [sq_nonneg (inner ℝ 𝓕.n y)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_η_le (y : R3) : ‖𝓕.η y‖ ≤ ‖y‖ := by
  have h : ‖𝓕.η y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [η_eq, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.sq_norm,
      Complex.normSq_add_mul_I, 𝓕.norm_sq_eq y]
    nlinarith [sq_nonneg (inner ℝ 𝓕.n y)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_t_le (y : R3) : ‖𝓕.t y‖ ≤ ‖y‖ := by
  have h : ‖𝓕.t y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [t_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, 𝓕.norm_sq_eq y]
    nlinarith [sq_nonneg (inner ℝ 𝓕.e y), sq_nonneg (inner ℝ 𝓕.f y)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_mono_le (i j k : ℕ) (y : R3) : ‖𝓕.mono i j k y‖ ≤ ‖y‖ ^ (i + j + k) := by
  rw [mono, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, pow_add, pow_add]
  gcongr
  · exact 𝓕.norm_ξ_le y
  · exact 𝓕.norm_η_le y
  · exact 𝓕.norm_t_le y

/-! ## Derivatives -/

lemma contDiff_linearForm (v : Fin 3 → ℂ) : ContDiff ℝ ∞ (linearForm v) := by
  unfold linearForm
  refine ContDiff.sum fun a _ => contDiff_const.mul ?_
  exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff

lemma partialDeriv_linearForm (v : Fin 3 → ℂ) (a : Fin 3) (y : R3) :
    partialDeriv a (linearForm v) y = v a := by
  have h : HasFDerivAt (linearForm v)
      (∑ b, v b • (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) b))) y := by
    unfold linearForm
    refine HasFDerivAt.fun_sum fun b _ => HasFDerivAt.const_mul ?_ (v b)
    exact (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) b)).hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [apply_ite Complex.ofReal]

lemma contDiff_mono (i j k : ℕ) : ContDiff ℝ ∞ (𝓕.mono i j k) :=
  (((contDiff_linearForm _).pow i).mul ((contDiff_linearForm _).pow j)).mul
    ((contDiff_linearForm _).pow k)

lemma partialDeriv_pow {g : R3 → ℂ} (hg : ContDiff ℝ ∞ g) (m : ℕ) (a : Fin 3) (y : R3) :
    partialDeriv a (fun y => g y ^ m) y = m * g y ^ (m - 1) * partialDeriv a g y := by
  have h := (hg.differentiable (by simp) y).hasFDerivAt.pow m
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv]

lemma partialDeriv_mulC {g h : R3 → ℂ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (a : Fin 3)
    (y : R3) : partialDeriv a (fun y => g y * h y) y =
      partialDeriv a g y * h y + g y * partialDeriv a h y := by
  have h := (hg.differentiable (by simp) y).hasFDerivAt.fun_mul
    (hh.differentiable (by simp) y).hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp [partialDeriv]
  ring

lemma partialDeriv_mono (i j k : ℕ) (a : Fin 3) (y : R3) : partialDeriv a (𝓕.mono i j k) y =
    i * 𝓕.ζ a * 𝓕.mono (i - 1) j k y + j * 𝓕.ζ' a * 𝓕.mono i (j - 1) k y +
      k * 𝓕.n a * 𝓕.mono i j (k - 1) y := by
  have h1 : ContDiff ℝ ∞ 𝓕.ξ := contDiff_linearForm _
  have h2 : ContDiff ℝ ∞ 𝓕.η := contDiff_linearForm _
  have h3 : ContDiff ℝ ∞ 𝓕.t := contDiff_linearForm _
  have h4 : partialDeriv a 𝓕.ξ y = 𝓕.ζ a := partialDeriv_linearForm _ a y
  have h5 : partialDeriv a 𝓕.η y = 𝓕.ζ' a := partialDeriv_linearForm _ a y
  have h6 : partialDeriv a 𝓕.t y = 𝓕.n a := partialDeriv_linearForm _ a y
  have h : 𝓕.mono i j k = fun y => (fun y => 𝓕.ξ y ^ i * 𝓕.η y ^ j) y * 𝓕.t y ^ k := rfl
  rw [h, partialDeriv_mulC ((h1.pow i).mul (h2.pow j)) (h3.pow k),
    partialDeriv_mulC (h1.pow i) (h2.pow j), partialDeriv_pow h1, partialDeriv_pow h2,
    partialDeriv_pow h3, h4, h5, h6]
  simp only [mono]
  ring

lemma sum_real (u v : R3) : ∑ a, (u a : ℂ) * v a = (inner ℝ u v : ℝ) := by
  simp [PiLp.inner_apply, mul_comm]

lemma sum_ζ_ζ : ∑ a, 𝓕.ζ a * 𝓕.ζ a = 0 := by
  have h : ∀ a, 𝓕.ζ a * 𝓕.ζ a =
      𝓕.e a * 𝓕.e a - 𝓕.f a * 𝓕.f a + 2 * Complex.I * (𝓕.e a * 𝓕.f a) := fun a => by
    rw [ζ]; linear_combination (𝓕.f a : ℂ) ^ 2 * Complex.I_sq
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_real]
  simp [𝓕.norm_e, 𝓕.norm_f, 𝓕.inner_ef]

lemma sum_ζ'_ζ' : ∑ a, 𝓕.ζ' a * 𝓕.ζ' a = 0 := by
  have h : ∀ a, 𝓕.ζ' a * 𝓕.ζ' a =
      𝓕.e a * 𝓕.e a - 𝓕.f a * 𝓕.f a - 2 * Complex.I * (𝓕.e a * 𝓕.f a) := fun a => by
    rw [ζ']; linear_combination (𝓕.f a : ℂ) ^ 2 * Complex.I_sq
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_real]
  simp [𝓕.norm_e, 𝓕.norm_f, 𝓕.inner_ef]

lemma sum_ζ_ζ' : ∑ a, 𝓕.ζ a * 𝓕.ζ' a = 2 := by
  have h : ∀ a, 𝓕.ζ a * 𝓕.ζ' a = 𝓕.e a * 𝓕.e a + 𝓕.f a * 𝓕.f a := fun a => by
    rw [ζ, ζ']; linear_combination -(𝓕.f a : ℂ) ^ 2 * Complex.I_sq
  simp only [h, Finset.sum_add_distrib, sum_real]
  simp [𝓕.norm_e, 𝓕.norm_f]
  norm_num

lemma sum_ζ_n : ∑ a, 𝓕.ζ a * 𝓕.n a = 0 := by
  have h : ∀ a, 𝓕.ζ a * 𝓕.n a = 𝓕.e a * 𝓕.n a + Complex.I * (𝓕.f a * 𝓕.n a) := fun a => by
    rw [ζ]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_real]
  simp [𝓕.inner_en, 𝓕.inner_fn]

lemma sum_ζ'_n : ∑ a, 𝓕.ζ' a * 𝓕.n a = 0 := by
  have h : ∀ a, 𝓕.ζ' a * 𝓕.n a = 𝓕.e a * 𝓕.n a - Complex.I * (𝓕.f a * 𝓕.n a) := fun a => by
    rw [ζ']; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_real]
  simp [𝓕.inner_en, 𝓕.inner_fn]

lemma sum_n_n : ∑ a, (𝓕.n a : ℂ) * 𝓕.n a = 1 := by
  rw [sum_real]; simp [𝓕.norm_n]

/-- `y · ∇X = m X` for a monomial `X` of degree `m`. -/
lemma sum_mul_partialDeriv_mono (i j k : ℕ) (y : R3) :
    ∑ a, (y a : ℂ) * partialDeriv a (𝓕.mono i j k) y = (i + j + k) * 𝓕.mono i j k y := by
  have h : ∀ a, (y a : ℂ) * partialDeriv a (𝓕.mono i j k) y =
      i * 𝓕.mono (i - 1) j k y * (𝓕.ζ a * y a) + j * 𝓕.mono i (j - 1) k y * (𝓕.ζ' a * y a) +
        k * 𝓕.mono i j (k - 1) y * (𝓕.n a * y a) := fun a => by
    rw [partialDeriv_mono]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  change _ * 𝓕.ξ y + _ * 𝓕.η y + _ * 𝓕.t y = _
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;>
    simp [mono, pow_succ] <;> ring

/-- `Δ (ξ^i η^j t^k) = 4 i j ξ^(i-1) η^(j-1) t^k + k (k-1) ξ^i η^j t^(k-2)`. -/
lemma laplacian_mono (i j k : ℕ) (y : R3) : Δ (𝓕.mono i j k) y =
    4 * i * j * 𝓕.mono (i - 1) (j - 1) k y + k * (k - 1) * 𝓕.mono i j (k - 2) y := by
  rw [laplacian_eq_sum_partialDeriv (𝓕.contDiff_mono i j k)]
  have hd : ∀ (c : ℂ) i j k, ContDiff ℝ ∞ fun y => c * 𝓕.mono i j k y := fun c i j k =>
    contDiff_const.mul (𝓕.contDiff_mono i j k)
  have hdc : ∀ (c : ℂ) i j k a, partialDeriv a (fun y => c * 𝓕.mono i j k y) y =
      c * partialDeriv a (𝓕.mono i j k) y := fun c i j k a => by
    rw [partialDeriv_mulC contDiff_const (𝓕.contDiff_mono i j k)]
    simp [partialDeriv]
  have h : ∀ a, partialDeriv a (partialDeriv a (𝓕.mono i j k)) y =
      i * (i - 1 : ℕ) * 𝓕.mono (i - 1 - 1) j k y * (𝓕.ζ a * 𝓕.ζ a) +
      j * (j - 1 : ℕ) * 𝓕.mono i (j - 1 - 1) k y * (𝓕.ζ' a * 𝓕.ζ' a) +
      k * (k - 1 : ℕ) * 𝓕.mono i j (k - 1 - 1) y * (𝓕.n a * 𝓕.n a) +
      2 * i * j * 𝓕.mono (i - 1) (j - 1) k y * (𝓕.ζ a * 𝓕.ζ' a) +
      2 * i * k * 𝓕.mono (i - 1) j (k - 1) y * (𝓕.ζ a * 𝓕.n a) +
      2 * j * k * 𝓕.mono i (j - 1) (k - 1) y * (𝓕.ζ' a * 𝓕.n a) := fun a => by
    have h1 : partialDeriv a (𝓕.mono i j k) = fun y =>
        (i * 𝓕.ζ a * 𝓕.mono (i - 1) j k y + j * 𝓕.ζ' a * 𝓕.mono i (j - 1) k y) +
        k * 𝓕.n a * 𝓕.mono i j (k - 1) y := funext fun y => 𝓕.partialDeriv_mono i j k a y
    have hd' : ∀ (c : ℂ) i j k, DifferentiableAt ℝ (fun y => c * 𝓕.mono i j k y) y :=
      fun c i j k => (hd c i j k).differentiable (by simp) y
    rw [h1, partialDeriv_add (f := fun y => i * 𝓕.ζ a * 𝓕.mono (i - 1) j k y +
        j * 𝓕.ζ' a * 𝓕.mono i (j - 1) k y) ((hd' _ _ _ _).add (hd' _ _ _ _)) (hd' _ _ _ _),
      partialDeriv_add (hd' _ _ _ _) (hd' _ _ _ _), hdc, hdc, hdc, partialDeriv_mono,
      partialDeriv_mono, partialDeriv_mono]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ζ_ζ, sum_ζ'_ζ', sum_ζ_ζ', sum_ζ_n,
    sum_ζ'_n, sum_n_n]
  rcases k with _ | k <;> simp <;> ring

end Frame

end MolecularGround
