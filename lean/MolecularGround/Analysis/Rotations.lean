module

public import MolecularGround.Analysis.SoftForm
public import MolecularGround.Analysis.RootLevel

/-!
# Rotations of the whole picture

A rotation moves all electrons (`turn`). The Taylor series of a function that is moved together with
the picture stay the same (`taylorAt_map`). The rotations about one axis are the matrices
`B₋₁ / t + B₀ + t B₁` for complex numbers `t` on a circle (`turnAbout_apply`).
-/

open Filter Topology MvPowerSeries TopologicalSpace
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- The Taylor series do not change when the function, the point and the vectors are moved. -/
theorem taylorAt_map {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] {U : Opens E} {U' : Opens E'}
    (T : E →L[ℝ] E') {w : ι → E} {x : E} (hx : x ∈ U) (hx' : T x ∈ U') {f : smoothRing U}
    {f' : smoothRing U'} (h : ∀ᶠ y in 𝓝 x, f'.1 (T y) = f.1 y) :
    taylorAt (fun a => T (w a)) (T x) f' = taylorAt w x f := by
  refine sub_eq_zero.1 (eq_zero_of_pderiv_mem
    (N := {u | ∃ (f : smoothRing U) (f' : smoothRing U'), (∀ᶠ y in 𝓝 x, f'.1 (T y) = f.1 y) ∧
      u = taylorAt (fun a => T (w a)) (T x) f' - taylorAt w x f}) ?_ ?_ ⟨f, f', h, rfl⟩)
  · rintro _ ⟨f, f', hf, rfl⟩
    rw [map_sub, constantCoeff_taylorAt, constantCoeff_taylorAt, hf.self_of_nhds, sub_self]
  · rintro _ ⟨f, f', hf, rfl⟩ a
    refine ⟨smoothDeriv (w a) f, smoothDeriv (T (w a)) f', ?_, by
      rw [map_sub, pderiv_taylorAt, pderiv_taylorAt]⟩
    filter_upwards [hf.eventually_nhds, U.isOpen.mem_nhds hx,
      (U'.isOpen.preimage T.continuous).mem_nhds hx'] with y h1 h2 h3
    rw [smoothDeriv_apply _ _ h2, smoothDeriv_apply _ _ h3, ← Filter.EventuallyEq.fderiv_eq h1]
    exact (congrArg (fun L : E →L[ℝ] ℂ => L (w a)) (HasFDerivAt.comp y
      (differentiableAt_of_mem f' h3).hasFDerivAt T.hasFDerivAt).fderiv).symm

variable {k : ℕ}

/-- The electrons at the positions `O x_i`. -/
def turn (O : R3 ≃ₗᵢ[ℝ] R3) : Config k ≃ₗᵢ[ℝ] Config k where
  toFun X := WithLp.toLp 2 fun q => O (pos X q.1) q.2
  invFun X := WithLp.toLp 2 fun q => O.symm (pos X q.1) q.2
  map_add' X Y := by
    ext q
    exact congrArg (fun v : R3 => v q.2) (map_add O (pos X q.1) (pos Y q.1))
  map_smul' c X := by
    ext q
    exact congrArg (fun v : R3 => v q.2) (map_smul O c (pos X q.1))
  left_inv X := by
    ext q
    exact congrArg (fun v : R3 => v q.2) (O.symm_apply_apply (pos X q.1))
  right_inv X := by
    ext q
    exact congrArg (fun v : R3 => v q.2) (O.apply_symm_apply (pos X q.1))
  norm_map' X := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← sum_norm_pos_sq, ← sum_norm_pos_sq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (O.norm_map (pos X i))

theorem pos_turn (O : R3 ≃ₗᵢ[ℝ] R3) (X : Config k) (i : Fin k) :
    pos (turn O X) i = O (pos X i) := rfl

theorem tendsto_turn {α : Type*} {l : Filter α} {O : α → R3 ≃ₗᵢ[ℝ] R3} {O' : R3 ≃ₗᵢ[ℝ] R3}
    (h : ∀ x, Tendsto (fun a => O a x) l (𝓝 (O' x))) (X : Config k) :
    Tendsto (fun a => turn (O a) X) l (𝓝 (turn O' X)) := by
  refine (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    (tendsto_pi_nhds.2 fun q => ?_) |>.trans_eq rfl
  exact ((PiLp.continuous_apply 2 _ q.2).tendsto _).comp (h (pos X q.1))

/-- Rotations near the identity that move one unit vector to every direction close to it. -/
theorem exists_turn_to {n₀ : R3} (hn₀ : ‖n₀‖ = 1) : ∃ O : R3 → R3 ≃ₗᵢ[ℝ] R3,
    (∀ᶠ n in 𝓝 n₀, O n n₀ = ‖n‖⁻¹ • n) ∧ ∀ x, Tendsto (fun n => O n x) (𝓝 n₀) (𝓝 x) := by
  let u : R3 → R3 := fun n => n₀ + ‖n‖⁻¹ • n
  have h0 : n₀ ≠ 0 := fun h => by simp [h] at hn₀
  have hu : ContinuousAt u n₀ := continuousAt_const.add
    ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul continuousAt_id)
  have hu0 : u n₀ = (2 : ℝ) • n₀ := by simp [u, hn₀, two_smul]
  refine ⟨fun n => (ℝ ∙ n₀).reflection.trans (ℝ ∙ u n).reflection, ?_, fun x => ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds h0] with n hn
    have h1 : ‖n₀‖ = ‖-(‖n‖⁻¹ • n)‖ := by
      rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn), hn₀]
    have h2 := Submodule.reflection_sub h1
    rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at h2
    rw [LinearIsometryEquiv.trans_apply,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self n₀)]
    exact h2
  · let y := (ℝ ∙ n₀).reflection x
    have h1 : ContinuousAt (fun n => 2 • (inner ℝ (u n) y / ‖u n‖ ^ 2) • u n - y) n₀ :=
      ((((hu.inner continuousAt_const).div (hu.norm.pow 2) (by simp [hu0, h0])).smul
        hu).const_smul 2).sub continuousAt_const
    have h2 : 2 • (inner ℝ (u n₀) y / ‖u n₀‖ ^ 2) • u n₀ - y = x := by
      rw [← Submodule.reflection_reflection (ℝ ∙ n₀) x, Submodule.reflection_singleton_apply, hu0,
        inner_smul_left, norm_smul, hn₀, smul_smul]
      norm_num
      congr 2
      ring_nf
      rfl
    have h3 : Tendsto (fun n => 2 • (inner ℝ (u n) y / ‖u n‖ ^ 2) • u n - y) (𝓝 n₀) (𝓝 x) :=
      h1.tendsto.trans_eq (congrArg _ h2)
    refine h3.congr fun n => ?_
    rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_singleton_apply]
    rfl

/-! ### Rotations about one axis -/

/-- The rotation by the angle `u` about the third axis. -/
def planeTurn (u : ℝ) : R3 →ₗᵢ[ℝ] R3 where
  toFun x := !₂[Real.cos u * x 0 - Real.sin u * x 1, Real.sin u * x 0 + Real.cos u * x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change (Real.cos u * x 0 - Real.sin u * x 1) ^ 2 + (Real.sin u * x 0 + Real.cos u * x 1) ^ 2 +
      x 2 ^ 2 = _
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq u

/-- The rotation by the angle `u` about the last vector of the orthonormal basis `b`, followed by
the map that takes `b` to `b'`. -/
def turnAbout (b b' : OrthonormalBasis (Fin 3) ℝ R3) (u : ℝ) : R3 ≃ₗᵢ[ℝ] R3 :=
  (b.repr.trans ((planeTurn u).toLinearIsometryEquiv rfl)).trans b'.repr.symm

/-- The vector `b₀ + i s b₁`, for `s = ±1`. -/
def rootVector (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ) (j : Fin 3) : ℂ :=
  b 0 j + s * b 1 j * Complex.I

/-- The matrices of the maps `turnAbout`: they take the two vectors `b₀ ± i s b₁` to
`(t / τ)^{±1} (b'₀ ± i s b'₁)`. -/
def turnMatrix (b b' : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ) (τ : ℂ) :
    ℤ → Matrix (Fin 3) (Fin 3) ℂ := fun r j l =>
  if r = 1 then τ⁻¹ / 2 * rootVector b' s j * rootVector b (-s) l
  else if r = -1 then τ / 2 * rootVector b' (-s) j * rootVector b s l
  else b' 2 j * b 2 l

variable {b b' : OrthonormalBasis (Fin 3) ℝ R3} {s : ℝ}

theorem turnAbout_apply (hs : s ^ 2 = 1) {τ : ℂ} (hτ : τ ≠ 0) (u : ℝ) (x : R3) (j : Fin 3) :
    (turnAbout b b' u x j : ℂ) = ∑ l, Rays.tMatrix (turnMatrix b b' s τ)
      (τ * Complex.exp (-(s * u * Complex.I))) j l * x l := by
  have h1 : ∀ i, b.repr x i = ∑ l, b i l * x l := fun i => by
    rw [b.repr_apply_apply, PiLp.inner_apply]
    simp [mul_comm]
  have h2 : turnAbout b b' u x = ∑ i, planeTurn u (b.repr x) i • b' i := (b'.sum_repr_symm _).symm
  have h3 : turnAbout b b' u x j = (Real.cos u * b.repr x 0 - Real.sin u * b.repr x 1) * b' 0 j +
      (Real.sin u * b.repr x 0 + Real.cos u * b.repr x 1) * b' 1 j + b.repr x 2 * b' 2 j := by
    rw [h2, Fin.sum_univ_three]
    rfl
  let p : Fin 3 → ℂ := fun i => ∑ l, (b i l : ℂ) * x l
  have hp : ∀ i, ((b.repr x i : ℝ) : ℂ) = p i := fun i => by
    rw [h1]
    push_cast
    rfl
  have h4 : ∀ s : ℝ, ∑ l, rootVector b s l * x l = p 0 + s * p 1 * Complex.I := fun s => by
    simp only [rootVector, add_mul, Finset.sum_add_distrib, p, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  have hI : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := rfl
  have h5 : ∀ t : ℂ, ∑ l, Rays.tMatrix (turnMatrix b b' s τ) t j l * x l =
      t⁻¹ * (τ / 2 * rootVector b' (-s) j * (p 0 + s * p 1 * Complex.I)) + b' 2 j * p 2 +
        t * (τ⁻¹ / 2 * rootVector b' s j * (p 0 + (-s : ℝ) * p 1 * Complex.I)) := fun t => by
    rw [← h4, ← h4]
    simp only [Rays.tMatrix, hI, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
      p, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [turnMatrix]
    ring
  have h6 : ∀ v : ℝ, v ^ 2 = 1 → Complex.exp (v * u * Complex.I) =
      Complex.cos u + v * Complex.sin u * Complex.I := fun v hv => by
    rw [Complex.exp_mul_I]
    rcases mul_self_eq_one_iff.1 ((pow_two v).symm.trans hv) with rfl | rfl <;> simp
  have h7 : Complex.exp (-(s * u * Complex.I)) =
      Complex.cos u - s * Complex.sin u * Complex.I := by
    have h := h6 (-s) (by rw [neg_sq, hs])
    push_cast at h
    rw [show -(s * u * Complex.I) = -s * u * Complex.I by ring, h]
    ring
  have hs' : (s * Complex.I) ^ 2 = -1 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs, Complex.ofReal_one, one_mul]
  rw [h5, h3, mul_inv, ← Complex.exp_neg, neg_neg, h6 s hs, h7]
  push_cast
  rw [hp, hp, hp, rootVector, rootVector]
  push_cast
  linear_combination (Complex.cos u * b' 1 j * p 1 - Complex.sin u * b' 0 j * p 1 +
    Complex.sin u * b' 1 j * p 0) * hs' - (Complex.cos u * b' 0 j * p 0 + (s * Complex.I) ^ 2 *
      (Complex.sin u * b' 0 j * p 1 - Complex.cos u * b' 1 j * p 1 -
        Complex.sin u * b' 1 j * p 0)) * mul_inv_cancel₀ hτ

theorem tendsto_turnAbout (b : OrthonormalBasis (Fin 3) ℝ R3) (O : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    Tendsto (fun u => turnAbout b (b.map O) u x) (𝓝 0) (𝓝 (O x)) := by
  have h : Continuous fun u => turnAbout b (b.map O) u x := by
    refine (b.map O).repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  refine (h.tendsto 0).trans_eq (congrArg _ ?_)
  have h1 : planeTurn 0 (b.repr x) = b.repr x := by
    ext i
    fin_cases i <;> simp [planeTurn]
  change (b.map O).repr.symm (planeTurn 0 (b.repr x)) = O x
  rw [h1, LinearIsometryEquiv.symm_apply_eq]
  ext i
  rw [b.repr_apply_apply, (b.map O).repr_apply_apply, b.map_apply, O.inner_map_map]

end MolecularGround
