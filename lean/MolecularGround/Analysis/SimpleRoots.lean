module

public import MolecularGround.Analysis.RotatedSolutions

/-!
# A good direction gives a simple root

Let `v i` be the position of tag `i`, and let `g i` be the gradient of the phase in this position.
The point `z v i + g i` of the ray is a null vector for two complex numbers `z`. In a good direction
(`IsGoodPoint`) no other tag and no difference of two tags is a null vector at the same `z`. Then
the conditions of the equation at a root hold (`exists_isSimpleRoot`).
-/

open Filter Topology MvPowerSeries TopologicalSpace
open scoped ContDiff ComplexConjugate Gradient

@[expose] public noncomputable section

namespace MolecularGround

/-- The square of the vector `z v + g`. -/
def lineSq (v g : R3) (z : ℂ) : ℂ := ∑ j, (z * v j + g j) ^ 2

/-- The vectors `v i₀` and `g i₀` are independent, and where `z v i₀ + g i₀` is a null vector, the
corresponding vectors of the other tags and of the pairs of tags are not. -/
structure IsGoodPoint {k : ℕ} (v g : Fin k → R3) (i₀ : Fin k) : Prop where
  independent : LinearIndependent ℝ ![v i₀, g i₀]
  other : ∀ z, lineSq (v i₀) (g i₀) z = 0 → ∀ i ≠ i₀, lineSq (v i) (g i) z ≠ 0
  pair : ∀ z, lineSq (v i₀) (g i₀) z = 0 → ∀ i j, i < j → lineSq (v i - v j) (g i - g j) z ≠ 0

/-! ### The two null vectors -/

section RootVector

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {s : ℝ}

theorem sum_basis_mul (b : OrthonormalBasis (Fin 3) ℝ R3) (i i' : Fin 3) :
    ∑ j, (b i j : ℂ) * b i' j = if i = i' then 1 else 0 := by
  have h := b.inner_eq_ite i i'
  rw [PiLp.inner_apply] at h
  have h1 := congrArg Complex.ofReal h
  rw [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem sum_rootVector_mul (b : OrthonormalBasis (Fin 3) ℝ R3) (s : ℝ) (i : Fin 3) :
    ∑ j, rootVector b s j * b i j =
      (if 0 = i then 1 else 0) + s * Complex.I * if 1 = i then 1 else 0 := by
  rw [← sum_basis_mul b, ← sum_basis_mul b, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [rootVector]; ring

theorem sum_rootVector_mul_rootVector (b : OrthonormalBasis (Fin 3) ℝ R3) (s s' : ℝ) :
    ∑ j, rootVector b s j * rootVector b s' j = 1 - s * s' := by
  have h : ∀ j, rootVector b s j * rootVector b s' j =
      rootVector b s j * b 0 j + s' * Complex.I * (rootVector b s j * b 1 j) := fun j => by
    rw [rootVector, rootVector]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rootVector_mul]
  simp
  linear_combination s * s' * Complex.I_sq

/-- An orthonormal basis for two independent vectors. -/
theorem exists_frame {v g : R3} (h : LinearIndependent ℝ ![v, g]) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ R3) (α β ρ : ℝ), α ≠ 0 ∧ ρ ≠ 0 ∧ v = α • b 1 ∧
      g = β • b 1 + ρ • b 0 := by
  rw [LinearIndependent.pair_iff] at h
  have hv : v ≠ 0 := fun h0 => one_ne_zero (h 1 0 (by simp [h0])).1
  let f := ‖v‖⁻¹ • v
  have hf : ‖f‖ = 1 := norm_smul_inv_norm hv
  let g' := g - inner ℝ f g • f
  have hg' : g' ≠ 0 := fun h0 => one_ne_zero (h (-(inner ℝ f g * ‖v‖⁻¹)) 1 (by
    rw [← h0, one_smul, neg_smul, mul_smul, neg_add_eq_sub])).2
  have hfg : inner ℝ f g' = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf]
    ring
  let e := ‖g'‖⁻¹ • g'
  have he : ‖e‖ = 1 := norm_smul_inv_norm hg'
  have hef : inner ℝ e f = 0 := by
    rw [inner_smul_left, real_inner_comm, hfg, mul_zero]
  have ho : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![e, f, 0]) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl | rfl⟩
      exacts [he, hf]
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
      exacts [absurd rfl hij, hef, (real_inner_comm _ _).trans hef, absurd rfl hij]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = e := hb 0 (by simp)
  have h1 : b 1 = f := hb 1 (by simp)
  refine ⟨b, ‖v‖, inner ℝ f g, ‖g'‖, norm_ne_zero_iff.2 hv, norm_ne_zero_iff.2 hg', ?_, ?_⟩
  · rw [h1, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]
  · rw [h0, h1, smul_inv_smul₀ (norm_ne_zero_iff.2 hg'), add_sub_cancel]

end RootVector

/-! ### The series at one point -/

section Point

variable {k d : ℕ} {U : Opens (Config k)} {X₀ : Config k}
  {w : OrthonormalBasis (Fin d) ℝ (Config k)} {κ : Config k → ℝ} {R : Rays (Fin d)}

theorem conj_smoothDeriv {f : smoothRing U} (hf : ∀ X ∈ U, conj (f.1 X) = f.1 X) (v : Config k) :
    ∀ X ∈ U, conj ((smoothDeriv v f).1 X) = (smoothDeriv v f).1 X := fun X hX => by
  have h1 : (fun Y => conj (f.1 Y)) =ᶠ[𝓝 X] f.1 := by
    filter_upwards [U.isOpen.mem_nhds hX] with Y hY using hf Y hY
  rw [smoothDeriv_apply _ _ hX]
  conv_rhs => rw [← h1.fderiv_eq]
  exact (congrArg (fun L : Config k →L[ℝ] ℂ => L v) (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp
    X (differentiableAt_of_mem f hX).hasFDerivAt).fderiv)).symm

theorem sum_apply_mul_inner (w : OrthonormalBasis (Fin d) ℝ (Config k)) (Z : Config k)
    (q : Fin k × Fin 3) : ∑ a, w a q * inner ℝ (w a) Z = Z q := by
  conv_rhs => rw [← w.sum_repr Z]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, w.repr_apply_apply,
    mul_comm]

variable (hX₀ : X₀ ∈ U) (hκ : ContDiffOn ℝ ∞ κ U) (hV : R.V = coordSeries U X₀ w)
include hV

theorem constantCoeff_V (a : Fin d) : constantCoeff (R.V a) = (inner ℝ (w a) X₀ : ℝ) := by
  rw [hV, coordSeries, constantCoeff_taylorAt]
  exact smoothOf_apply (contDiff_const.inner ℝ contDiff_id).contDiffOn X₀

theorem constantCoeff_coordDir (i : Fin k) (j : Fin 3) :
    constantCoeff (R.coordDir (tagCoord w i j)) = (pos X₀ i j : ℂ) := by
  change _ = ((X₀ (i, j) : ℝ) : ℂ)
  rw [← sum_apply_mul_inner w X₀, Rays.coordDir, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, constantCoeff_C, Rays.ϑ, map_mul, map_mul, constantCoeff_C,
    MvPowerSeries.constantCoeff_inv, R.r_zero, constantCoeff_V hV, Complex.ofReal_mul, tagCoord]
  linear_combination (w a (i, j) : ℂ) * (inner ℝ (w a) X₀ : ℝ) * mul_inv_cancel₀ R.rate_ne

omit hV

variable (hκ' : R.κ = taylorAt w X₀ (smoothOf U κ))
include hX₀ hκ hκ'

theorem constantCoeff_pderiv_κ (a : Fin d) :
    constantCoeff (pderiv a R.κ) = (inner ℝ (w a) (∇ κ X₀) : ℝ) := by
  rw [hκ', pderiv_taylorAt, constantCoeff_taylorAt, smoothDeriv_apply _ _ hX₀]
  have h1 : (smoothOf U κ).1 = fun X => (κ X : ℂ) := funext (smoothOf_apply hκ)
  have h2 : HasFDerivAt κ (fderiv ℝ κ X₀) X₀ :=
    ((hκ.contDiffAt (U.isOpen.mem_nhds hX₀)).differentiableAt (by simp)).hasFDerivAt
  rw [h1, real_inner_comm, inner_gradient_left]
  exact congrArg (fun L : Config k →L[ℝ] ℂ => L (w a))
    (Complex.ofRealCLM.hasFDerivAt.comp X₀ h2).fderiv

theorem constantCoeff_coordDrift (i : Fin k) (j : Fin 3) :
    constantCoeff (R.coordDrift (tagCoord w i j)) = (pos (∇ κ X₀) i j : ℂ) := by
  change _ = ((∇ κ X₀ (i, j) : ℝ) : ℂ)
  rw [← sum_apply_mul_inner w (∇ κ X₀), Rays.coordDrift, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, constantCoeff_C, Rays.drift, map_mul, map_mul, constantCoeff_C, R.r_zero,
    constantCoeff_pderiv_κ hX₀ hκ hκ', Complex.ofReal_mul, tagCoord]
  linear_combination (w a (i, j) : ℂ) * (inner ℝ (w a) (∇ κ X₀) : ℝ) * inv_mul_cancel₀ R.rate_ne

theorem conj_pderiv_pderiv_κ (l a : Fin d) : conj (constantCoeff (pderiv l (pderiv a R.κ))) =
    constantCoeff (pderiv l (pderiv a R.κ)) := by
  rw [hκ', pderiv_taylorAt, pderiv_taylorAt, constantCoeff_taylorAt]
  refine conj_smoothDeriv (conj_smoothDeriv (fun X _ => ?_) _) _ X₀ hX₀
  rw [smoothOf_apply hκ, Complex.conj_ofReal]

/-- **A good direction gives a simple root.** -/
theorem exists_isSimpleRoot (hV : R.V = coordSeries U X₀ w) {D : ℝ} (hrate : R.rate = D)
    {i₀ : Fin k} (hgood : IsGoodPoint (pos X₀) (pos (∇ κ X₀)) i₀)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {α β ρ : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 0)
    (hv : pos X₀ i₀ = α • b 1) (hg : pos (∇ κ X₀) i₀ = β • b 1 + ρ • b 0) {s : ℝ}
    (hs : s ^ 2 = 1) :
    ∃ (z : MvPowerSeries (Fin d) ℂ) (hz : R.euler z = 0),
      (R.withPoint z hz).IsSimpleRoot (tagCoord w) i₀ ∧
      IsUnit ((R.withPoint z hz).matrixAt (0 : ℂ)).det ∧
      (∀ j, constantCoeff ((R.withPoint z hz).coordAt (tagCoord w i₀ j) (0 : ℂ)) =
        ρ * rootVector b s j) ∧
      constantCoeff ((R.withPoint z hz).sqDir (tagCoord w i₀)) =
        2 * (ρ * α * (s * Complex.I)) := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hs
  let x : ℂ := (ρ * (s * Complex.I) - β) / α
  have hP : ∀ i j, constantCoeff (R.coordDir (tagCoord w i j)) = (pos X₀ i j : ℂ) :=
    constantCoeff_coordDir hV
  have hQ : ∀ i j, constantCoeff (R.coordDrift (tagCoord w i j)) = (pos (∇ κ X₀) i j : ℂ) :=
    constantCoeff_coordDrift hX₀ hκ hκ'
  have hN : ∀ j, x * pos X₀ i₀ j + pos (∇ κ X₀) i₀ j = ρ * rootVector b s j := fun j => by
    rw [hv, hg]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add,
      rootVector]
    linear_combination (ρ * (s * Complex.I) - β) * b 1 j * div_mul_cancel₀ 1 hα'
  have hv' : ∀ j, (pos X₀ i₀ j : ℂ) = α * b 1 j := fun j => by rw [hv]; simp
  have hNsq : ∑ j, (ρ * rootVector b s j) ^ 2 = 0 := by
    simp only [mul_pow, ← Finset.mul_sum, pow_two (rootVector b s _), sum_rootVector_mul_rootVector]
    rw [← Complex.ofReal_mul, ← pow_two s, hs, Complex.ofReal_one, sub_self, mul_zero]
  have h0 : lineSq (pos X₀ i₀) (pos (∇ κ X₀) i₀) x = 0 := by
    rw [lineSq, ← hNsq]
    exact Finset.sum_congr rfl fun j _ => by rw [hN]
  have h1 : ∑ j, ρ * rootVector b s j * (pos X₀ i₀ j : ℂ) = ρ * α * (s * Complex.I) := by
    have h : ∀ j, ρ * rootVector b s j * (pos X₀ i₀ j : ℂ) =
        ρ * α * (rootVector b s j * b 1 j) := fun j => by rw [hv']; ring
    simp only [h, ← Finset.mul_sum, sum_rootVector_mul]
    simp
  have h2 : ∑ j, (pos X₀ i₀ j : ℂ) ^ 2 = α ^ 2 := by
    simp only [hv', mul_pow, ← Finset.mul_sum, pow_two (b 1 _ : ℂ), sum_basis_mul]
    simp
  obtain ⟨z, hz, hz0, hroot⟩ := R.exists_root (tagCoord w i₀) (x := x)
    (by simp only [hP, hQ]; exact h0) (by
      simp only [hP, hQ, hN, h1]
      exact mul_ne_zero (mul_ne_zero hρ' hα') (mul_ne_zero hs' Complex.I_ne_zero)) (by
      simp only [hP, h2]
      exact pow_ne_zero _ hα')
  let R' := R.withPoint z hz
  have hcoord : ∀ i j, constantCoeff (R'.coordAt (tagCoord w i j) (0 : ℂ)) =
      x * pos X₀ i j + pos (∇ κ X₀) i j := fun i j => by
    rw [Rays.coordAt_zero, map_add, map_mul, map_mul, constantCoeff_C, ← hP, ← hQ]
    change R.rate⁻¹ * constantCoeff z * constantCoeff (R.coordDir _) +
      constantCoeff (R.coordDrift _) = _
    rw [hz0, inv_mul_cancel_left₀ R.rate_ne]
  have hsq : ∀ i, constantCoeff (R'.sqAt (tagCoord w i) (0 : ℂ)) =
      lineSq (pos X₀ i) (pos (∇ κ X₀) i) x := fun i => by
    simp only [Rays.sqAt, map_sum, map_pow, hcoord]
    rfl
  have hdir : constantCoeff (R'.sqDir (tagCoord w i₀)) = 2 * (ρ * α * (s * Complex.I)) := by
    rw [Rays.sqDir, map_mul, map_sum, ← h1, map_ofNat]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_mul, hcoord, hN, ← hP]
    rfl
  refine ⟨z, hz, ⟨fun i j => ?_, hroot, ?_, fun i hi => ?_, fun i j hij => ?_⟩, ?_, fun j => ?_,
    hdir⟩
  · have h := sum_apply_mul_inner w (EuclideanSpace.single (i₀, j) 1) (i₀, i)
    have h' := congrArg Complex.ofReal h
    rw [Complex.ofReal_sum] at h'
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h'.trans ?_)
    · rw [EuclideanSpace.inner_single_right, Complex.ofReal_mul]
      simp [tagCoord]
    · simp [Prod.ext_iff, apply_ite Complex.ofReal]
  · rw [hdir]
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero (mul_ne_zero hρ' hα') (mul_ne_zero hs' Complex.I_ne_zero))
  · rw [hsq]
    exact hgood.other x h0 i hi
  · refine Eq.trans_ne ?_ (hgood.pair x h0 i j hij)
    have h : ∀ l, R'.coordAt ((tagCoord w i - tagCoord w j) l) (0 : ℂ) =
        R'.coordAt (tagCoord w i l) 0 - R'.coordAt (tagCoord w j l) 0 := fun l => by
      simp only [Rays.coordAt, ← Finset.sum_sub_distrib, ← sub_mul, ← map_sub, Pi.sub_apply]
    simp only [Rays.sqAt, map_sum, map_pow, lineSq]
    refine Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) ?_
    have h' := congrArg constantCoeff (h l)
    rw [map_sub, hcoord, hcoord] at h'
    refine h'.trans ?_
    simp only [PiLp.sub_apply, Complex.ofReal_sub]
    ring
  · refine R'.isUnit_det_matrixAt ?_ (fun a => ?_) (conj_pderiv_pderiv_κ hX₀ hκ hκ') ?_
    · change conj R.rate = R.rate
      rw [hrate, Complex.conj_ofReal]
    · change conj (constantCoeff (R.V a)) = constantCoeff (R.V a)
      rw [constantCoeff_V hV, Complex.conj_ofReal]
    · change conj (constantCoeff z) ≠ constantCoeff z
      rw [hz0, hrate, map_mul, Complex.conj_ofReal]
      intro h
      have h3 := mul_left_cancel₀ (hrate ▸ R.rate_ne) h
      simp only [x, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I] at h3
      rw [div_left_inj₀ hα'] at h3
      exact mul_ne_zero hρ' (mul_ne_zero hs' Complex.I_ne_zero) (by linear_combination -h3 / 2)
  · rw [hcoord, hN]

end Point

end MolecularGround
