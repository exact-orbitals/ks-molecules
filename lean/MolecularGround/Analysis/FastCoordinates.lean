module

public import MolecularGround.Analysis.SlowElectron
public import MolecularGround.Analysis.PartialDeriv
public import MolecularGround.Analysis.ComplexRadius
public import MolecularGround.Analysis.WeightedRegion

/-!
# Derivatives in the two radii

For functions of the distance `r` of the other electrons from the origin, the distance `s` of
electron `j` and the direction of the scaled configuration, this file has the partial derivatives
and their sums.
-/

open Set Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {x : Config n}

lemma contDiff_rescale (a b : ℝ) : ContDiff ℝ ∞ (rescale j a b) :=
  (rescaleL j a b).toContinuousLinearMap.contDiff

lemma contDiff_others : ContDiff ℝ ∞ (others j : Config n → Config n) := by
  have h1 : (others j : Config n → Config n) = rescale j 1 0 := by
    ext x p
    simp [rescale_apply, others_apply]
  rw [h1]
  exact contDiff_rescale 1 0

lemma contDiffAt_norm_others (hx : 0 < ‖others j x‖) :
    ContDiffAt ℝ ∞ (fun y : Config n => ‖others j y‖) x :=
  (contDiffAt_norm ℝ (norm_pos_iff.1 hx)).comp x contDiff_others.contDiffAt

lemma contDiffAt_norm_pos (hx : 0 < ‖pos x j‖) :
    ContDiffAt ℝ ∞ (fun y : Config n => ‖pos y j‖) x :=
  (contDiffAt_norm ℝ (norm_pos_iff.1 hx)).comp x (posL j).contDiff.contDiffAt

lemma hasDerivAt_norm_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E}
    (hu : 0 < ‖u‖) (v : E) : HasDerivAt (fun t : ℝ => ‖u + t • v‖) (⟪u, v⟫_ℝ / ‖u‖) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h2 := h1.norm_sq.sqrt (by simpa using hu.ne')
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at h2
  exact h2.congr_deriv (by field_simp)

/-- The derivative of the first radius along a coordinate line. -/
lemma hasDerivAt_norm_others (hx : 0 < ‖others j x‖) (p : Fin n × Fin 3) :
    HasDerivAt (fun t : ℝ => ‖others j (x + t • EuclideanSpace.single p 1)‖)
      (others j x p / ‖others j x‖) 0 := by
  have h1 := hasDerivAt_norm_line hx (others j (EuclideanSpace.single p 1))
  have h2 : ∀ t : ℝ, others j (x + t • EuclideanSpace.single p 1) =
      others j x + t • others j (EuclideanSpace.single p 1) := fun t => by
    ext k
    simp only [others_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [h2]
  refine h1.congr_deriv ?_
  congr 1
  have h3 : ⟪others j x, others j (EuclideanSpace.single p 1)⟫_ℝ =
      ⟪others j x, EuclideanSpace.single p 1⟫_ℝ := by
    conv_rhs => rw [← others_add_block (j := j) (EuclideanSpace.single p (1 : ℝ)), inner_add_right,
      inner_others_block, add_zero]
  rw [h3, EuclideanSpace.inner_single_right]
  simp

lemma hasDerivAt_norm_pos (hx : 0 < ‖pos x j‖) (p : Fin n × Fin 3) :
    HasDerivAt (fun t : ℝ => ‖pos (x + t • EuclideanSpace.single p 1) j‖)
      (block j x p / ‖pos x j‖) 0 := by
  have h1 := hasDerivAt_norm_line hx (pos (EuclideanSpace.single p (1 : ℝ)) j)
  refine h1.congr_deriv ?_
  congr 1
  have h3 : ⟪pos x j, pos (EuclideanSpace.single p (1 : ℝ)) j⟫_ℝ =
      ⟪block j x, EuclideanSpace.single p 1⟫_ℝ := by
    rw [inner_of_single fun i hi => pos_block_of_ne hi x, pos_block_self]
  rw [h3, EuclideanSpace.inner_single_right]
  simp

lemma sum_others_sq (x : Config n) : ∑ p, others j x p * others j x p = ‖others j x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ => (sq _).symm

lemma sum_block_sq (x : Config n) : ∑ p, block j x p * block j x p = ‖pos x j‖ ^ 2 := by
  rw [← norm_block, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun p _ => (sq _).symm

lemma others_mul_block (x : Config n) (p : Fin n × Fin 3) : others j x p * block j x p = 0 := by
  rw [others_apply, block_apply]
  split_ifs <;> simp

lemma apply_eq (x : Config n) (p : Fin n × Fin 3) : x p = others j x p + block j x p := by
  rw [others_apply, block_apply]
  split_ifs <;> simp

/-- A field with one coefficient for each of the two parts. -/
lemma sum_field_sq (x : Config n) (α β : ℝ) :
    ∑ p, (α * others j x p + β * block j x p) ^ 2 =
      α ^ 2 * ‖others j x‖ ^ 2 + β ^ 2 * ‖pos x j‖ ^ 2 := by
  rw [← sum_others_sq, ← sum_block_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by linear_combination 2 * α * β * others_mul_block x p

/-- The derivative of the field along the configuration itself. -/
lemma sum_mul_field (x : Config n) (α β : ℝ) :
    ∑ p, x p * (α * others j x p + β * block j x p) =
      α * ‖others j x‖ ^ 2 + β * ‖pos x j‖ ^ 2 := by
  rw [← sum_others_sq, ← sum_block_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [apply_eq (j := j) x p]
  linear_combination (α + β) * others_mul_block x p

lemma sum_sq_partialDeriv_le {f : Config n → ℝ} {M : ℝ} (h : ‖fderiv ℝ f x‖ ≤ M) :
    ∑ p, partialDeriv p f x ^ 2 ≤ M ^ 2 := by
  have h1 : ∑ p, partialDeriv p f x ^ 2 = ‖gradient f x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ => by rw [gradient_apply]
  have h2 : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [h1, h2]
  gcongr

/-- The derivative of a complex field along the configuration itself. -/
lemma sum_mul_field_complex (x : Config n) (α β : ℂ) :
    ∑ p, (x p : ℂ) * (α * others j x p + β * block j x p) =
      α * (‖others j x‖ : ℂ) ^ 2 + β * (‖pos x j‖ : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← sum_others_sq, ← sum_block_sq,
    Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (others j x p : ℂ) * block j x p = 0 := by exact_mod_cast others_mul_block x p
  rw [apply_eq (j := j) x p]
  push_cast
  linear_combination (α + β) * h1

/-! ### The complex radius -/

lemma hasDerivAt_complexRadius_right {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    HasDerivAt (fun s : ℝ => complexRadius w s) (s / complexRadius w s) s := by
  have h1 : HasDerivAt (fun s : ℝ => w ^ 2 + (s : ℂ) ^ 2) (2 * s) s := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).pow 2).const_add (w ^ 2)
  have h2 := ((h1.clog_real (sq_add_sq_mem_slitPlane hw s)).div_const 2).cexp
  refine h2.congr_deriv ?_
  have h3 := complexRadius_sq hw s
  have h4 : complexRadius w s ≠ 0 := fun h => by
    have := complexRadius_re_pos hw s
    simp [h] at this
  change complexRadius w s * (2 * s / (w ^ 2 + (s : ℂ) ^ 2) / 2) = _
  rw [← h3]
  field_simp

lemma contDiffAt_complexRadius_right {w : ℂ} (hw : 0 < w.re) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun s : ℝ => complexRadius w s) s := by
  have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => w ^ 2 + (s : ℂ) ^ 2) s :=
    contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.pow 2)
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => Complex.log (w ^ 2 + (s : ℂ) ^ 2)) s :=
    ContDiffAt.comp (g := Complex.log) s
      ((Complex.contDiffAt_log (sq_add_sq_mem_slitPlane hw s)).restrict_scalars ℝ) h1
  exact (h2.div_const 2).cexp

/-- The complex radius at the scale `e`, divided by the distance of the other electrons. -/
def fastAngle (j : Fin n) (e : ℂ) (x : Config n) : ℂ :=
  complexRadius e (‖pos x j‖ / ‖others j x‖)

/-- The complex radius at the scale `e`. -/
def fastRadius (j : Fin n) (e : ℂ) (x : Config n) : ℂ := ‖others j x‖ * fastAngle j e x

/-- The exponent of the leading term: the ratio of the two distances times a logarithm. -/
def fastLog (j : Fin n) (r₀ : ℝ) (x : Config n) : ℝ :=
  ‖others j x‖ / ‖pos x j‖ * Real.log (‖others j x‖ / r₀)

section Derivatives

variable {e : ℂ} {r₀ : ℝ} (h0 : 0 < e.re) (hr : 0 < ‖others j x‖) (hs : 0 < ‖pos x j‖)

include h0 in
lemma fastAngle_ne_zero : fastAngle j e x ≠ 0 := fun h => by
  have := complexRadius_re_pos h0 (‖pos x j‖ / ‖others j x‖)
  rw [fastAngle] at h
  simp [h] at this

include h0 hr hs

lemma contDiffAt_fastAngle : ContDiffAt ℝ ∞ (fastAngle j e) x :=
  (contDiffAt_complexRadius_right h0 _).comp x
    ((contDiffAt_norm_pos hs).div (contDiffAt_norm_others hr) hr.ne')

lemma contDiffAt_fastRadius : ContDiffAt ℝ ∞ (fastRadius j e) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_norm_others hr)).mul
    (contDiffAt_fastAngle h0 hr hs)

lemma hasDerivAt_fastAngle (p : Fin n × Fin 3) :
    HasDerivAt (fun t : ℝ => fastAngle j e (x + t • EuclideanSpace.single p 1))
      ((-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4) * others j x p + 1 / ‖others j x‖ ^ 2 * block j x p) /
        fastAngle j e x) 0 := by
  have h1 := (hasDerivAt_norm_pos hs p).div (hasDerivAt_norm_others hr p) (by simpa using hr.ne')
  have h2 := hasDerivAt_complexRadius_right h0
    (‖pos (x + (0 : ℝ) • EuclideanSpace.single p 1) j‖ /
      ‖others j (x + (0 : ℝ) • EuclideanSpace.single p 1)‖)
  refine (h2.scomp (0 : ℝ) h1).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rw [← fastAngle]
  have h3 := fastAngle_ne_zero (x := x) (j := j) h0
  have hrc : (‖others j x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsc : (‖pos x j‖ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

lemma partialDeriv_fastAngle (p : Fin n × Fin 3) : partialDeriv p (fastAngle j e) x =
    (-(‖pos x j‖ ^ 2 / ‖others j x‖ ^ 4) * others j x p + 1 / ‖others j x‖ ^ 2 * block j x p) /
      fastAngle j e x :=
  partialDeriv_eq_of_hasDerivAt ((contDiffAt_fastAngle h0 hr hs).differentiableAt (by simp))
    (hasDerivAt_fastAngle h0 hr hs p)

omit hr hs in
lemma fastAngle_sq :
    fastAngle j e x ^ 2 = e ^ 2 + (‖pos x j‖ : ℂ) ^ 2 / (‖others j x‖ : ℂ) ^ 2 := by
  rw [fastAngle, complexRadius_sq h0]
  push_cast
  ring

lemma partialDeriv_fastRadius (p : Fin n × Fin 3) : partialDeriv p (fastRadius j e) x =
    (e ^ 2 * others j x p + 1 * block j x p) / (fastAngle j e x * ‖others j x‖) := by
  refine partialDeriv_eq_of_hasDerivAt
    ((contDiffAt_fastRadius h0 hr hs).differentiableAt (by simp)) ?_
  refine ((hasDerivAt_norm_others hr p).ofReal_comp.mul
    (hasDerivAt_fastAngle h0 hr hs p)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  have h3 := fastAngle_ne_zero (x := x) (j := j) h0
  have h4 := fastAngle_sq (j := j) (x := x) h0
  have hrc : (‖others j x‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [eq_div_iff (mul_ne_zero h3 hrc)]
  push_cast
  field_simp at h4 ⊢
  linear_combination (others j x p : ℂ) * h4

omit h0 in
lemma contDiffAt_fastLog (h1 : 0 < r₀) : ContDiffAt ℝ ∞ (fastLog j r₀) x :=
  ((contDiffAt_norm_others hr).div (contDiffAt_norm_pos hs) hs.ne').mul
    (((contDiffAt_norm_others hr).div_const r₀).log (div_pos hr h1).ne')

omit h0 in
lemma partialDeriv_fastLog (h1 : 0 < r₀) (p : Fin n × Fin 3) : partialDeriv p (fastLog j r₀) x =
    (1 + Real.log (‖others j x‖ / r₀)) / (‖pos x j‖ * ‖others j x‖) * others j x p +
      -(‖others j x‖ * Real.log (‖others j x‖ / r₀) / ‖pos x j‖ ^ 3) * block j x p := by
  refine partialDeriv_eq_of_hasDerivAt
    ((contDiffAt_fastLog hr hs h1).differentiableAt (by simp)) ?_
  have d1 := hasDerivAt_norm_others hr p
  have d2 := (d1.div (hasDerivAt_norm_pos hs p) (by simpa using hs.ne')).mul
    ((d1.div_const r₀).log (by simpa only [zero_smul, add_zero] using (div_pos hr h1).ne'))
  refine d2.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.div_apply]
  field_simp
  ring

end Derivatives

end MolecularGround
