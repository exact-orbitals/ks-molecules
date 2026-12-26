module

public import MolecularGround.Statements.Continuation
public import MolecularGround.Analysis.Division

/-!
# One electron and the others

A configuration is split into the position of electron `j` and the positions of the others, and the
two parts are multiplied by two different factors (`rescale`).
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n}

/-- The configuration `x` with the position of electron `j` multiplied by `b` and the others
multiplied by `a`. -/
def rescale (j : Fin n) (a b : ℝ) (x : Config n) : Config n :=
  WithLp.toLp 2 fun p => if p.1 = j then b * x p else a * x p

lemma rescale_apply (a b : ℝ) (x : Config n) (p : Fin n × Fin 3) :
    rescale j a b x p = if p.1 = j then b * x p else a * x p := rfl

lemma others_apply (x : Config n) (p : Fin n × Fin 3) :
    others j x p = if p.1 = j then 0 else x p := rfl

lemma block_apply (x : Config n) (p : Fin n × Fin 3) :
    block j x p = if p.1 = j then x p else 0 := rfl

lemma rescale_eq (a b : ℝ) (x : Config n) :
    rescale j a b x = a • others j x + b • block j x := by
  ext p
  simp only [PiLp.add_apply, PiLp.smul_apply, rescale_apply, others_apply, block_apply,
    smul_eq_mul]
  split_ifs <;> simp

lemma others_add_block (x : Config n) : others j x + block j x = x := by
  ext p
  simp only [PiLp.add_apply, others_apply, block_apply]
  split_ifs <;> simp

lemma rescale_rescale (a b a' b' : ℝ) (x : Config n) :
    rescale j a b (rescale j a' b' x) = rescale j (a * a') (b * b') x := by
  ext p
  simp only [rescale_apply]
  split_ifs <;> ring

lemma rescale_one (x : Config n) : rescale j 1 1 x = x := by
  ext p
  simp [rescale_apply]

lemma rescale_same (s : ℝ) (x : Config n) : rescale j s s x = s • x := by
  ext p
  simp [rescale_apply]

lemma stretch_eq (s : ℝ) (x : Config n) : stretch j s x = rescale j s 1 x := by
  ext p
  simp [rescale_apply, stretch]

lemma stretch_smul (s S : ℝ) (x : Config n) : stretch j s (S • x) = rescale j (s * S) S x := by
  rw [stretch_eq, ← rescale_same (j := j), rescale_rescale, one_mul]

lemma pos_rescale_self (a b : ℝ) (x : Config n) : pos (rescale j a b x) j = b • pos x j := by
  ext i
  simp [pos, rescale_apply]

lemma pos_rescale_of_ne {i : Fin n} (hi : i ≠ j) (a b : ℝ) (x : Config n) :
    pos (rescale j a b x) i = a • pos x i := by
  ext k
  simp [pos, rescale_apply, hi]

lemma pos_others_self (x : Config n) : pos (others j x) j = 0 := by
  ext i
  simp [pos, others_apply]

lemma pos_others_of_ne {i : Fin n} (hi : i ≠ j) (x : Config n) :
    pos (others j x) i = pos x i := by
  ext k
  simp [pos, others_apply, hi]

lemma others_rescale (a b : ℝ) (x : Config n) : others j (rescale j a b x) = a • others j x := by
  ext p
  simp only [others_apply, rescale_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma norm_block (x : Config n) : ‖block j x‖ = ‖pos x j‖ := by
  rw [norm_of_single fun i hi => pos_block_of_ne hi x, pos_block_self]

lemma inner_others_block (x y : Config n) : ⟪others j x, block j y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_of_single fun i hi => pos_block_of_ne hi y, pos_others_self,
    inner_zero_right]

lemma norm_rescale_sq (a b : ℝ) (x : Config n) :
    ‖rescale j a b x‖ ^ 2 = a ^ 2 * ‖others j x‖ ^ 2 + b ^ 2 * ‖pos x j‖ ^ 2 := by
  rw [rescale_eq, norm_add_sq_real, inner_smul_left, inner_smul_right, inner_others_block,
    norm_smul, norm_smul, norm_block, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  simp

lemma norm_sq_eq_others (x : Config n) : ‖x‖ ^ 2 = ‖others j x‖ ^ 2 + ‖pos x j‖ ^ 2 := by
  have h1 := norm_rescale_sq (j := j) 1 1 x
  rwa [rescale_one, one_pow, one_mul, one_mul] at h1

/-- `rescale` as a linear map. -/
def rescaleL (j : Fin n) (a b : ℝ) : Config n →ₗ[ℝ] Config n where
  toFun := rescale j a b
  map_add' x y := by
    ext p
    simp only [PiLp.add_apply, rescale_apply]
    split_ifs <;> ring
  map_smul' s x := by
    ext p
    simp only [PiLp.smul_apply, rescale_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma continuous_rescale (a b : ℝ) : Continuous (rescale j a b) :=
  (rescaleL j a b).continuous_of_finiteDimensional

lemma continuous_others : Continuous (others j : Config n → Config n) := by
  have h1 : (others j : Config n → Config n) = rescale j 1 0 := by
    ext x p
    simp [rescale_apply, others_apply]
  rw [h1]
  exact continuous_rescale 1 0

/-- `rescale` with two factors different from zero as a homeomorphism. -/
def rescaleHomeo (j : Fin n) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : Config n ≃ₜ Config n where
  toFun := rescale j a b
  invFun := rescale j a⁻¹ b⁻¹
  left_inv x := by rw [rescale_rescale, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, rescale_one]
  right_inv x := by rw [rescale_rescale, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, rescale_one]
  continuous_toFun := continuous_rescale a b
  continuous_invFun := continuous_rescale a⁻¹ b⁻¹

lemma det_rescaleL_mul (a b a' b' : ℝ) : LinearMap.det (rescaleL j a b) *
    LinearMap.det (rescaleL j a' b') = LinearMap.det (rescaleL j (a * a') (b * b')) := by
  rw [← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun x => rescale_rescale a b a' b' x

lemma det_rescaleL_one : LinearMap.det (rescaleL j 1 1) = 1 := by
  rw [show rescaleL j 1 1 = LinearMap.id from LinearMap.ext fun x => rescale_one x,
    LinearMap.det_id]

/-- The determinant is at most a power of the larger factor. -/
lemma abs_det_rescaleL_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |LinearMap.det (rescaleL j a b)| ≤ M ^ Module.finrank ℝ (Config n) := by
  have hM : 0 ≤ M := ha.trans haM
  have h1 : rescaleL j a b '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 ?_
    calc ‖rescale j a b x‖ ^ 2 = a ^ 2 * ‖others j x‖ ^ 2 + b ^ 2 * ‖pos x j‖ ^ 2 :=
          norm_rescale_sq a b x
      _ ≤ M ^ 2 * ‖others j x‖ ^ 2 + M ^ 2 * ‖pos x j‖ ^ 2 := by gcongr
      _ = M ^ 2 * ‖x‖ ^ 2 := by rw [norm_sq_eq_others (j := j) x]; ring
      _ ≤ M ^ 2 * 1 ^ 2 := by gcongr
      _ = M ^ 2 := by ring
  have h2 := measure_mono (μ := (volume : Measure (Config n))) h1
  rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall _ _ hM] at h2
  have h3 : volume (Metric.closedBall (0 : Config n) 1) =
      volume (Metric.ball (0 : Config n) 1) := by
    simp [Measure.addHaar_closedBall _ _ zero_le_one]
  rw [h3, ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

lemma one_le_abs_det_rescaleL {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ |LinearMap.det (rescaleL j a b)| := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 := abs_det_rescaleL_le (j := j) (inv_nonneg.2 ha0.le) (inv_nonneg.2 hb0.le)
    (inv_le_one_of_one_le₀ ha) (inv_le_one_of_one_le₀ hb)
  have h2 := congrArg abs (det_rescaleL_mul (j := j) a b a⁻¹ b⁻¹)
  rw [mul_inv_cancel₀ ha0.ne', mul_inv_cancel₀ hb0.ne', det_rescaleL_one, abs_mul, abs_one] at h2
  rw [one_pow] at h1
  nlinarith [abs_nonneg (LinearMap.det (rescaleL j a b))]

variable {F : Type*} [NormedAddCommGroup F]

/-- Substitution of `rescale` in a measure on a set. -/
lemma map_rescale_restrict {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (A : Set (Config n)) :
    (volume.restrict A).map (rescale j a b) =
      ENNReal.ofReal |(LinearMap.det (rescaleL j a b))⁻¹| •
        volume.restrict (rescale j a b '' A) := by
  have h0 : LinearMap.det (rescaleL j a b) ≠ 0 := fun h => by
    have h2 := det_rescaleL_mul (j := j) a b a⁻¹ b⁻¹
    rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, det_rescaleL_one, h, zero_mul] at h2
    exact zero_ne_one h2
  have h1 : (volume : Measure (Config n)).map (rescale j a b) =
      ENNReal.ofReal |(LinearMap.det (rescaleL j a b))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume h0
  rw [← Measure.restrict_smul, ← h1]
  have h2 := (rescaleHomeo j ha hb).measurableEmbedding.restrict_map volume (rescale j a b '' A)
  have h3 : rescale j a b ⁻¹' (rescale j a b '' A) = A :=
    preimage_image_eq A (rescaleHomeo j ha hb).injective
  have h4 : ((rescaleHomeo j ha hb : Config n ≃ₜ Config n) : Config n → Config n) =
      rescale j a b := rfl
  rw [h4, h3] at h2
  exact h2.symm

lemma memLp_comp_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : Config n → F}
    (hf : MemLp f 2 volume) : MemLp (fun x => f (rescale j a b x)) 2 volume := by
  have h1 := map_rescale_restrict (j := j) ha hb univ
  have h2 : rescale j a b '' univ = univ := by
    rw [image_univ]
    exact (rescaleHomeo j ha hb).surjective.range_eq
  rw [h2, Measure.restrict_univ] at h1
  refine (rescaleHomeo j ha hb).measurableEmbedding.memLp_map_measure_iff.1 ?_
  change MemLp f 2 (volume.map (rescale j a b))
  rw [h1]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Norms in `L²` do not grow when the argument is multiplied by factors that are at least one. -/
lemma eLpNorm_comp_rescale_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (f : Config n → F)
    (A : Set (Config n)) : eLpNorm (fun x => f (rescale j a b x)) 2 (volume.restrict A) ≤
      eLpNorm f 2 (volume.restrict (rescale j a b '' A)) := by
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have h1 := (rescaleHomeo j ha0 hb0).measurableEmbedding.eLpNorm_map_measure (p := 2) (g := f)
    (μ := volume.restrict A)
  have h4 : ((rescaleHomeo j ha0 hb0 : Config n ≃ₜ Config n) : Config n → Config n) =
      rescale j a b := rfl
  rw [h4, map_rescale_restrict ha0 hb0] at h1
  refine h1.symm.trans_le (eLpNorm_mono_measure _ ?_)
  refine Measure.le_iff.2 fun s _ => ?_
  rw [smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left' ?_
  rw [abs_inv, ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ (one_le_abs_det_rescaleL ha hb)

end MolecularGround
