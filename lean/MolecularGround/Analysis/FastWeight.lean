module

public import MolecularGround.Analysis.FastCoordinates
public import MolecularGround.Analysis.TurnedSolution

/-!
# The weight and the cutoff

The weight grows with the distance `r` of the other electrons from the origin, slowly in one cone
of directions and faster outside of a smaller cone. The cutoff is a function of the direction times
a function of `r`.
-/

open Set Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {x : Config n}

/-- The configuration with electron `j` multiplied by `q`, divided by the distance of the others. -/
def fastDirection (j : Fin n) (q : ℝ) (x : Config n) : Config n :=
  ‖others j x‖⁻¹ • rescale j 1 q x

lemma norm_rescale_one_le {q : ℝ} (hq : 1 ≤ q) (x : Config n) : ‖rescale j 1 q x‖ ≤ q * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_rescale_sq, mul_pow, norm_sq_eq_others (j := j) x]
  nlinarith [sq_nonneg ‖others j x‖, one_le_pow₀ hq (n := 2)]

lemma others_smul (t : ℝ) (x : Config n) : others j (t • x) = t • others j x := by
  rw [← rescale_same (j := j) t x, others_rescale]

lemma fastDirection_smul {q t : ℝ} (ht : 0 < t) (x : Config n) :
    fastDirection j q (t • x) = fastDirection j q x := by
  have h1 : rescale j 1 q (t • x) = t • rescale j 1 q x := (rescaleL j 1 q).map_smul t x
  rw [fastDirection, fastDirection, others_smul, h1, norm_smul, Real.norm_of_nonneg ht.le,
    smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht.ne', one_mul]

/-- The direction in the coordinates of a patch. -/
lemma fastDirection_rescale {q S : ℝ} (hq : 0 < q) (hS : 0 < S) (y : Config n) :
    fastDirection j q (rescale j (q * S) S y) = ‖others j y‖⁻¹ • y := by
  have h1 : 0 < q * S := by positivity
  rw [fastDirection, others_rescale, rescale_rescale, norm_smul, Real.norm_of_nonneg h1.le,
    one_mul, rescale_same, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ h1.ne', one_mul]

section Direction

variable {q L : ℝ} {b : Config n → ℝ} (hr : 0 < ‖others j x‖)

include hr

lemma contDiffAt_fastDirection : ContDiffAt ℝ ∞ (fastDirection j q) x :=
  ((contDiffAt_norm_others hr).inv hr.ne').smul (contDiff_rescale 1 q).contDiffAt

lemma norm_fderiv_fastDirection_le (hq : 1 ≤ q) (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖) :
    ‖fderiv ℝ (fastDirection j q) x‖ ≤ 4 * q / ‖others j x‖ := by
  have hq0 : 0 ≤ q := by linarith
  set r := ‖others j x‖ with hrd
  have d1 : HasFDerivAt (fun y : Config n => ‖others j y‖)
      (fderiv ℝ (fun y : Config n => ‖others j y‖) x) x :=
    ((contDiffAt_norm_others hr).differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (rescale j 1 q) (rescaleL j 1 q).toContinuousLinearMap x :=
    (rescaleL j 1 q).toContinuousLinearMap.hasFDerivAt
  have d3 := (((hasDerivAt_inv hr.ne').comp_hasFDerivAt x d1).smul d2).fderiv
  have n1 : ‖fderiv ℝ (fun y : Config n => ‖others j y‖) x‖ ≤ 1 := by
    have h1 : LipschitzWith 1 (fun y : Config n => ‖others j y‖) := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have h2 : others j y - others j z = others j (y - z) := by
        ext p
        simp only [others_apply, PiLp.sub_apply]
        split_ifs <;> simp
      rw [h2]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_eq_others (j := j) (y - z)]
      nlinarith [sq_nonneg ‖pos (y - z) j‖]
    simpa using norm_fderiv_le_of_lipschitz ℝ h1 (x₀ := x)
  have n2 : ‖rescale j 1 q x‖ ≤ 3 * r := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_rescale_sq, ← mul_pow]
    nlinarith [mul_nonneg hq0 (norm_nonneg (pos x j))]
  change fderiv ℝ (fastDirection j q) x = _ at d3
  rw [d3]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap']
  refine (norm_add_le _ _).trans ?_
  have n3 : ‖fderiv ℝ (fun y : Config n => ‖others j y‖) x h‖ ≤ ‖h‖ := by
    simpa using (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right n1 (norm_nonneg h))
  have n4 : ‖rescaleL j 1 q h‖ ≤ q * ‖h‖ := norm_rescale_one_le hq h
  rw [norm_smul, norm_smul, norm_smul, norm_neg, norm_inv, norm_inv, norm_pow, ← hrd,
    Real.norm_of_nonneg hr.le]
  calc _ ≤ r⁻¹ * (q * ‖h‖) + (r ^ 2)⁻¹ * ‖h‖ * (3 * r) := by gcongr
    _ = (q + 3) / r * ‖h‖ := by field_simp
    _ ≤ 4 * q / r * ‖h‖ := by
        gcongr
        linarith

lemma contDiffAt_comp_fastDirection (hb : ContDiff ℝ ∞ b) :
    ContDiffAt ℝ ∞ (fun y => b (fastDirection j q y)) x :=
  hb.contDiffAt.comp x (contDiffAt_fastDirection hr)

/-- The derivatives of a function of the direction. -/
lemma sum_sq_partialDeriv_direction_le (hb : ContDiff ℝ ∞ b) (hq : 1 ≤ q)
    (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖) (hL : ‖fderiv ℝ b (fastDirection j q x)‖ ≤ L) :
    ∑ p, partialDeriv p (fun y => b (fastDirection j q y)) x ^ 2 ≤
      (4 * L * q / ‖others j x‖) ^ 2 := by
  refine sum_sq_partialDeriv_le ?_
  have h1 := ((hb.differentiable (by simp) (fastDirection j q x)).hasFDerivAt.comp x
    ((contDiffAt_fastDirection hr).differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => b (fastDirection j q y)) x = _ at h1
  rw [h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 := norm_fderiv_fastDirection_le hr hq hs
  have h3 : 0 ≤ L := (norm_nonneg _).trans hL
  calc _ ≤ L * (4 * q / ‖others j x‖) := by gcongr
    _ = _ := by ring

/-- The direction does not change along the configuration itself. -/
lemma sum_mul_partialDeriv_direction (hb : ContDiff ℝ ∞ b) :
    ∑ p, x p * partialDeriv p (fun y => b (fastDirection j q y)) x = 0 := by
  have h1 := fderiv_apply_eq_sum (fun y => b (fastDirection j q y)) x x
  simp only [smul_eq_mul] at h1
  rw [← h1]
  have h2 : HasDerivAt (fun l : ℝ => Real.exp l • x) x 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const x
  have h3 : HasFDerivAt (fun y => b (fastDirection j q y))
      (fderiv ℝ (fun y => b (fastDirection j q y)) x) (Real.exp 0 • x) := by
    rw [Real.exp_zero, one_smul]
    exact ((contDiffAt_comp_fastDirection hr hb).differentiableAt (by simp)).hasFDerivAt
  refine (h3.comp_hasDerivAt (0 : ℝ) h2).unique ((hasDerivAt_const (0 : ℝ)
    (b (fastDirection j q x))).congr_of_eventuallyEq (.of_forall fun l => ?_))
  have h4 := fastDirection_smul (j := j) (q := q) (Real.exp_pos l) x
  simp only [Function.comp_apply, h4]

end Direction

/-- The logarithm of the weight. -/
def fastWeight (j : Fin n) (q k κ T r₀ : ℝ) (η : Config n → ℝ) (x : Config n) : ℝ :=
  k * Real.log (‖others j x‖ / r₀) + 2 * κ * (‖others j x‖ * η (fastDirection j q x) ^ 2 +
    (√(T ^ 2 + ‖others j x‖ ^ 2) - T))

/-- The part of the slope of the weight that does not decay. -/
def fastSlope (j : Fin n) (q T : ℝ) (η : Config n → ℝ) (x : Config n) : ℝ :=
  η (fastDirection j q x) ^ 2 + ‖others j x‖ / √(T ^ 2 + ‖others j x‖ ^ 2)

/-- The cutoff in the direction and in the distance. -/
def fastCutoff (j : Fin n) (q : ℝ) (b : Config n → ℝ) (k : ℝ → ℝ) (x : Config n) : ℝ :=
  b (fastDirection j q x) * k ‖others j x‖

section Weight

variable {q k κ T r₀ L : ℝ} {η b : Config n → ℝ} {g : ℝ → ℝ} (hr : 0 < ‖others j x‖)

include hr

lemma contDiffAt_fastWeight (h0 : 0 < r₀) (hη : ContDiff ℝ ∞ η) :
    ContDiffAt ℝ ∞ (fastWeight j q k κ T r₀ η) x := by
  have h1 := contDiffAt_norm_others hr
  have h2 : T ^ 2 + ‖others j x‖ ^ 2 ≠ 0 := by positivity
  exact (contDiffAt_const.mul ((h1.div_const r₀).log (div_pos hr h0).ne')).add
    (contDiffAt_const.mul ((h1.mul ((contDiffAt_comp_fastDirection hr hη).pow 2)).add
      (((contDiffAt_const.add (h1.pow 2)).sqrt h2).sub contDiffAt_const)))

lemma partialDeriv_fastWeight (h0 : 0 < r₀) (hη : ContDiff ℝ ∞ η) (p : Fin n × Fin 3) :
    partialDeriv p (fastWeight j q k κ T r₀ η) x =
      ((k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) / ‖others j x‖ * others j x p +
        0 * block j x p) + 4 * κ * ‖others j x‖ * η (fastDirection j q x) *
          partialDeriv p (fun y => η (fastDirection j q y)) x := by
  refine partialDeriv_eq_of_hasDerivAt
    ((contDiffAt_fastWeight hr h0 hη).differentiableAt (by simp)) ?_
  have d1 := hasDerivAt_norm_others hr p
  have d2 := hasDerivAt_partialDeriv
    ((contDiffAt_comp_fastDirection (q := q) hr hη).differentiableAt (by simp)) p
  have h2 : T ^ 2 + ‖others j x‖ ^ 2 ≠ 0 := by positivity
  have h3 : 0 < √(T ^ 2 + ‖others j x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have d3 := (((d1.div_const r₀).log
    (by simpa only [zero_smul, add_zero] using (div_pos hr h0).ne')).const_mul k).add
    (((d1.mul (d2.pow 2)).add ((((d1.pow 2).const_add (T ^ 2)).sqrt
      (by simpa only [zero_smul, add_zero, Pi.pow_apply] using h2)).sub_const T)).const_mul (2 * κ))
  refine d3.congr_deriv ?_
  simp only [zero_smul, add_zero, fastSlope, Pi.pow_apply]
  field_simp
  ring

/-- The gain from the weight. -/
lemma sum_mul_partialDeriv_fastWeight (h0 : 0 < r₀) (hη : ContDiff ℝ ∞ η) :
    ∑ p, x p / ‖others j x‖ * partialDeriv p (fastWeight j q k κ T r₀ η) x =
      k / ‖others j x‖ + 2 * κ * fastSlope j q T η x := by
  have h1 := sum_mul_field (j := j) x
    ((k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) / ‖others j x‖) 0
  have h2 := sum_mul_partialDeriv_direction (q := q) hr hη
  have h3 : ∀ p, x p / ‖others j x‖ * partialDeriv p (fastWeight j q k κ T r₀ η) x =
      ‖others j x‖⁻¹ * (x p * ((k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) /
        ‖others j x‖ * others j x p + 0 * block j x p)) + 4 * κ * η (fastDirection j q x) *
          (x p * partialDeriv p (fun y => η (fastDirection j q y)) x) := fun p => by
    rw [partialDeriv_fastWeight hr h0 hη]
    field_simp
  rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h2]
  field_simp
  ring

lemma sum_sq_partialDeriv_fastWeight_le (h0 : 0 < r₀) (hη : ContDiff ℝ ∞ η) (hq : 1 ≤ q)
    (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖) (hL : ‖fderiv ℝ η (fastDirection j q x)‖ ≤ L) :
    ∑ p, partialDeriv p (fastWeight j q k κ T r₀ η) x ^ 2 ≤
      2 * (k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) ^ 2 +
        2 * (16 * κ * η (fastDirection j q x) * L * q) ^ 2 := by
  have h1 := sum_field_sq (j := j) x
    ((k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) / ‖others j x‖) 0
  have h2 := sum_sq_partialDeriv_direction_le hr hη hq hs hL
  set B := (k / ‖others j x‖ + 2 * κ * fastSlope j q T η x) with hB
  calc _ ≤ ∑ p, (2 * (B / ‖others j x‖ * others j x p + 0 * block j x p) ^ 2 +
        2 * (4 * κ * ‖others j x‖ * η (fastDirection j q x)) ^ 2 *
          partialDeriv p (fun y => η (fastDirection j q y)) x ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [partialDeriv_fastWeight hr h0 hη, ← hB, mul_assoc 2, ← mul_pow]
        exact (add_sq_le).trans_eq (mul_add _ _ _)
    _ ≤ 2 * (B / ‖others j x‖) ^ 2 * ‖others j x‖ ^ 2 +
        2 * (4 * κ * ‖others j x‖ * η (fastDirection j q x)) ^ 2 *
          (4 * L * q / ‖others j x‖) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
        refine add_le_add (le_of_eq (by ring)) (by gcongr)
    _ = _ := by
        field_simp
        ring

lemma partialDeriv_fastCutoff (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (p : Fin n × Fin 3) :
    partialDeriv p (fastCutoff j q b g) x =
      ((b (fastDirection j q x) * deriv g ‖others j x‖ / ‖others j x‖) * others j x p +
        0 * block j x p) + g ‖others j x‖ *
          partialDeriv p (fun y => b (fastDirection j q y)) x := by
  have h1 := contDiffAt_comp_fastDirection (q := q) hr hb
  have h2 : ContDiffAt ℝ ∞ (fun y : Config n => g ‖others j y‖) x :=
    hg.contDiffAt.comp x (contDiffAt_norm_others hr)
  refine partialDeriv_eq_of_hasDerivAt ((h1.mul h2).differentiableAt (by simp)) ?_
  have d2 := hasDerivAt_partialDeriv (h1.differentiableAt (by simp)) p
  have d3 : HasDerivAt g (deriv g ‖others j x‖)
      ‖others j (x + (0 : ℝ) • EuclideanSpace.single p 1)‖ := by
    rw [zero_smul, add_zero]
    exact (hg.differentiable (by simp) _).hasDerivAt
  refine (d2.mul (d3.comp (0 : ℝ) (hasDerivAt_norm_others hr p))).congr_deriv ?_
  simp only [zero_smul, add_zero, Function.comp_apply]
  ring

lemma sum_mul_partialDeriv_fastCutoff (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) :
    ∑ p, x p / ‖others j x‖ * partialDeriv p (fastCutoff j q b g) x =
      b (fastDirection j q x) * deriv g ‖others j x‖ := by
  have h1 := sum_mul_field (j := j) x
    (b (fastDirection j q x) * deriv g ‖others j x‖ / ‖others j x‖) 0
  have h2 := sum_mul_partialDeriv_direction (q := q) hr hb
  have h3 : ∀ p, x p / ‖others j x‖ * partialDeriv p (fastCutoff j q b g) x =
      ‖others j x‖⁻¹ * (x p * ((b (fastDirection j q x) * deriv g ‖others j x‖ / ‖others j x‖) *
        others j x p + 0 * block j x p)) + ‖others j x‖⁻¹ * g ‖others j x‖ *
          (x p * partialDeriv p (fun y => b (fastDirection j q y)) x) := fun p => by
    rw [partialDeriv_fastCutoff hr hb hg]
    ring
  rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h2]
  field_simp
  ring

lemma sum_sq_partialDeriv_fastCutoff_le (hb : ContDiff ℝ ∞ b) (hg : ContDiff ℝ ∞ g) (hq : 1 ≤ q)
    (hs : q * ‖pos x j‖ ≤ 2 * ‖others j x‖) (hL : ‖fderiv ℝ b (fastDirection j q x)‖ ≤ L) :
    ∑ p, partialDeriv p (fastCutoff j q b g) x ^ 2 ≤
      2 * (b (fastDirection j q x) * deriv g ‖others j x‖) ^ 2 +
        2 * (g ‖others j x‖ * (4 * L * q / ‖others j x‖)) ^ 2 := by
  have h1 := sum_field_sq (j := j) x
    (b (fastDirection j q x) * deriv g ‖others j x‖ / ‖others j x‖) 0
  have h2 := sum_sq_partialDeriv_direction_le hr hb hq hs hL
  set B := b (fastDirection j q x) * deriv g ‖others j x‖ with hB
  calc _ ≤ ∑ p, (2 * (B / ‖others j x‖ * others j x p + 0 * block j x p) ^ 2 +
        2 * g ‖others j x‖ ^ 2 * partialDeriv p (fun y => b (fastDirection j q y)) x ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [partialDeriv_fastCutoff hr hb hg, ← hB, mul_assoc 2, ← mul_pow]
        exact (add_sq_le).trans_eq (mul_add _ _ _)
    _ ≤ 2 * (B / ‖others j x‖) ^ 2 * ‖others j x‖ ^ 2 +
        2 * g ‖others j x‖ ^ 2 * (4 * L * q / ‖others j x‖) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
        refine add_le_add (le_of_eq (by ring)) (by gcongr)
    _ = _ := by
        field_simp

end Weight

end MolecularGround
