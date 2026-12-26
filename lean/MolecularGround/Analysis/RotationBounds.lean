module

public import MolecularGround.Analysis.ConePairing
public import MolecularGround.Analysis.FlowDerivatives
public import MolecularGround.Analysis.WaveCovers
public import MolecularGround.Analysis.SystemWeight

/-!
# Pairings with derivatives along rotations

Let `u` have the exponent `D` with the loss `A` in the direction `ν`, and the same for its
difference quotients along the rotations. Then the pairing of `e^{D|X|} u` near `y = 0` with a
derivative of a test function along the rotations is at most `e^{A l}` times the supremum of the
test function: no power of `e^l` is lost for the derivatives (`Division.exists_near_along_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

namespace OpenTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 K : Set (EuclideanSpace ℝ ι)}

/-- The divergence of `a V` for a rotation is the derivative of `a` along the rotation. -/
lemma along_rotationGenerator (h𝒞 : IsOpen 𝒞) {p q : ι} (hpq : p ≠ q) (a : OpenTest 𝒞)
    (x : EuclideanSpace ℝ ι) :
    (along h𝒞 (rotationGenerator p q) a) x = fderiv ℝ a x (rotationGenerator p q x) := by
  have h1 : ∀ i, partialDeriv i (fun x => rotationGenerator p q x i * a x) x =
      rotationGenerator p q x i * partialDeriv i a x := fun i => by
    have h2 : HasFDerivAt (fun x => rotationGenerator p q x i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) ∘L rotationGenerator p q) x :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) ∘L rotationGenerator p q).hasFDerivAt
    have h3 : HasFDerivAt (fun x => rotationGenerator p q x i * a x) _ x :=
      h2.mul (a.smooth.differentiable (by simp) x).hasFDerivAt
    have h4 : rotationGenerator p q (EuclideanSpace.single i (1 : ℝ)) i = 0 := by
      rw [rotationGenerator_apply]
      rcases eq_or_ne i p with rfl | h5
      · simp [hpq, hpq.symm]
      · rcases eq_or_ne i q with rfl | h6
        · simp [hpq, hpq.symm]
        · simp [h5, h6]
    rw [partialDeriv, h3.fderiv]
    simp [partialDeriv, h4]
  rw [along_apply, sum_apply, fderiv_apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- The derivative of a dilated test function along the rotations. -/
lemma hasDerivAt_dilate_rotation (h : IsOpenCone 𝒞) {p q : ι} (hpq : p ≠ q) (l : ℝ)
    (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) (θ : ℝ) :
    HasDerivAt (fun θ => dilate h l a (rotation hpq θ x))
      (dilate h l (along h.isOpen (rotationGenerator p q) a) (rotation hpq θ x)) θ := by
  have h1 := ((hasDerivAt_rotation hpq x θ).const_smul (Real.exp (-l)))
  have h2 := ((a.smooth.differentiable (by simp) (Real.exp (-l) • rotation hpq θ x)
    ).hasFDerivAt.comp_hasDerivAt θ h1).const_mul (Real.exp (-(Fintype.card ι * l)))
  rw [dilate_apply, along_rotationGenerator h.isOpen hpq, map_smul]
  exact h2

/-- The derivatives along a field have their support in the support of the function. -/
lemma along_pow_eq_zero (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) {a : OpenTest 𝒞} (ha : ∀ x ∉ K, a x = 0)
    (j : ℕ) : ∀ x ∉ K, ((along h𝒞 V ^ j) a) x = 0 := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    obtain ⟨k, C, -, h1⟩ := (isTestOp_along h𝒞 V).bound K hK hK𝒞 0
    obtain ⟨M, hM⟩ := exists_derivBound k ((along h𝒞 V ^ j) a)
    rw [pow_succ', mul_apply_eq_comp]
    exact (h1 _ M ih hM).1

end OpenTest

variable {n m q : ℕ} {𝒞 : Set (Config m)}

namespace Division

variable {e : Division n m q} {a b : Fin m × Fin 3} {hab : a ≠ b} {ν : Config m}
  {D A β : ℝ} {u : Config n → ℂ} {f : Config q → ℂ}

lemma HasBounds.sharp_iterate {k : ℕ} {W : ℝ → Config n → ℂ} (h1 : e.HasBounds hab ν D β A k W) :
    e.IsSharp ν D A ((e.turnDiff hab)^[k] W) := by
  induction k generalizing W with
  | zero => exact h1.2
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih h1.2

variable (e) in
/-- The weight `e^{D|X|}` for `|y| ≤ c |X|`. -/
def nearWeight (c D : ℝ) (x : Config n) : ℝ :=
  {x : Config n | ‖e.staying x‖ ≤ c * ‖e.leaving x‖}.indicator
    (fun x => Real.exp (D * ‖e.leaving x‖)) x

lemma measurable_nearWeight (c D : ℝ) : Measurable (e.nearWeight c D) :=
  ((Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)).measurable).indicator
    (isClosed_le e.continuous_staying.norm
      (continuous_const.mul e.continuous_leaving.norm)).measurableSet

lemma nearWeight_turn (c D θ : ℝ) (x : Config n) :
    e.nearWeight c D (e.turn hab θ x) = e.nearWeight c D x := by
  simp only [nearWeight, Set.indicator, Set.mem_ofPred_eq, staying_turn, norm_leaving_turn]

lemma nearWeight_nonneg (c D : ℝ) (x : Config n) : 0 ≤ e.nearWeight c D x :=
  Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

lemma nearWeight_le (c D : ℝ) (x : Config n) :
    e.nearWeight c D x ≤ Real.exp (D * ‖e.leaving x‖) :=
  Set.indicator_le_self' (fun _ _ => (Real.exp_pos _).le) _

lemma exp_mul_norm_le (e : Division n m q) (D R : ℝ) (x : Config n) (hx : ‖e.leaving x‖ ≤ R) :
    Real.exp (D * ‖e.leaving x‖) ≤ Real.exp (|D| * R) := by
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self D) (norm_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg D)

lemma isLocal_nearWeight (hu : MemLp u 2 volume) (c D : ℝ) :
    e.IsLocal fun x => e.nearWeight c D x • u x :=
  isLocal_smul hu (measurable_nearWeight c D) fun R => ⟨Real.exp (|D| * R), fun x hx => by
    rw [abs_of_nonneg (nearWeight_nonneg c D x)]
    exact (nearWeight_le c D x).trans (e.exp_mul_norm_le D R x hx)⟩

lemma memLp_turnDiff_iterate (hu : MemLp u 2 volume) (k : ℕ) (s : ℝ) :
    MemLp ((e.turnDiff hab)^[k] (fun _ => u) s) 2 volume := by
  induction k generalizing s with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (((ih s).comp_measurePreserving (e.measurePreserving_turn hab s)).sub (ih s)).const_smul _

/-- A point with small `|y|` whose `X` is almost parallel to `ν` is in the region of `ν`. -/
lemma mem_patch_of_near {t c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hct : 2 * c ≤ t) {x : Config n}
    (h1 : ‖e.staying x‖ ≤ c * ‖e.leaving x‖) (h2 : (1 - c) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ)
    (h3 : t⁻¹ ≤ ‖e.leaving x‖) : x ∈ e.patch ν t := by
  have h4 := e.norm_sq_eq x
  have h5 := norm_nonneg (e.leaving x)
  have h6 := norm_nonneg (e.staying x)
  have h7 : ‖e.leaving x‖ ≤ ‖x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    nlinarith
  have h8 : ‖x‖ ≤ (1 + c) * ‖e.leaving x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_self_le_mul_self h6 h1, mul_nonneg hc (sq_nonneg ‖e.leaving x‖)]
  refine ⟨h3.trans h7, le_trans ?_ h2⟩
  rcases le_or_gt 1 t with h9 | h9
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg x)).trans
      (mul_nonneg (by linarith) h5)
  · refine (mul_le_mul_of_nonneg_left h8 (by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) h5

/-- **Derivatives along the rotations.** -/
theorem exists_near_along_le (h : IsOpenCone 𝒞) (hf : MemLp f 2 volume)
    (hu : MemLp u 2 volume) (hA : 0 ≤ A) {N : ℕ}
    (hs : e.IsSharp ν D A ((e.turnDiff hab)^[N] fun _ => u)) :
    ∃ c₀ > 0, ∀ c ∈ Set.Ioc 0 c₀, ∀ K, IsCompact K → K ⊆ 𝒞 →
      (∀ X ∈ K, (1 - c) * ‖X‖ ≤ ⟪ν, X⟫_ℝ) → ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 ≤ l₀ ∧ ∀ l ≥ l₀,
        ∀ (a' : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a' x = 0) → (∀ x, |a' x| ≤ M) →
          ‖e.pairing h f (fun x => e.nearWeight c D x • u x) l
            ((OpenTest.along h.isOpen (rotationGenerator a b) ^ N) a')‖ ≤
              C * Real.exp (A * l) * M := by
  obtain ⟨t, ht, C₁, hC₁⟩ := hs
  refine ⟨min (t / 2) 1, by positivity, fun c hc K hK hK𝒞 hKν => ?_⟩
  have hc0 : 0 < c := hc.1
  have hc1 : c ≤ 1 := hc.2.trans (min_le_right _ _)
  have hct : 2 * c ≤ t := by linarith [hc.2.trans (min_le_left (t / 2) 1)]
  obtain ⟨C₂, hC₂0, hC₂⟩ := e.exists_norm_pairing_le h hf hK
  obtain ⟨r, hr, hKr⟩ := exists_le_norm hK fun X hX => h.ne_zero X (hK𝒞 hX)
  obtain ⟨R', hR'⟩ := hK.isBounded.exists_norm_le
  set R := max R' 0 with hR
  have hKR : ∀ X ∈ K, ‖X‖ ≤ R := fun X hX => (hR' X hX).trans (le_max_left _ _)
  have hR0 : 0 ≤ R := le_max_right _ _
  set l₀ := max 0 (Real.log ((t * r)⁻¹)) with hl₀
  refine ⟨C₂ * (R ^ A * C₁), l₀, by positivity, le_max_left _ _, fun l hl a' M ha' hM => ?_⟩
  have hl0 : 0 ≤ l := (le_max_left _ _).trans hl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : (t * r)⁻¹ ≤ Real.exp l := by
    rw [← Real.exp_log (inv_pos.2 (mul_pos ht hr))]
    exact Real.exp_le_exp.2 ((le_max_right _ _).trans hl)
  set V := rotationGenerator a b with hV
  set P := OpenTest.along h.isOpen V with hP
  set w : Config n → ℂ := fun x => conj (f (e.staying x)) * (e.nearWeight c D x • u x) with hw
  set S : Set (Config n) := {x | ‖e.leaving x‖ ≤ R * Real.exp l} with hS
  have hSm : MeasurableSet S := e.measurableSet_leaving_le _
  -- The weight on the support.
  have h2 : ∀ x : Config n, Real.exp (-l) • e.leaving x ∈ K →
      t⁻¹ ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ R * Real.exp l ∧
        (1 - c) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := fun x hx => by
    have h3 : ‖Real.exp (-l) • e.leaving x‖ = Real.exp (-l) * ‖e.leaving x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h4 := hKr _ hx
    have h5 := hKR _ hx
    have h6 := hKν _ hx
    have h7 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
    have h8 := Real.exp_pos l
    rw [h3] at h4 h5 h6
    rw [real_inner_smul_right] at h6
    have h9 : ‖e.leaving x‖ = Real.exp l * (Real.exp (-l) * ‖e.leaving x‖) := by
      rw [← mul_assoc, h7, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · have h10 : t⁻¹ = (t * r)⁻¹ * r := by field_simp
      rw [h10, h9]
      exact mul_le_mul h1 h4 hr.le h8.le
    · rw [h9, mul_comm R]
      exact mul_le_mul_of_nonneg_left h5 h8.le
    · have h10 := mul_le_mul_of_nonneg_left h6 h8.le
      have h11 : Real.exp l * ((1 - c) * (Real.exp (-l) * ‖e.leaving x‖)) =
          (Real.exp l * Real.exp (-l)) * ((1 - c) * ‖e.leaving x‖) := by ring
      rw [h11, h7, one_mul, ← mul_assoc, h7, one_mul] at h10
      exact h10
  -- The bound for the difference quotients.
  have h3 : ∀ s ∈ Set.Ioc 0 t, eLpNorm (fun x => e.nearWeight c D x •
      (e.turnDiff hab)^[N] (fun _ => u) s x) 2
        (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K}) ≤
          ENNReal.ofReal (R ^ A * C₁ * Real.exp (A * l)) := fun s hs => by
    set W := (e.turnDiff hab)^[N] (fun _ => u) s with hW
    have m1 : AEStronglyMeasurable W volume := (memLp_turnDiff_iterate hu N s).aestronglyMeasurable
    have m2 : MeasurableSet {x : Config n | Real.exp (-l) • e.leaving x ∈ K} :=
      (hK.isClosed.preimage (e.continuous_leaving.const_smul (Real.exp (-l)))).measurableSet
    have h4 : ∀ᵐ x ∂volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K},
        ‖e.nearWeight c D x • W x‖ ≤ (R ^ A * Real.exp (A * l)) *
          ‖(e.patch ν t).indicator (fun x => e.sharpWeight D A x • W x) x‖ := by
      filter_upwards [ae_restrict_mem m2] with x hx
      obtain ⟨h5, h6, h7⟩ := h2 x hx
      by_cases h8 : ‖e.staying x‖ ≤ c * ‖e.leaving x‖
      · have h9 : 0 < ‖e.leaving x‖ := lt_of_lt_of_le (inv_pos.2 ht) h5
        have h10 : e.nearWeight c D x = ‖e.leaving x‖ ^ A * e.sharpWeight D A x := by
          rw [nearWeight, Set.indicator_of_mem (by exact h8), sharpWeight,
            Real.rpow_def_of_pos h9, ← Real.exp_add]
          congr 1
          ring
        have h11 : ‖e.leaving x‖ ^ A ≤ R ^ A * Real.exp (A * l) := by
          refine (Real.rpow_le_rpow h9.le h6 hA).trans (le_of_eq ?_)
          rw [Real.mul_rpow hR0 (Real.exp_pos l).le, ← Real.exp_mul, mul_comm l]
        rw [Set.indicator_of_mem (mem_patch_of_near hc0.le hc1 hct h8 h7 h5), h10, mul_smul,
          norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h9.le _)]
        exact mul_le_mul_of_nonneg_right h11 (norm_nonneg _)
      · rw [nearWeight, Set.indicator_of_notMem (by exact h8), zero_smul, norm_zero]
        positivity
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((measurable_nearWeight c D).aestronglyMeasurable.smul m1).restrict h4 2).trans ?_
    rw [mul_right_comm, ENNReal.ofReal_mul (p := R ^ A * Real.exp (A * l)) (by positivity),
      ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_) _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict e.measurableSet_patch.nullMeasurableSet]
    exact hC₁ s hs
  -- The derivatives.
  have h4 : ∀ j, ∃ B, ∀ X, |OpenTest.dilate h l ((P ^ j) a') X| ≤ B := fun j => by
    obtain ⟨B, hB⟩ := OpenTest.exists_derivBound 0 (OpenTest.dilate h l ((P ^ j) a'))
    exact ⟨B, hB.norm_le⟩
  choose B hB using h4
  have h5 : IntegrableOn w S volume := by
    have h6 : MemLp ((Metric.closedBall (0 : Config m) (R * Real.exp l)).indicator
        fun _ => (1 : ℝ)) 2 volume := memLp_indicator_const 2
          Metric.isClosed_closedBall.measurableSet.nullMeasurableSet 1
            (Or.inr measure_closedBall_lt_top.ne)
    have h7 := (isLocal_nearWeight (e := e) hu c D).integrable hf h6 (R := R * Real.exp l)
      fun X hX => Set.indicator_of_notMem (by simpa using hX) _
    refine h7.integrableOn.congr_fun (fun x hx => ?_) hSm
    have h8 : e.leaving x ∈ Metric.closedBall (0 : Config m) (R * Real.exp l) :=
      mem_closedBall_zero_iff.2 hx
    simp only [Set.indicator_of_mem h8, one_smul, hw]
  refine norm_integral_deriv_le_of_differences (μ := volume) (T := fun θ x => e.turn hab θ x)
    (fun θ => e.measurePreserving_turn hab θ) (fun x => e.turn_zero hab x)
    (fun s t x => e.turn_turn hab s t x) hSm (fun θ x => ?_) h5
    (b := fun j x => OpenTest.dilate h l ((P ^ j) a') (e.leaving x)) (fun j => ?_)
    (fun j x hx => ?_) (fun j x => hB j _) (fun j x θ => ?_) (N := N)
    (M := C₂ * (R ^ A * C₁) * Real.exp (A * l) * M) ?_
  · simp only [hS, Set.mem_ofPred_eq, norm_leaving_turn]
  · exact ((OpenTest.smooth _).continuous.comp e.continuous_leaving).measurable
  · rw [OpenTest.dilate_apply, OpenTest.along_pow_eq_zero h.isOpen hK hK𝒞 V ha' j _ fun h6 =>
      hx (h2 x h6).2.1, mul_zero]
  · simp only [leaving_turn, pow_succ', mul_apply_eq_comp]
    exact OpenTest.hasDerivAt_dilate_rotation h hab l _ _ θ
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    have h6 : ∀ x, (fwdDiff s)^[N] (fun θ => w (e.turn hab θ x)) 0 = ((s : ℂ) ^ N) *
        (conj (f (e.staying x)) * (e.nearWeight c D x • (e.turnDiff hab)^[N] (fun _ => u) s x)) :=
      fun x => by
        have h7 := e.turnDiff_iterate hab u N s 0 x
        rw [turn_zero] at h7
        have h8 : (fun θ => w (e.turn hab θ x)) = (conj (f (e.staying x)) *
            (e.nearWeight c D x : ℂ)) • fun θ => u (e.turn hab θ x) := by
          funext θ
          simp only [hw, staying_turn, nearWeight_turn, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul, mul_assoc]
        have h9 : (s : ℂ) ^ N * (s : ℂ)⁻¹ ^ N = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hs.1.ne'), one_pow]
        rw [h8, fwdDiff_iter_const_smul, h7, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
          Complex.real_smul]
        push_cast
        linear_combination (-(conj (f (e.staying x)) * (e.nearWeight c D x : ℂ) *
          (fwdDiff s)^[N] (fun θ => u (e.turn hab θ x)) 0)) * h9
    have h10 := hC₂ _ (isLocal_smul (e := e) (memLp_turnDiff_iterate hu N s)
      (measurable_nearWeight c D) fun R => ⟨Real.exp (|D| * R), fun x hx => by
        rw [abs_of_nonneg (nearWeight_nonneg c D x)]
        exact (nearWeight_le c D x).trans (e.exp_mul_norm_le D R x hx)⟩) l hl0 a' M _ ha' hM
      (by positivity) (h3 s hs)
    have h11 : ∫ x, OpenTest.dilate h l ((P ^ 0) a') (e.leaving x) •
        (fwdDiff s)^[N] (fun θ => w (e.turn hab θ x)) 0 = ((s : ℂ) ^ N) * e.pairing h f
          (fun x => e.nearWeight c D x • (e.turnDiff hab)^[N] (fun _ => u) s x) l a' := by
      rw [pairing, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [h6, pow_zero, one_apply_eq_self, mul_smul_comm]
    rw [h11, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact mul_le_mul_of_nonneg_left (h10.trans (le_of_eq (by ring))) (by have := hs.1; positivity)

/-- An exponential of an exponential beats every exponential. -/
lemma _root_.MolecularGround.exp_mul_exp_neg_exp_le {δ : ℝ} (hδ : 0 < δ) (B q : ℝ) {l : ℝ}
    (hl : 0 ≤ l) : Real.exp (B * l) * Real.exp (-(δ * Real.exp l)) ≤
      Real.exp ((B + q) ^ 2 / (2 * δ)) * Real.exp (-(q * l)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hl) hδ.le
  have h2 : (B + q) * l ≤ (B + q) ^ 2 / (2 * δ) + δ * (l ^ 2 / 2) := by
    have h3 : (B + q) ^ 2 / (2 * δ) + δ * (l ^ 2 / 2) - (B + q) * l =
        (B + q - δ * l) ^ 2 / (2 * δ) := by
      field_simp
      ring
    have h4 : 0 ≤ (B + q - δ * l) ^ 2 / (2 * δ) := by positivity
    linarith
  nlinarith [mul_nonneg hδ.le hl]

lemma isLocal_farWeight (hu : MemLp u 2 volume) (c D : ℝ) :
    e.IsLocal fun x => (Real.exp (D * ‖e.leaving x‖) - e.nearWeight c D x) • u x :=
  isLocal_smul hu (((Real.continuous_exp.comp (continuous_const.mul
    e.continuous_leaving.norm)).measurable).sub (measurable_nearWeight c D))
      fun R => ⟨2 * Real.exp (|D| * R), fun x hx => by
        have h3 := e.exp_mul_norm_le D R x hx
        have h4 := (nearWeight_le c D x).trans h3
        have h5 := nearWeight_nonneg (e := e) c D x
        have h6 := Real.exp_pos (D * ‖e.leaving x‖)
        rw [abs_le]
        constructor <;> linarith⟩

lemma isLocal_expWeight (hu : MemLp u 2 volume) (D : ℝ) :
    e.IsLocal fun x => Real.exp (D * ‖e.leaving x‖) • u x :=
  isLocal_smul hu (Real.continuous_exp.comp (continuous_const.mul
    e.continuous_leaving.norm)).measurable fun R => ⟨Real.exp (|D| * R), fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact e.exp_mul_norm_le D R x hx⟩

/-- The part of the function with `|y| > c |X|` decays faster than every power of `|X|`. -/
lemma exists_far_le (h : IsOpenCone 𝒞) (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) {c : ℝ}
    (hc : 0 < c) {K : Set (Config m)} (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {w B C₀ : ℝ} (hw : 0 < w)
    (hB : HasPolynomialBound e D K u w B C₀) (q' : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l ≥ 0,
      ∀ (a' : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a' x = 0) → (∀ x, |a' x| ≤ M) →
        ‖e.pairing h f (fun x => (Real.exp (D * ‖e.leaving x‖) - e.nearWeight c D x) • u x) l a'‖ ≤
          C * Real.exp (-(q' * l)) * M := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := e.exists_norm_pairing_le h hf hK
  obtain ⟨r, hr, hKr⟩ := exists_le_norm hK fun X hX => h.ne_zero X (hK𝒞 hX)
  set δ := w * (c * r) with hδ
  have hδ0 : 0 < δ := by positivity
  set C₃ := Real.exp ((B + q') ^ 2 / (2 * δ)) with hC₃
  have m1 : Measurable fun x : Config n => Real.exp (D * ‖e.leaving x‖) - e.nearWeight c D x :=
    ((Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)).measurable).sub
      (measurable_nearWeight c D)
  refine ⟨C₂ * (max C₀ 0 * C₃), by positivity, fun l hl a' M ha' hM => ?_⟩
  have h1 : eLpNorm (fun x => (Real.exp (D * ‖e.leaving x‖) - e.nearWeight c D x) • u x) 2
      (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K}) ≤
        ENNReal.ofReal (max C₀ 0 * C₃ * Real.exp (-(q' * l))) := by
    have m2 : MeasurableSet {x : Config n | Real.exp (-l) • e.leaving x ∈ K} :=
      (hK.isClosed.preimage (e.continuous_leaving.const_smul (Real.exp (-l)))).measurableSet
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Real.exp (-(δ * Real.exp l)))
      (g := fun x => Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) • u x)
      (m1.aestronglyMeasurable.smul hu.aestronglyMeasurable).restrict ?_ 2).trans ?_
    · filter_upwards [ae_restrict_mem m2] with x hx
      have h2 : r * Real.exp l ≤ ‖e.leaving x‖ := by
        have h3 := hKr _ hx
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos l).le
        rwa [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h4
      rw [Pi.smul_apply', norm_smul, norm_smul, ← mul_assoc,
        Real.norm_of_nonneg (Real.exp_pos (D * ‖e.leaving x‖ + w * ‖e.staying x‖)).le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases h5 : ‖e.staying x‖ ≤ c * ‖e.leaving x‖
      · rw [nearWeight, Set.indicator_of_mem (by exact h5), sub_self, norm_zero]
        positivity
      · rw [nearWeight, Set.indicator_of_notMem (by exact h5), sub_zero,
          Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h6 : δ * Real.exp l ≤ w * ‖e.staying x‖ := by
          rw [hδ, mul_assoc]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (not_le.1 h5).le) hw.le
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h2 hc.le
        linarith
    · refine (mul_le_mul_right (hB l hl) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 := exp_mul_exp_neg_exp_le hδ0 B q' hl
      calc Real.exp (-(δ * Real.exp l)) * (C₀ * Real.exp (B * l))
          = C₀ * (Real.exp (B * l) * Real.exp (-(δ * Real.exp l))) := by ring
        _ ≤ max C₀ 0 * (Real.exp (B * l) * Real.exp (-(δ * Real.exp l))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C₀ 0 * (C₃ * Real.exp (-(q' * l))) :=
          mul_le_mul_of_nonneg_left h7 (le_max_right _ _)
        _ = _ := by ring
  have h2 := hC₂ _ (isLocal_farWeight hu c D) l hl a' M _ ha' hM (by positivity) h1
  exact h2.trans (le_of_eq (by ring))

/-- The bound without a derivative. -/
lemma exists_norm_pairing_exp_le (h : IsOpenCone 𝒞) (hf : MemLp f 2 volume) (hu : MemLp u 2 volume)
    {K : Set (Config m)} (hK : IsCompact K) {w B C₀ : ℝ} (hw : 0 < w)
    (hB : HasPolynomialBound e D K u w B C₀) : ∃ C, 0 ≤ C ∧ ∀ l ≥ 0,
      ∀ (a' : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a' x = 0) → (∀ x, |a' x| ≤ M) →
        ‖e.pairing h f (fun x => Real.exp (D * ‖e.leaving x‖) • u x) l a'‖ ≤
          C * Real.exp (B * l) * M := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := e.exists_norm_pairing_le h hf hK
  have m1 : Measurable fun x : Config n => Real.exp (D * ‖e.leaving x‖) :=
    (Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)).measurable
  refine ⟨C₂ * max C₀ 0, by positivity, fun l hl a' M ha' hM => ?_⟩
  have h1 : eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • u x) 2
      (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K}) ≤
        ENNReal.ofReal (max C₀ 0 * Real.exp (B * l)) := by
    refine (eLpNorm_mono (m1.aestronglyMeasurable.smul hu.aestronglyMeasurable).restrict
      fun x => ?_).trans ((hB l hl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
    rw [Pi.smul_apply', norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [mul_nonneg hw.le (norm_nonneg (e.staying x))]
  have h2 := hC₂ _ (isLocal_expWeight hu D) l hl a' M _ ha' hM (by positivity) h1
  exact h2.trans (le_of_eq (by ring))

/-- **Decay against waves along a rotation**, for test functions near the direction `ν`. -/
theorem exists_near_hasWaveDecay (h : IsOpenCone 𝒞) (hf : MemLp f 2 volume) (hu : MemLp u 2 volume)
    (hA : 0 ≤ A) {N : ℕ} (hs : ∀ j ≤ N, e.IsSharp ν D A ((e.turnDiff hab)^[j] fun _ => u)) :
    ∃ c > 0, ∀ K, IsCompact K → K ⊆ 𝒞 → (∀ X ∈ K, (1 - c) * ‖X‖ ≤ ⟪ν, X⟫_ℝ) →
      ∀ {w B C₀ : ℝ}, 0 < w → HasPolynomialBound e D K u w B C₀ → ∀ q' : ℝ,
        HasWaveDecay h.isOpen (rotationGenerator a b) K N
          (fun l : Set.Ici (0 : ℝ) => e.pairingL h hf (isLocal_expWeight hu D) l)
          fun l ρ => Real.exp (A * l) + ρ ^ N * Real.exp (-(q' * l)) := by
  set V := rotationGenerator a b with hV
  -- One size for all orders.
  have h1 : ∀ j, ∃ c₀ > 0, j ≤ N → ∀ c ∈ Set.Ioc 0 c₀, ∀ K, IsCompact K → K ⊆ 𝒞 →
      (∀ X ∈ K, (1 - c) * ‖X‖ ≤ ⟪ν, X⟫_ℝ) → ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 ≤ l₀ ∧ ∀ l ≥ l₀,
        ∀ (a' : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a' x = 0) → (∀ x, |a' x| ≤ M) →
          ‖e.pairing h f (fun x => e.nearWeight c D x • u x) l
            ((OpenTest.along h.isOpen V ^ j) a')‖ ≤ C * Real.exp (A * l) * M := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨c₀, h2, h3⟩ := exists_near_along_le h hf hu hA (hs j hj)
      exact ⟨c₀, h2, fun _ => h3⟩
    · exact ⟨1, one_pos, fun h => (hj h).elim⟩
  choose c₀ hc₀ h1 using h1
  obtain ⟨c, hc, hcc⟩ : ∃ c > 0, ∀ j ≤ N, c ≤ c₀ j := by
    refine ⟨(Finset.range (N + 1)).inf' ⟨0, by simp⟩ c₀, ?_, fun j hj => ?_⟩
    · exact (Finset.lt_inf'_iff _).2 fun j _ => hc₀ j
    · exact Finset.inf'_le _ (by simpa using Nat.lt_succ_of_le hj)
  refine ⟨c, hc, fun K hK hK𝒞 hKν w B C₀ hw hB q' => ?_⟩
  have h2 : ∀ j, ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 ≤ l₀ ∧ (j ≤ N → ∀ l ≥ l₀,
        ∀ (a' : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a' x = 0) → (∀ x, |a' x| ≤ M) →
          ‖e.pairing h f (fun x => e.nearWeight c D x • u x) l
            ((OpenTest.along h.isOpen V ^ j) a')‖ ≤ C * Real.exp (A * l) * M) := fun j => by
    by_cases hj : j ≤ N
    · obtain ⟨C, l₀, h2, h3, h4⟩ := h1 j hj c ⟨hc, hcc j hj⟩ K hK hK𝒞 hKν
      exact ⟨C, l₀, h2, h3, fun _ => h4⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun h => (hj h).elim⟩
  choose C₁ l₁ hC₁ hl₁ h2 using h2
  set l₀ := ∑ j ∈ Finset.range (N + 1), l₁ j with hl₀
  have hl₀0 : 0 ≤ l₀ := Finset.sum_nonneg fun j _ => hl₁ j
  have hj2 : ∀ j ≤ N, l₁ j ≤ l₀ := fun j hj =>
    Finset.single_le_sum (fun j _ => hl₁ j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  -- The three bounds.
  have L1 : e.IsLocal fun x => e.nearWeight c D x • u x := isLocal_nearWeight hu c D
  have L2 := isLocal_farWeight (e := e) hu c D
  obtain ⟨k₁, C₃, hC₃, h3⟩ := hasWaveDecay_of_along (V := V) (Λ := Set.Ici l₀) h.isOpen hK hK𝒞
    (R := fun l => e.pairingL h hf L1 l) (g := fun l => Real.exp (A * l)) (fun _ => Real.exp_pos _)
    N fun j hj => ⟨C₁ j, hC₁ j, fun l a' M ha' hM => h2 j hj l ((hj2 j hj).trans l.2) a' M ha' hM⟩
  obtain ⟨C₄, hC₄, h4⟩ := exists_far_le h hf hu hc hK hK𝒞 hw hB q'
  obtain ⟨C₅, hC₅, h5⟩ := exists_norm_pairing_exp_le h hf hu hK hw hB
  obtain ⟨C₆, hC₆, h6⟩ := ((IsBoundedFactor.phase h.isOpen hK hK𝒞 V).pow (2 * N)) 0
  set C₇ := C₅ * Real.exp ((|B| + |q'|) * l₀) with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  refine ⟨k₁, C₃ + (C₄ + C₇) * C₆, by positivity, fun l η hη ρ hρ θ b' M hb hM => ?_⟩
  have hl : (0 : ℝ) ≤ l := l.2
  have hM0 : 0 ≤ M := hM.nonneg
  set v := ((OpenTest.phase h.isOpen V η ^ (2 * N)) b').mulWave (ρ • η) θ with hv
  have hv1 : (∀ x ∉ K, v x = 0) ∧ ∀ x, |v x| ≤ C₆ * M := by
    obtain ⟨a', g1, g2, g3⟩ := h6 η b' M hη hb (hM.antitone (Nat.zero_le _))
    have g4 : ∀ x, ((OpenTest.phase h.isOpen V η ^ (2 * N)) b') x = a' x := fun x => by
      rw [OpenTest.phase_pow_apply, g1, Pi.pow_apply, Pi.pow_apply]
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [hv, OpenTest.mulWave_apply, g4, g2 x hx, mul_zero]
    · rw [hv, OpenTest.mulWave_apply, abs_mul, g4]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_wave_le _ _ _)).trans (g3.norm_le x)
  have e1 := (Real.exp_pos (A * l)).le
  have e2 := (Real.exp_pos (-(q' * l))).le
  have hρN : 0 ≤ ρ ^ N := pow_nonneg hρ N
  rw [pairingL_apply]
  rcases le_or_gt l₀ l with hl' | hl'
  · -- Large `l`.
    have g1 : e.pairing h f (fun x => Real.exp (D * ‖e.leaving x‖) • u x) l v =
        e.pairing h f (fun x => e.nearWeight c D x • u x) l v + e.pairing h f
          (fun x => (Real.exp (D * ‖e.leaving x‖) - e.nearWeight c D x) • u x) l v := by
      rw [← pairing_add hf L1 L2]
      congr 1
      funext x
      rw [← add_smul, add_sub_cancel]
    have g2 := h3 ⟨l, hl'⟩ η hη ρ hρ θ b' M hb hM
    rw [pairingL_apply] at g2
    have g3 := mul_le_mul_of_nonneg_left (h4 l hl v _ hv1.1 hv1.2) hρN
    rw [g1]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hρN).trans ?_
    rw [mul_add]
    refine (add_le_add g2 g3).trans ?_
    have g4 : 0 ≤ C₃ * M * (ρ ^ N * Real.exp (-(q' * l))) := by positivity
    have g5 : 0 ≤ (C₄ + C₇) * C₆ * M * Real.exp (A * l) := by positivity
    have g6 : 0 ≤ C₇ * C₆ * M * (ρ ^ N * Real.exp (-(q' * l))) := by positivity
    linarith
  · -- Bounded `l`.
    have g1 := mul_le_mul_of_nonneg_left (h5 l hl v _ hv1.1 hv1.2) hρN
    have g2 : Real.exp (B * l) ≤ Real.exp ((|B| + |q'|) * l₀) * Real.exp (-(q' * l)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have g3 : B * l ≤ |B| * l₀ := (mul_le_mul_of_nonneg_right (le_abs_self B) hl).trans
        (mul_le_mul_of_nonneg_left hl'.le (abs_nonneg B))
      have g4 : q' * l ≤ |q'| * l₀ := (mul_le_mul_of_nonneg_right (le_abs_self q') hl).trans
        (mul_le_mul_of_nonneg_left hl'.le (abs_nonneg q'))
      linarith
    refine g1.trans ?_
    have g3 : ρ ^ N * (C₅ * Real.exp (B * l) * (C₆ * M)) ≤
        C₇ * C₆ * M * (ρ ^ N * Real.exp (-(q' * l))) := by
      have g4 : 0 ≤ ρ ^ N * C₅ * C₆ * M := by positivity
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left g2 g4).trans
        (le_of_eq (by rw [hC₇]; ring)))
    refine g3.trans ?_
    have g4 : 0 ≤ (C₃ + C₄ * C₆) * M * (ρ ^ N * Real.exp (-(q' * l))) := by positivity
    have g5 : 0 ≤ (C₃ + (C₄ + C₇) * C₆) * M * Real.exp (A * l) := by positivity
    linarith

end Division

end MolecularGround
