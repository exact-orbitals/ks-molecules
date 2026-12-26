module

public import MolecularGround.MainTheorems

/-!
A check of the removal of electrons on an explicit example, one electron and one nucleus of charge
`Z` at the origin. The states `e^{-Zr}` and `(v · x) e^{-Zr/2}` are localized eigenvectors with the
energies `-Z²/2` and `-Z²/8` (`isLocalizedEigenvector`). The first does not vanish at the nucleus,
the second does (`not_vanishes_ground`, `vanishes_excited`).

`escapeExists` gives escape data for both. By `ionAtInfinity` the rates are `Z` and `Z/2`
(`escape`). For the first state the definition of escape data gives the same rate (`rate_ground`).
Run it in this folder with `lake env lean scripts/check_hydrogen.lean`.
-/

open MolecularGround MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section

namespace Hydrogen

/-! ## The functions `(c + v · x) e^{-α|x|}` and their smooth approximations -/

variable (c α ε : ℝ) (v : Config 1)

def root (x : Config 1) : ℝ := √(ε ^ 2 + ‖x‖ ^ 2)

def poly (x : Config 1) : ℝ := c + ⟪v, x⟫_ℝ

def approx (x : Config 1) : ℝ := poly c v x * Real.exp (-α * root ε x)

variable {c α ε} {v}

lemma root_pos (hε : 0 < ε) (x : Config 1) : 0 < root ε x := Real.sqrt_pos.2 (by positivity)

lemma root_sq (hε : 0 < ε) (x : Config 1) : root ε x ^ 2 = ε ^ 2 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma contDiff_root (hε : 0 < ε) : ContDiff ℝ ∞ (root ε) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

lemma contDiff_poly : ContDiff ℝ ∞ (poly c v) :=
  contDiff_const.add (contDiff_const.inner ℝ contDiff_id)

lemma contDiff_approx (hε : 0 < ε) : ContDiff ℝ ∞ (approx c α ε v) :=
  contDiff_poly.mul (contDiff_const.mul (contDiff_root hε)).exp

lemma partialDeriv_root (hε : 0 < ε) (i : Fin 1 × Fin 3) (x : Config 1) :
    partialDeriv i (root ε) x = x i * (root ε x)⁻¹ := by
  have h1 : HasFDerivAt (fun x : Config 1 => ε ^ 2 + ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add _
  have h2 := h1.sqrt (by positivity)
  rw [partialDeriv]
  unfold root at *
  rw [h2.fderiv]
  have : √(ε ^ 2 + ‖x‖ ^ 2) ≠ 0 := (root_pos hε x).ne'
  simp [EuclideanSpace.inner_single_right]
  field_simp

lemma partialDeriv_coord (i : Fin 1 × Fin 3) (x : Config 1) :
    partialDeriv i (fun x : Config 1 => x i) x = 1 := by
  have h : HasFDerivAt (fun x : Config 1 => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [partialDeriv, h.fderiv]
  simp

lemma laplacian_root (hε : 0 < ε) (x : Config 1) :
    Δ (root ε) x = 3 * (root ε x)⁻¹ - ‖x‖ ^ 2 * (root ε x)⁻¹ ^ 3 := by
  rw [laplacian_eq_sum_partialDeriv (contDiff_root hε)]
  have h : ∀ i, partialDeriv i (partialDeriv i (root ε)) x =
      (root ε x)⁻¹ - x i ^ 2 * (root ε x)⁻¹ ^ 3 := by
    intro i
    have h1 : partialDeriv i (root ε) = fun x => x i * (root ε x)⁻¹ :=
      funext (partialDeriv_root hε i)
    have hd := ((contDiff_root hε).differentiable (by simp)) x
    have h2 : HasFDerivAt (fun x => (root ε x)⁻¹) (-(root ε x ^ 2)⁻¹ • fderiv ℝ (root ε) x) x :=
      (hasDerivAt_inv (root_pos hε x).ne').comp_hasFDerivAt x hd.hasFDerivAt
    have h4 : DifferentiableAt ℝ (fun x : Config 1 => x i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    rw [h1, partialDeriv_mul h4 h2.differentiableAt, partialDeriv_coord]
    have h3 : partialDeriv i (fun x => (root ε x)⁻¹) x =
        -(root ε x ^ 2)⁻¹ * partialDeriv i (root ε) x := by
      rw [partialDeriv, h2.fderiv]; rfl
    rw [h3, partialDeriv_root hε]
    ring
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
  simp

lemma partialDeriv_poly (i : Fin 1 × Fin 3) (x : Config 1) : partialDeriv i (poly c v) x = v i := by
  have h : HasFDerivAt (poly c v) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt.const_add _
  rw [partialDeriv, h.fderiv]
  simp [EuclideanSpace.inner_single_right]

lemma laplacian_poly (x : Config 1) : Δ (poly c v) x = 0 := by
  rw [laplacian_eq_sum_partialDeriv contDiff_poly]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : partialDeriv i (poly c v) = fun _ => v i := funext (partialDeriv_poly i)
  rw [h, partialDeriv]
  simp

lemma partialDeriv_approx (hε : 0 < ε) (i : Fin 1 × Fin 3) (x : Config 1) :
    partialDeriv i (approx c α ε v) x =
      (v i - α * poly c v x * (x i * (root ε x)⁻¹)) * Real.exp (-α * root ε x) := by
  have h1 := (contDiff_root hε).differentiable (by simp)
  have h2 : ContDiff ℝ ∞ fun x => -α * root ε x := contDiff_const.mul (contDiff_root hε)
  have h3 := h2.differentiable (by simp)
  have h4 : partialDeriv i (fun x => -α * root ε x) x = -α * partialDeriv i (root ε) x := by
    rw [partialDeriv, fderiv_const_mul (h1 x)]; rfl
  unfold approx
  rw [partialDeriv_mul (contDiff_poly.differentiable (by simp) x) (h3.exp x), partialDeriv_poly,
    partialDeriv_exp (h3 x), h4, partialDeriv_root hε]
  ring

lemma laplacian_approx (hε : 0 < ε) (x : Config 1) :
    Δ (approx c α ε v) x = (poly c v x * (α ^ 2 * (‖x‖ ^ 2 * (root ε x)⁻¹ ^ 2) -
      α * (3 * (root ε x)⁻¹ - ‖x‖ ^ 2 * (root ε x)⁻¹ ^ 3)) -
        2 * α * (⟪v, x⟫_ℝ * (root ε x)⁻¹)) * Real.exp (-α * root ε x) := by
  have h2 : ContDiff ℝ ∞ fun x => -α * root ε x := contDiff_const.mul (contDiff_root hε)
  have h3 := h2.differentiable (by simp)
  have h1 := (contDiff_root hε).differentiable (by simp)
  have h4 : ∀ i, partialDeriv i (fun x => -α * root ε x) x = -α * (x i * (root ε x)⁻¹) := by
    intro i
    rw [← partialDeriv_root hε, partialDeriv, fderiv_const_mul (h1 x)]; rfl
  have h5 : Δ (fun x => -α * root ε x) x = -α * Δ (root ε) x := by
    have := laplacian_const_mul_fun (contDiff_root hε) (-α)
    exact congrFun this x
  have h6 : approx c α ε v = fun x => poly c v x • Real.exp (-α * root ε x) := rfl
  rw [h6, laplacian_smul_eq contDiff_poly h2.exp, laplacian_exp h2, laplacian_poly, h5,
    laplacian_root hε]
  simp_rw [partialDeriv_exp (h3 x), h4, partialDeriv_poly]
  have h7 : ∑ i, (-α * (x i * (root ε x)⁻¹)) ^ 2 = α ^ 2 * (‖x‖ ^ 2 * (root ε x)⁻¹ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h8 : ∑ i, v i • (Real.exp (-α * root ε x) * (-α * (x i * (root ε x)⁻¹))) =
      -α * (⟪v, x⟫_ℝ * (root ε x)⁻¹) * Real.exp (-α * root ε x) := by
    rw [PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [h7, h8]
  simp
  ring

/-! ## The limit -/

lemma integral_partialDeriv_mul {η b : Config 1 → ℝ} (hη : IsTest η) (hb : ContDiff ℝ ∞ b)
    (i : Fin 1 × Fin 3) : ∫ x, partialDeriv i η x * b x = -∫ x, η x * partialDeriv i b x := by
  have h1 : ∀ {f g : Config 1 → ℝ}, IsTest f → ContDiff ℝ ∞ g →
      Integrable fun x => ⟪g x, f x⟫_ℝ := fun hf hg => by
    refine (hg.continuous.inner hf.smooth.continuous).integrable_of_hasCompactSupport ?_
    exact hf.compact.mono fun x hx h => hx (by simp [h])
  have h := integral_inner_partialDeriv (hb.differentiable (by simp))
    (hη.smooth.differentiable (by simp)) i (h1 hη (contDiff_partialDeriv hb i))
    (h1 (hη.partialDeriv i) hb) (h1 hη hb)
  simpa [mul_comm] using h

lemma integral_laplacian_mul {η b : Config 1 → ℝ} (hη : IsTest η) (hb : ContDiff ℝ ∞ b) :
    ∫ x, Δ η x * b x = ∫ x, η x * Δ b x := by
  have h1 : ∀ {f g : Config 1 → ℝ}, IsTest f → ContDiff ℝ ∞ g →
      Integrable fun x => f x * g x := fun hf hg =>
    (hf.smooth.continuous.mul hg.continuous).integrable_of_hasCompactSupport hf.compact.mul_right
  simp_rw [laplacian_eq_sum_partialDeriv hη.smooth, laplacian_eq_sum_partialDeriv hb,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => h1 ((hη.partialDeriv i).partialDeriv i) hb,
    integral_finsetSum _ fun i _ => h1 hη (contDiff_partialDeriv (contDiff_partialDeriv hb i) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_partialDeriv_mul (hη.partialDeriv i) hb i,
    integral_partialDeriv_mul hη (contDiff_partialDeriv hb i) i, neg_neg]

lemma isTest_laplacian {η : Config 1 → ℝ} (hη : IsTest η) : IsTest (Δ η) := by
  refine ⟨contDiff_laplacian hη.smooth,
    HasCompactSupport.intro hη.compact.isCompact fun x hx => ?_⟩
  rw [laplacian_eq_sum_partialDeriv hη.smooth]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact partialDeriv_eq_zero_of_notMem (isClosed_tsupport η)
    (partialDeriv_eq_zero_of_notMem (isClosed_tsupport η)
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) i) i x hx

/-- The bound `(1 + r)(1 + 1/r)` is integrable against a test function. -/
lemma integrable_bound {η : Config 1 → ℝ} (hη : IsTest η) (A : ℝ) :
    Integrable fun x => |η x| * (A * ((1 + ‖x‖) * (1 + ‖x‖⁻¹))) := by
  have hnorm : ∀ x : Config 1, ‖posL 0 x - 0‖ = ‖x‖ := fun x => by
    simp [EuclideanSpace.norm_eq, pos, Fintype.sum_prod_type]
  have h1 : MemLp (fun x => ‖x‖⁻¹ • η x) 2 volume := by
    have := (hη.hasH1Gradient.hardy (isRelative_posL (0 : Fin 1)) 0).1
    simpa only [hnorm] using this
  have h2 : Integrable fun x => ‖x‖⁻¹ • η x := by
    have h3 : IntegrableOn (fun x => ‖x‖⁻¹ • η x) (tsupport η) volume := by
      have : IsFiniteMeasure (volume.restrict (tsupport η)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hη.compact.isCompact.measure_lt_top⟩
      exact (h1.restrict _).integrable (by norm_num)
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h3
    exact subset_tsupport _ fun h => hx (by simp [h])
  have h4 : Integrable fun x => |η x| * (2 + ‖x‖) :=
    (hη.smooth.continuous.abs.mul (continuous_const.add continuous_norm)
      ).integrable_of_hasCompactSupport (hη.compact.norm.mul_right)
  refine ((h4.add h2.abs).const_mul |A|).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (hη.smooth.continuous.abs.measurable.mul (by fun_prop)).aestronglyMeasurable
  · have h5 : 0 ≤ ‖x‖ := norm_nonneg x
    have h6 : (1 + ‖x‖) * (1 + ‖x‖⁻¹) ≤ (2 + ‖x‖) + ‖x‖⁻¹ := by
      rcases h5.eq_or_lt with h | h
      · rw [← h]; norm_num
      · field_simp; nlinarith
    have h7 : 0 ≤ (1 + ‖x‖) * (1 + ‖x‖⁻¹) := by positivity
    simp only [Pi.add_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg h7,
      abs_of_nonneg (inv_nonneg.2 h5)]
    calc _ = |A| * (|η x| * ((1 + ‖x‖) * (1 + ‖x‖⁻¹))) := by ring
      _ ≤ |A| * (|η x| * ((2 + ‖x‖) + ‖x‖⁻¹)) := by gcongr
      _ = _ := by ring

variable (c α v) in
/-- `(c + v · x) e^{-α|x|}` -/
def orbital (x : Config 1) : ℝ := poly c v x * Real.exp (-α * ‖x‖)

variable (c α v) in
def orbitalGradient (i : Fin 1 × Fin 3) (x : Config 1) : ℝ :=
  (v i - α * poly c v x * (x i * ‖x‖⁻¹)) * Real.exp (-α * ‖x‖)

variable (c α v) in
def orbitalLaplacian (x : Config 1) : ℝ :=
  (poly c v x * (α ^ 2 - 2 * α * ‖x‖⁻¹) - 2 * α * (⟪v, x⟫_ℝ * ‖x‖⁻¹)) * Real.exp (-α * ‖x‖)

lemma tendsto_root (x : Config 1) :
    Tendsto (fun k : ℕ => root (1 / ((k : ℝ) + 1)) x) atTop (𝓝 ‖x‖) := by
  have h : Continuous fun ε : ℝ => root ε x := by unfold root; fun_prop
  have h1 := (h.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : root 0 x = ‖x‖ := by simp [root, Real.sqrt_sq (norm_nonneg x)]
  rwa [h2] at h1

lemma ae_ne_zero : ∀ᵐ x : Config 1, x ≠ 0 := by
  rw [ae_iff]
  simp

lemma tendsto_integral {η : Config 1 → ℝ} (hη : IsTest η) {F : ℕ → Config 1 → ℝ}
    {G : Config 1 → ℝ} (hF : ∀ k, Continuous (F k)) {A : ℝ}
    (hA : ∀ k, ∀ x ≠ 0, |F k x| ≤ A * ((1 + ‖x‖) * (1 + ‖x‖⁻¹)))
    (h : ∀ x ≠ 0, Tendsto (fun k => F k x) atTop (𝓝 (G x))) :
    Tendsto (fun k => ∫ x, η x * F k x) atTop (𝓝 (∫ x, η x * G x)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun k => (hη.smooth.continuous.mul (hF k)).aestronglyMeasurable) (integrable_bound hη A)
    (fun k => ?_) ?_
  · filter_upwards [ae_ne_zero] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA k x hx) (abs_nonneg _)
  · filter_upwards [ae_ne_zero] with x hx
    exact (h x hx).const_mul _

lemma abs_poly_le (x : Config 1) : |poly c v x| ≤ (|c| + ‖v‖) * (1 + ‖x‖) := by
  have h1 := abs_real_inner_le_norm v x
  have h2 := abs_add_le c ⟪v, x⟫_ℝ
  have h3 := mul_nonneg (abs_nonneg c) (norm_nonneg x)
  have h4 := norm_nonneg v
  unfold poly
  linarith

lemma root_inv_le (hε : 0 < ε) {x : Config 1} (hx : x ≠ 0) :
    (root ε x)⁻¹ ≤ ‖x‖⁻¹ ∧ ‖x‖ * (root ε x)⁻¹ ≤ 1 := by
  have h1 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖x‖ ≤ root ε x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  refine ⟨inv_anti₀ h1 h2, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (root_pos hε x)]
  exact h2

lemma exp_root_le (hα : 0 ≤ α) (x : Config 1) : Real.exp (-α * root ε x) ≤ 1 := by
  have h : 0 ≤ root ε x := Real.sqrt_nonneg _
  exact Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hα h])

lemma abs_mul_exp_root_le (hα : 0 ≤ α) (a : ℝ) (x : Config 1) :
    |a * Real.exp (-α * root ε x)| ≤ |a| := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_root_le hα x)

/-- The weak gradient. -/
lemma weak_gradient (hα : 0 ≤ α) {η : Config 1 → ℝ} (hη : IsTest η) (i : Fin 1 × Fin 3) :
    ∫ x, partialDeriv i η x * orbital c α v x = -∫ x, η x * orbitalGradient c α v i x := by
  have hε : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  set M := |c| + ‖v‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 := tendsto_integral (hη.partialDeriv i) (G := orbital c α v) (A := M)
    (fun k => (contDiff_approx (c := c) (α := α) (v := v) (hε k)).continuous)
    (fun k x hx => ?_) (fun x hx => ?_)
  · have h2 := tendsto_integral hη (G := orbitalGradient c α v i) (A := M + α * M)
      (fun k => (contDiff_partialDeriv
        (contDiff_approx (c := c) (α := α) (v := v) (hε k)) i).continuous)
      (fun k x hx => ?_) (fun x hx => ?_)
    · simp_rw [integral_partialDeriv_mul hη (contDiff_approx (hε _)) i] at h1
      exact tendsto_nhds_unique h1 h2.neg
    · rw [partialDeriv_approx (hε k)]
      refine (abs_mul_exp_root_le hα _ x).trans ?_
      have h3 := abs_poly_le (c := c) (v := v) x
      have h4 := (root_inv_le (hε k) hx).2
      have h5 : |x i * (root (1 / ((k : ℝ) + 1)) x)⁻¹| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 (root_pos (hε k) x))]
        exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i)
          (inv_pos.2 (root_pos (hε k) x)).le).trans h4
      have h6 : |v i| ≤ M := (PiLp.norm_apply_le v i).trans (by simp [hM])
      have h7 : 0 ≤ ‖x‖⁻¹ := by positivity
      have h8 := norm_nonneg x
      calc _ ≤ |v i| + |α * poly c v x * (x i * (root (1 / ((k : ℝ) + 1)) x)⁻¹)| := abs_sub _ _
        _ ≤ M + α * (M * (1 + ‖x‖)) * 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hα]
          gcongr
        _ ≤ M * ((1 + ‖x‖) * (1 + ‖x‖⁻¹)) + α * M * ((1 + ‖x‖) * (1 + ‖x‖⁻¹)) := by
          have h9 : 1 ≤ (1 + ‖x‖) * (1 + ‖x‖⁻¹) := by nlinarith [mul_nonneg h8 h7]
          have h10 : 1 + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖x‖⁻¹) := by nlinarith [mul_nonneg h8 h7]
          have h11 := mul_le_mul_of_nonneg_left h9 hM0
          have h12 := mul_le_mul_of_nonneg_left h10 (mul_nonneg hα hM0)
          linarith
        _ = _ := by ring
    · simp_rw [partialDeriv_approx (hε _)]
      have h3 := tendsto_root x
      have h4 := h3.inv₀ (norm_ne_zero_iff.2 hx)
      exact ((((h4.const_mul (x i)).const_mul (α * poly c v x)).const_sub (v i)).mul
        ((Real.continuous_exp.tendsto _).comp (h3.const_mul (-α))))
  · refine (abs_mul_exp_root_le hα _ x).trans ((abs_poly_le x).trans ?_)
    have h7 : 0 ≤ ‖x‖⁻¹ := by positivity
    have h8 := norm_nonneg x
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h8 h7]) hM0
  · exact ((Real.continuous_exp.tendsto _).comp ((tendsto_root x).const_mul (-α))).const_mul _

/-- The weak Laplacian. -/
lemma weak_laplacian (hα : 0 ≤ α) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ x, Δ η x * orbital c α v x = ∫ x, η x * orbitalLaplacian c α v x := by
  have hε : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k => by positivity
  set M := |c| + ‖v‖ with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 := tendsto_integral (isTest_laplacian hη) (G := orbital c α v) (A := M)
    (fun k => (contDiff_approx (c := c) (α := α) (v := v) (hε k)).continuous)
    (fun k x hx => ?_) (fun x hx => ?_)
  · have h2 := tendsto_integral hη (G := orbitalLaplacian c α v)
      (A := M * (α ^ 2 + 4 * α) + 2 * α * M)
      (fun k => (contDiff_laplacian
        (contDiff_approx (c := c) (α := α) (v := v) (hε k))).continuous)
      (fun k x hx => ?_) (fun x hx => ?_)
    · simp_rw [integral_laplacian_mul hη (contDiff_approx (hε _))] at h1
      exact tendsto_nhds_unique h1 h2
    · rw [laplacian_approx (hε k)]
      refine (abs_mul_exp_root_le hα _ x).trans ?_
      have h3 := abs_poly_le (c := c) (v := v) x
      obtain ⟨h4, h5⟩ := root_inv_le (hε k) hx
      have h6 := inv_pos.2 (root_pos (hε k) x)
      set s := (root (1 / ((k : ℝ) + 1)) x)⁻¹
      have h7 : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
      have h8 := norm_nonneg x
      have h9 : ‖x‖ ^ 2 * s ^ 2 ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by positivity) h5
      have h10 : ‖x‖ ^ 2 * s ^ 3 ≤ ‖x‖⁻¹ := by
        have := mul_le_mul_of_nonneg_right h9 h6.le
        nlinarith
      have h11 : |⟪v, x⟫_ℝ * s| ≤ M := by
        rw [abs_mul, abs_of_pos h6]
        have := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x) h6.le
        have h12 : ‖v‖ ≤ M := by simp [hM]
        nlinarith [norm_nonneg v]
      have h12 : |α ^ 2 * (‖x‖ ^ 2 * s ^ 2) - α * (3 * s - ‖x‖ ^ 2 * s ^ 3)| ≤
          α ^ 2 + 4 * α * ‖x‖⁻¹ := by
        have a1 : 0 ≤ ‖x‖ ^ 2 * s ^ 2 := by positivity
        have a2 : 0 ≤ ‖x‖ ^ 2 * s ^ 3 := by positivity
        have a3 := mul_le_mul_of_nonneg_left h9 (sq_nonneg α)
        have a4 := mul_le_mul_of_nonneg_left h10 hα
        have a5 := mul_le_mul_of_nonneg_left h4 hα
        have a6 := mul_nonneg hα a2
        have a7 := mul_nonneg hα h6.le
        have a8 := mul_nonneg (sq_nonneg α) a1
        have a9 := mul_nonneg hα h7.le
        rw [abs_le]
        constructor <;> nlinarith
      calc _ ≤ |poly c v x * (α ^ 2 * (‖x‖ ^ 2 * s ^ 2) - α * (3 * s - ‖x‖ ^ 2 * s ^ 3))| +
            |2 * α * (⟪v, x⟫_ℝ * s)| := abs_sub _ _
        _ ≤ M * (1 + ‖x‖) * (α ^ 2 + 4 * α * ‖x‖⁻¹) + 2 * α * M := by
          rw [abs_mul, abs_mul (2 * α), abs_of_nonneg (by positivity : 0 ≤ 2 * α)]
          gcongr
        _ ≤ M * (1 + ‖x‖) * ((α ^ 2 + 4 * α) * (1 + ‖x‖⁻¹)) +
            2 * α * M * ((1 + ‖x‖) * (1 + ‖x‖⁻¹)) := by
          have b1 : α ^ 2 + 4 * α * ‖x‖⁻¹ ≤ (α ^ 2 + 4 * α) * (1 + ‖x‖⁻¹) := by
            nlinarith [mul_nonneg (sq_nonneg α) h7.le]
          have b2 : 1 ≤ (1 + ‖x‖) * (1 + ‖x‖⁻¹) := by nlinarith [mul_nonneg h8 h7.le]
          have b3 := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ M * (1 + ‖x‖))
          have b4 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * α * M)
          linarith
        _ = _ := by ring
    · simp_rw [laplacian_approx (hε _)]
      have h3 := tendsto_root x
      have h0 := norm_ne_zero_iff.2 hx
      have h4 := h3.inv₀ h0
      have h5 := (((((h4.pow 2).const_mul (‖x‖ ^ 2)).const_mul (α ^ 2)).sub
        (((h4.const_mul 3).sub ((h4.pow 3).const_mul (‖x‖ ^ 2))).const_mul α)).const_mul
          (poly c v x)).sub ((h4.const_mul ⟪v, x⟫_ℝ).const_mul (2 * α))
      have h6 := h5.mul ((Real.continuous_exp.tendsto _).comp (h3.const_mul (-α)))
      have h7 : orbitalLaplacian c α v x = (poly c v x * (α ^ 2 * (‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2) -
          α * (3 * ‖x‖⁻¹ - ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 3)) - 2 * α * (⟪v, x⟫_ℝ * ‖x‖⁻¹)) *
            Real.exp (-α * ‖x‖) := by
        unfold orbitalLaplacian
        field_simp
        ring
      rw [h7]
      exact h6
  · refine (abs_mul_exp_root_le hα _ x).trans ((abs_poly_le x).trans ?_)
    have h7 : 0 ≤ ‖x‖⁻¹ := by positivity
    have h8 := norm_nonneg x
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h8 h7]) hM0
  · exact ((Real.continuous_exp.tendsto _).comp ((tendsto_root x).const_mul (-α))).const_mul _

/-! ## The eigenvectors -/

lemma memLp_of_exp {f : Config 1 → ℂ} (hf : AEStronglyMeasurable f volume) {A γ : ℝ} (hγ : 0 < γ)
    (h : ∀ x, ‖f x‖ ≤ A * ((1 + ‖x‖) * Real.exp (-γ * ‖x‖))) : MemLp f 2 volume := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h 0)
  have h1 : ∀ x : Config 1, (1 + ‖x‖) * Real.exp (-γ * ‖x‖) ≤
      6 / γ ^ 3 * Real.exp γ * (1 + ‖x‖) ^ (-2 : ℝ) := by
    intro x
    have h2 : 0 < 1 + ‖x‖ := by positivity
    have h3 := Real.pow_div_factorial_le_exp (γ * (1 + ‖x‖)) (by positivity) 3
    have h4 : Real.exp (-γ * ‖x‖) = Real.exp γ / Real.exp (γ * (1 + ‖x‖)) := by
      rw [← Real.exp_sub]; ring_nf
    have h5 : (1 + ‖x‖) ^ (-2 : ℝ) = ((1 + ‖x‖) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h2.le]; norm_num
    rw [h4, h5, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
    have h6 : (3 : ℕ).factorial = 6 := rfl
    rw [h6, mul_pow] at h3
    have h7 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ 6 / γ ^ 3 * Real.exp γ * ((1 + ‖x‖) ^ 2)⁻¹)
    refine le_trans (le_of_eq ?_) h7
    push_cast
    field_simp
  rw [← memLp_norm_iff hf]
  refine (memLp_two_iff_integrable_sq hf.norm).2 ?_
  have h2 : Integrable fun x : Config 1 => (1 + ‖x‖) ^ (-4 : ℝ) :=
    integrable_one_add_norm (by simp; norm_num)
  refine (h2.const_mul ((A * (6 / γ ^ 3 * Real.exp γ)) ^ 2)).mono' (hf.norm.pow 2)
    (ae_of_all _ fun x => ?_)
  have h3 : ‖f x‖ ≤ A * (6 / γ ^ 3 * Real.exp γ) * (1 + ‖x‖) ^ (-2 : ℝ) := by
    rw [mul_assoc]
    exact (h x).trans (mul_le_mul_of_nonneg_left (h1 x) hA)
  have h4 : ((1 + ‖x‖) ^ (-2 : ℝ)) ^ 2 = (1 + ‖x‖) ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.norm_of_nonneg (by positivity), ← h4, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- One nucleus of charge `Z` at the origin. -/
def atom (Z : ℝ) (hZ : 0 < Z) : Molecule where
  numNuclei := 1
  position _ := 0
  charge _ := Z
  position_injective := Function.injective_of_subsingleton _
  charge_pos _ := hZ

variable (c α v) in
/-- The orbital with spin up. -/
def state (σ : Spins 1) (x : Config 1) : ℂ := if σ 0 = 0 then (orbital c α v x : ℂ) else 0

lemma norm_pos_zero (x : Config 1) : ‖pos x 0‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, pos, Fintype.sum_prod_type]

lemma coulombEnergy_atom {Z : ℝ} (hZ : 0 < Z) (x : Config 1) :
    (atom Z hZ).coulombEnergy x = -(Z * ‖x‖⁻¹) := by
  have h : ∑ j : Fin 1, (atom Z hZ).potential (pos x j) = Z * ‖x‖⁻¹ := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change ∑ _a : Fin 1, Z / dist (pos x 0) 0 = _
    simp [norm_pos_zero, div_eq_mul_inv]
  rw [Molecule.coulombEnergy, h]
  simp

lemma continuous_orbital : Continuous (orbital c α v) :=
  contDiff_poly.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))

lemma measurable_orbitalGradient (i : Fin 1 × Fin 3) : Measurable (orbitalGradient c α v i) := by
  have := (contDiff_poly (c := c) (v := v)).continuous.measurable
  unfold orbitalGradient
  fun_prop

lemma abs_orbital_le (x : Config 1) :
    |orbital c α v x| ≤ (|c| + ‖v‖) * ((1 + ‖x‖) * Real.exp (-α * ‖x‖)) := by
  rw [orbital, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_poly_le x) (Real.exp_pos _).le

lemma memLp_exp_orbital {t : ℝ} (ht : t < α) :
    MemLp (fun x => Real.exp (t * ‖x‖) • (orbital c α v x : ℂ)) 2 volume := by
  refine memLp_of_exp (A := |c| + ‖v‖) ?_ (sub_pos.2 ht) fun x => ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).smul
      (Complex.continuous_ofReal.comp continuous_orbital)).aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (abs_orbital_le x) (Real.exp_pos _).le).trans (le_of_eq ?_)
    have h : Real.exp (-(α - t) * ‖x‖) = Real.exp (t * ‖x‖) * Real.exp (-α * ‖x‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [h]
    ring

lemma hasH1Gradient_orbital (hα : 0 < α) :
    HasH1Gradient (fun x => (orbital c α v x : ℂ)) fun i x => (orbitalGradient c α v i x : ℂ) where
  memLp := by simpa using memLp_exp_orbital (c := c) (v := v) hα
  memLp_gradient i := by
    refine memLp_of_exp (A := ‖v‖ + α * (|c| + ‖v‖))
      (Complex.measurable_ofReal.comp (measurable_orbitalGradient i)).aestronglyMeasurable hα
      fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, orbitalGradient, abs_mul,
      abs_of_pos (Real.exp_pos _), ← mul_assoc (‖v‖ + _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : |x i * ‖x‖⁻¹| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x)), ← div_eq_mul_inv]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le x i) (norm_nonneg x)
    have h2 : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    have h3 := abs_poly_le (c := c) (v := v) x
    have h4 := norm_nonneg x
    calc _ ≤ |v i| + |α * poly c v x * (x i * ‖x‖⁻¹)| := abs_sub _ _
      _ ≤ ‖v‖ + α * ((|c| + ‖v‖) * (1 + ‖x‖)) * 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hα]
        gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg v) h4]
  weak η hη i := by
    have h := weak_gradient (c := c) (v := v) hα.le hη i
    simp only [Complex.real_smul, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_complex_ofReal, h, Complex.ofReal_neg]

lemma equation_orbital {Z : ℝ} (hZ : 0 < Z) (hα : 0 < α)
    (h : ∀ x, α * (poly c v x + ⟪v, x⟫_ℝ) = Z * poly c v x) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ x, ((atom Z hZ).hamiltonian η x - -(1 / 2 * α ^ 2) * η x) • (orbital c α v x : ℂ) = 0 := by
  have h1 := weak_laplacian (c := c) (v := v) hα.le hη
  have hb : ∀ {g : Config 1 → ℝ}, Measurable g → ∀ A,
      (∀ x ≠ 0, |g x| ≤ A * ((1 + ‖x‖) * (1 + ‖x‖⁻¹))) → Integrable fun x => η x * g x := by
    intro g hg A hA
    refine (integrable_bound hη A).mono'
      (hη.smooth.continuous.measurable.mul hg).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg _)
  have hm := (continuous_orbital (c := c) (α := α) (v := v)).measurable
  have h2 : ∀ x, |orbital c α v x| ≤ (|c| + ‖v‖) * (1 + ‖x‖) := fun x => by
    refine (abs_orbital_le x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hα.le (norm_nonneg x)]))
  have h3 : Integrable fun x => η x * ((-(Z * ‖x‖⁻¹) + 1 / 2 * α ^ 2) * orbital c α v x) := by
    refine hb (by fun_prop) ((Z + 1 / 2 * α ^ 2) * (|c| + ‖v‖)) fun x hx => ?_
    have h4 : 0 ≤ ‖x‖⁻¹ := by positivity
    have h5 : |-(Z * ‖x‖⁻¹) + 1 / 2 * α ^ 2| ≤ (Z + 1 / 2 * α ^ 2) * (1 + ‖x‖⁻¹) := by
      have := mul_nonneg hZ.le h4
      have := mul_nonneg (sq_nonneg α) h4
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg α]
    rw [abs_mul]
    refine (mul_le_mul h5 (h2 x) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have h4 : Integrable fun x => Δ η x * orbital c α v x :=
    ((isTest_laplacian hη).smooth.continuous.mul
      continuous_orbital).integrable_of_hasCompactSupport (isTest_laplacian hη).compact.mul_right
  have h5 : ∀ᵐ x, η x * orbitalLaplacian c α v x =
      2 * (η x * ((-(Z * ‖x‖⁻¹) + 1 / 2 * α ^ 2) * orbital c α v x)) := by
    filter_upwards [ae_ne_zero] with x _
    have h6 := h x
    unfold orbitalLaplacian orbital
    linear_combination (-2 * η x * ‖x‖⁻¹ * Real.exp (-α * ‖x‖)) * h6
  rw [integral_congr_ae h5, integral_const_mul] at h1
  have h7 : ∀ x, ((atom Z hZ).hamiltonian η x - -(1 / 2 * α ^ 2) * η x) • (orbital c α v x : ℂ) =
      ((-(1 / 2) * (Δ η x * orbital c α v x) +
        η x * ((-(Z * ‖x‖⁻¹) + 1 / 2 * α ^ 2) * orbital c α v x) : ℝ) : ℂ) := by
    intro x
    rw [Molecule.hamiltonian, coulombEnergy_atom, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  simp_rw [h7]
  rw [integral_complex_ofReal, integral_add (h4.const_mul _) h3, integral_const_mul, h1]
  simp

/-- The state is a localized eigenvector with the energy `-α²/2`. -/
theorem isLocalizedEigenvector {Z : ℝ} (hZ : 0 < Z) (hα : 0 < α)
    (h : ∀ x, α * (poly c v x + ⟪v, x⟫_ℝ) = Z * poly c v x) (h0 : ∃ x, poly c v x ≠ 0) :
    IsLocalizedEigenvector (atom Z hZ) (-(1 / 2 * α ^ 2)) (state c α v) where
  ne_zero := by
    refine ⟨fun _ => 0, fun h1 => ?_⟩
    obtain ⟨x, hx⟩ := h0
    have h2 : (fun x => (orbital c α v x : ℂ)) = 0 :=
      (Complex.continuous_ofReal.comp continuous_orbital).ae_eq_iff_eq volume continuous_zero |>.1
        (by
          have h3 : state c α v (fun _ => 0) = fun x => (orbital c α v x : ℂ) := by
            funext x; simp [state]
          rwa [h3] at h1)
    have h3 := congrFun h2 x
    simp [orbital, hx] at h3
  antisymmetric π σ := ae_of_all _ fun x => by
    have h1 : permute 1 x = x := rfl
    simp [Subsingleton.elim π 1, h1]
  solution σ := by
    by_cases hσ : σ 0 = 0
    · have h1 : state c α v σ = fun x => (orbital c α v x : ℂ) := by funext x; simp [state, hσ]
      rw [h1]
      exact ⟨⟨_, hasH1Gradient_orbital hα⟩, fun η hη => equation_orbital hZ hα h hη,
        α / 2, by positivity, memLp_exp_orbital (by linarith)⟩
    · have h1 : state c α v σ = fun _ => 0 := by funext x; simp [state, hσ]
      rw [h1]
      exact ⟨⟨fun _ _ => 0, by simp, by simp, fun η _ i => by simp⟩, fun η _ => by simp, 1,
        one_pos, by simp⟩

/-! ## The checks -/

/-- Escape data exist, the electron leaves alone, and its rate is `α`: this follows from the
statement about the electrons that are left. -/
theorem escape {Z : ℝ} (hZ : 0 < Z) (hα : 0 < α)
    (h : ∀ x, α * (poly c v x + ⟪v, x⟫_ℝ) = Z * poly c v x) (h0 : ∃ x, poly c v x ≠ 0) :
    (∃ (m q : ℕ) (e : Division 1 m q) (D : ℝ) (𝒞 : Set (Config m)),
      IsEscape (state c α v) e D 𝒞) ∧
    ∀ (m q : ℕ) (e : Division 1 m q) (D : ℝ) (𝒞 : Set (Config m)),
      IsEscape (state c α v) e D 𝒞 → m = 1 ∧ q = 0 ∧ D = α := by
  have hΨ := isLocalizedEigenvector hZ hα h h0
  refine ⟨escapeExists weightedIdentity _ _ _ _ le_rfl hΨ, fun m q e D 𝒞 he => ?_⟩
  have h1 : m + q = 1 := by simpa using Fintype.card_congr e
  have h2 := he.leaving_pos
  obtain rfl : q = 0 := by omega
  obtain ⟨w, hw, -⟩ := ionAtInfinity (stayingEstimate weightedIdentity)
    (slowVariation weightedIdentity) localCompactness _ _ _ _ _ _ _ _ _ hΨ he
  have h3 := hw.energy_eq_zero
  refine ⟨by omega, rfl, ?_⟩
  nlinarith [he.rate_pos]

/-- The rate of `e^{-Zr}` is `Z`, directly from the definition of escape data. -/
theorem rate_ground {Z : ℝ} {m q : ℕ} {e : Division 1 m q} {D : ℝ} {𝒞 : Set (Config m)}
    (he : IsEscape (state 1 Z 0) e D 𝒞) : D = Z := by
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · have h1 := he.rate_below Z h fun _ => 0
    have h2 : (fun x => Real.exp (Z * ‖x‖) • state 1 Z 0 (fun _ => 0) x) = fun _ => (1 : ℂ) := by
      funext x
      simp only [state, ite_true, orbital, poly, inner_zero_left, add_zero, one_mul]
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    rw [h2, memLp_const_iff (by norm_num) (by norm_num)] at h1
    simp at h1
  · obtain ⟨σ, hσ⟩ := he.rate_above ((D + Z) / 2) (by linarith) 0
    refine hσ ?_
    by_cases h1 : σ 0 = 0
    · simpa [norm_pos_zero, state, h1] using
        memLp_exp_orbital (c := 1) (v := 0) (by linarith : (D + Z) / 2 < Z)
    · simp [state, h1]

lemma setOf_dist_pos (r : ℝ) : {x : Config 1 | dist (pos x 0) 0 < r} = Metric.ball 0 r := by
  ext x
  simp [norm_pos_zero]

lemma volume_ball {r : ℝ} (hr : 0 < r) : volume.real (Metric.ball (0 : Config 1) r) =
    r ^ 3 * volume.real (Metric.ball (0 : Config 1) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]
  simp

lemma integrableOn_state_sq (hα : 0 < α) (σ : Spins 1) (s : Set (Config 1)) :
    IntegrableOn (fun x => ‖state c α v σ x‖ ^ 2) s := by
  refine Integrable.integrableOn ?_
  by_cases h : σ 0 = 0
  · simpa [state, h] using (hasH1Gradient_orbital (c := c) (v := v) hα).memLp.integrable_norm_pow
      two_ne_zero
  · simp [state, h]

/-- The state with the angular factor vanishes at the nucleus. -/
theorem vanishes_excited (hα : 0 < α) : VanishesAt 0 (state 0 α v) := by
  intro σ j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  set V := volume.real (Metric.ball (0 : Config 1) 1)
  have h1 : Tendsto (fun r : ℝ => ‖v‖ ^ 2 * V * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => ‖v‖ ^ 2 * V * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [setOf_dist_pos, div_le_iff₀ (by positivity)]
    refine (setIntegral_mono_on (integrableOn_state_sq hα σ _)
      (integrableOn_const (C := ‖v‖ ^ 2 * r ^ 2) measure_ball_lt_top.ne) measurableSet_ball
        fun x hx => ?_).trans ?_
    · have h2 : ‖x‖ ≤ r := (mem_ball_zero_iff.1 hx).le
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      by_cases h : σ 0 = 0
      · simp only [state, h, ite_true, Complex.norm_real, Real.norm_eq_abs, orbital, poly, zero_add]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h3 : Real.exp (-α * ‖x‖) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hα.le (norm_nonneg x)])
        exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans
          ((abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v)))
      · simp only [state, h, ite_false, norm_zero]
        positivity
    · rw [setIntegral_const, volume_ball hr, smul_eq_mul]
      exact le_of_eq (by ring)

/-- The state `e^{-Zr}` does not vanish at the nucleus. -/
theorem not_vanishes_ground {Z : ℝ} (hZ : 0 < Z) : ¬ VanishesAt 0 (state 1 Z 0) := by
  intro h
  set V := volume.real (Metric.ball (0 : Config 1) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have h1 : Real.exp (-Z) ^ 2 * V ≤ 0 := by
    refine ge_of_tendsto (h (fun _ => 0) 0) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r ⟨hr, hr1⟩
    rw [setOf_dist_pos, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-Z) ^ 2) measure_ball_lt_top.ne)
      (integrableOn_state_sq hZ _ _) measurableSet_ball fun x hx => ?_)
    · rw [setIntegral_const, volume_ball hr, smul_eq_mul]
      exact le_of_eq (by ring)
    · have h2 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le.trans hr1.le
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
      simp only [state, ite_true, Complex.norm_real, Real.norm_eq_abs, orbital, poly,
        inner_zero_left, add_zero, one_mul, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : 0 < Real.exp (-Z) ^ 2 * V := by positivity
  linarith

/-- The state `e^{-Zr}`: energy `-Z²/2`, rate `Z`, no zero at the nucleus. -/
example (Z : ℝ) (hZ : 0 < Z) :
    IsLocalizedEigenvector (atom Z hZ) (-(1 / 2 * Z ^ 2)) (state 1 Z 0) ∧
    ¬ VanishesAt 0 (state 1 Z 0) ∧
    ∃ (e : Division 1 1 0) (𝒞 : Set (Config 1)), IsEscape (state 1 Z 0) e Z 𝒞 := by
  have h : ∀ x, Z * (poly 1 0 x + ⟪(0 : Config 1), x⟫_ℝ) = Z * poly 1 0 x := fun x => by simp
  have h0 : ∃ x, poly 1 0 x ≠ 0 := ⟨0, by simp [poly]⟩
  refine ⟨isLocalizedEigenvector hZ hZ h h0, not_vanishes_ground hZ, ?_⟩
  obtain ⟨⟨m, q, e, D, 𝒞, he⟩, h1⟩ := escape hZ hZ h h0
  obtain ⟨rfl, rfl, rfl⟩ := h1 _ _ _ _ _ he
  exact ⟨e, 𝒞, he⟩

/-- The state `(v · x) e^{-Zr/2}`: energy `-Z²/8`, rate `Z/2`, a zero at the nucleus. -/
example (Z : ℝ) (hZ : 0 < Z) (v : Config 1) (hv : v ≠ 0) :
    IsLocalizedEigenvector (atom Z hZ) (-(1 / 8 * Z ^ 2)) (state 0 (Z / 2) v) ∧
    VanishesAt 0 (state 0 (Z / 2) v) ∧
    ∃ (e : Division 1 1 0) (𝒞 : Set (Config 1)), IsEscape (state 0 (Z / 2) v) e (Z / 2) 𝒞 := by
  have h : ∀ x, Z / 2 * (poly 0 v x + ⟪v, x⟫_ℝ) = Z * poly 0 v x := fun x => by
    simp only [poly]; ring
  have h0 : ∃ x, poly 0 v x ≠ 0 := ⟨v, by simpa [poly] using hv⟩
  have h2 : 0 < Z / 2 := by positivity
  refine ⟨?_, vanishes_excited h2, ?_⟩
  · have := isLocalizedEigenvector hZ h2 h h0
    convert this using 1
    ring
  obtain ⟨⟨m, q, e, D, 𝒞, he⟩, h1⟩ := escape hZ h2 h h0
  obtain ⟨rfl, rfl, rfl⟩ := h1 _ _ _ _ _ he
  exact ⟨e, 𝒞, he⟩

end Hydrogen
