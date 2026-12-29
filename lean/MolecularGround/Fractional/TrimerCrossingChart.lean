module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.Cutoffs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The scaled upper polar chart for the trimer crossing

In the centered orthonormal trimer coordinates, chart coordinates are
the radius, followed by `D ωₓ,D ωᵧ`. Everything here is independent of
the signed crossing channel.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The square of the third coordinate of the angular point on the sphere of radius `D`. -/
def northSquare (D : ℝ) (p : R3) : ℝ := D ^ 2 - p 1 ^ 2 - p 2 ^ 2

def north (D : ℝ) (p : R3) : ℝ := Real.sqrt (northSquare D p)

/-- The radius is positive and the angular point is strictly in the upper chart. -/
def chartSource (D : ℝ) : Set R3 := {p | 0 < p 0 ∧ 0 < northSquare D p}

/-- The scaled upper polar chart in centered orthonormal coordinates. -/
def crossingChart (D : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0 * p 1 / D, p 0 * p 2 / D, p 0 * north D p / D]

/-- The inverse radius and the two scaled horizontal direction coordinates. -/
def crossingCoordinates (D : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 ![‖x‖, D * x 0 / ‖x‖, D * x 1 / ‖x‖]

@[simp] theorem crossingChart_first (D : ℝ) (p : R3) :
    crossingChart D p 0 = p 0 * p 1 / D := rfl

@[simp] theorem crossingChart_second (D : ℝ) (p : R3) :
    crossingChart D p 1 = p 0 * p 2 / D := rfl

@[simp] theorem crossingChart_third (D : ℝ) (p : R3) :
    crossingChart D p 2 = p 0 * north D p / D := rfl

theorem chartSource_isOpen (D : ℝ) : IsOpen (chartSource D) := by
  change IsOpen ({p : R3 | 0 < p 0} ∩ {p : R3 | 0 < northSquare D p})
  refine (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter ?_
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  exact isOpen_lt continuous_const ((continuous_const.sub (h1.pow 2)).sub (h2.pow 2))

theorem north_pos {D : ℝ} {p : R3} (hp : p ∈ chartSource D) : 0 < north D p :=
  Real.sqrt_pos.mpr hp.2

theorem north_sq {D : ℝ} {p : R3} (hp : p ∈ chartSource D) :
    north D p ^ 2 = D ^ 2 - p 1 ^ 2 - p 2 ^ 2 := Real.sq_sqrt hp.2.le

theorem north_le_D {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D) :
    north D p ≤ D := by
  apply (sq_le_sq₀ (north_pos hp).le hD.le).mp
  rw [north_sq hp]
  linarith [sq_nonneg (p 1), sq_nonneg (p 2)]

theorem norm_crossingChart {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D) :
    ‖crossingChart D p‖ = p 0 := by
  apply (pow_left_inj₀ (norm_nonneg _) hp.1.le two_ne_zero).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, crossingChart_first, crossingChart_second, crossingChart_third]
  rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, north_sq hp]
  field_simp [hD.ne']
  ring

theorem coordinates_chart {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D) :
    crossingCoordinates D (crossingChart D p) = p := by
  ext i
  fin_cases i
  · change ‖crossingChart D p‖ = p 0
    exact norm_crossingChart hD hp
  · change D * crossingChart D p 0 / ‖crossingChart D p‖ = p 1
    rw [crossingChart_first, norm_crossingChart hD hp]
    field_simp [hD.ne', hp.1.ne']
  · change D * crossingChart D p 1 / ‖crossingChart D p‖ = p 2
    rw [crossingChart_second, norm_crossingChart hD hp]
    field_simp [hD.ne', hp.1.ne']

theorem crossingChart_injOn {D : ℝ} (hD : 0 < D) :
    InjOn (crossingChart D) (chartSource D) := by
  intro p hp q hq heq
  rw [← coordinates_chart hD hp, heq, coordinates_chart hD hq]

theorem crossingChart_third_pos {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D) :
    0 < crossingChart D p 2 := by
  rw [crossingChart_third]
  exact div_pos (mul_pos hp.1 (north_pos hp)) hD

def upperHalf : Set R3 := {x | 0 < x 2}

theorem upperHalf_isOpen : IsOpen upperHalf :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous

theorem norm_pos_of_upperHalf {x : R3} (hx : x ∈ upperHalf) : 0 < ‖x‖ := by
  refine norm_pos_iff.mpr fun he => ?_
  have h : 0 < x 2 := hx
  rw [he] at h
  simp at h

/-- The inverse coordinates cover the entire upper half-space. -/
theorem chart_coordinates {D : ℝ} (hD : 0 < D) {x : R3} (hx : x ∈ upperHalf) :
    crossingCoordinates D x ∈ chartSource D ∧ crossingChart D (crossingCoordinates D x) = x := by
  let p := crossingCoordinates D x
  have hx₀ : 0 < ‖x‖ := norm_pos_of_upperHalf hx
  have hx₂ : 0 < x 2 := hx
  have hNorm := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_three] at hNorm
  simp only [Real.norm_eq_abs, sq_abs] at hNorm
  have hS : northSquare D p = (D * x 2 / ‖x‖) ^ 2 := by
    change D ^ 2 - (D * x 0 / ‖x‖) ^ 2 - (D * x 1 / ‖x‖) ^ 2 =
      (D * x 2 / ‖x‖) ^ 2
    field_simp [hx₀.ne']
    linear_combination hNorm
  have hp : p ∈ chartSource D := by
    refine ⟨hx₀, ?_⟩
    rw [hS]
    positivity
  have hnorth : north D p = D * x 2 / ‖x‖ := by
    rw [north, hS, Real.sqrt_sq (by positivity)]
  refine ⟨hp, ?_⟩
  ext i
  fin_cases i
  · change ‖x‖ * (D * x 0 / ‖x‖) / D = x 0
    field_simp [hx₀.ne', hD.ne']
  · change ‖x‖ * (D * x 1 / ‖x‖) / D = x 1
    field_simp [hx₀.ne', hD.ne']
  · change ‖x‖ * north D p / D = x 2
    rw [hnorth]
    field_simp [hx₀.ne', hD.ne']

theorem crossingCoordinates_continuousOn (D : ℝ) : ContinuousOn (crossingCoordinates D) upperHalf := by
  unfold crossingCoordinates
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
  apply continuousOn_pi.2
  intro i
  have hn (x : R3) (hx : x ∈ upperHalf) : ‖x‖ ≠ 0 := (norm_pos_of_upperHalf hx).ne'
  fin_cases i
  · change ContinuousOn (fun x : R3 => ‖x‖) upperHalf
    exact continuous_norm.continuousOn
  · change ContinuousOn (fun x : R3 => D * x 0 / ‖x‖) upperHalf
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.const_mul D).continuousOn.div
      continuous_norm.continuousOn hn
  · change ContinuousOn (fun x : R3 => D * x 1 / ‖x‖) upperHalf
    exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.const_mul D).continuousOn.div
      continuous_norm.continuousOn hn

theorem crossingChart_image_eq {D : ℝ} (hD : 0 < D) {U : Set R3}
    (hU : U ⊆ chartSource D) :
    crossingChart D '' U = upperHalf ∩ crossingCoordinates D ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨crossingChart_third_pos hD (hU hp), ?_⟩
    change crossingCoordinates D (crossingChart D p) ∈ U
    rw [coordinates_chart hD (hU hp)]
    exact hp
  · intro hx
    exact ⟨crossingCoordinates D x, hx.2, (chart_coordinates hD hx.1).2⟩

theorem crossingChart_image_isOpen {D : ℝ} (hD : 0 < D) {U : Set R3}
    (hU : IsOpen U) (hsub : U ⊆ chartSource D) :
    IsOpen (crossingChart D '' U) := by
  rw [crossingChart_image_eq hD hsub]
  exact (crossingCoordinates_continuousOn D).isOpen_inter_preimage upperHalf_isOpen hU

private def chartRow (D : ℝ) (p : R3) : Fin 3 → R3 →L[ℝ] ℝ :=
  let e : Fin 3 → R3 →L[ℝ] ℝ := EuclideanSpace.proj
  let s := north D p
  let ds := (-(p 1 / s)) • e 1 + (-(p 2 / s)) • e 2
  ![D⁻¹ • (p 0 • e 1 + p 1 • e 0),
    D⁻¹ • (p 0 • e 2 + p 2 • e 0),
    D⁻¹ • (p 0 • ds + s • e 0)]

private def chartDifferential (D : ℝ) (p : R3) : R3 →L[ℝ] R3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (chartRow D p))

private theorem crossingChart_hasFDerivAt {D : ℝ} {p : R3} (hp : p ∈ chartSource D) :
    HasFDerivAt (crossingChart D) (chartDifferential D p) p := by
  let e : Fin 3 → R3 →L[ℝ] ℝ := EuclideanSpace.proj
  have he (i : Fin 3) : HasFDerivAt (fun x : R3 => x i) (e i) p := (e i).hasFDerivAt
  have hs (i : Fin 3) : HasFDerivAt (fun x : R3 => x i ^ 2)
      ((2 * p i) • e i) p := by
    convert ((he i).mul (he i)) using 1
    · funext x
      exact sq _
    · ext x
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hSq : HasFDerivAt (northSquare D) (0 - (2 * p 1) • e 1 - (2 * p 2) • e 2) p := by
    exact ((hasFDerivAt_const (c := D ^ 2) p).sub (hs 1)).sub (hs 2)
  have hN := hSq.sqrt hp.2.ne'
  have heq : ((-(p 1 / north D p)) • e 1 + (-(p 2 / north D p)) • e 2) =
      (1 / (2 * north D p)) • (0 - (2 * p 1) • e 1 - (2 * p 2) • e 2) := by
    ext x
    change -(p 1 / north D p) * x 1 + -(p 2 / north D p) * x 2 =
      (1 / (2 * north D p)) * (0 - (2 * p 1) * x 1 - (2 * p 2) * x 2)
    field_simp [(north_pos hp).ne']
    ring
  have hz : HasFDerivAt (north D) ((-(p 1 / north D p)) • e 1 +
      (-(p 2 / north D p)) • e 2) p := by
    rw [heq]
    exact hN
  have hrow : ∀ i : Fin 3, HasFDerivAt (fun x => crossingChart D x i) (chartRow D p i) p := by
    intro i
    fin_cases i
    · change HasFDerivAt (fun x : R3 => x 0 * x 1 / D)
        (D⁻¹ • (p 0 • e 1 + p 1 • e 0)) p
      simp only [div_eq_mul_inv]
      exact ((he 0).mul (he 1)).mul_const D⁻¹
    · change HasFDerivAt (fun x : R3 => x 0 * x 2 / D)
        (D⁻¹ • (p 0 • e 2 + p 2 • e 0)) p
      simp only [div_eq_mul_inv]
      exact ((he 0).mul (he 2)).mul_const D⁻¹
    · change HasFDerivAt (fun x : R3 => x 0 * north D x / D)
        (D⁻¹ • (p 0 • ((-(p 1 / north D p)) • e 1 +
          (-(p 2 / north D p)) • e 2) + north D p • e 0)) p
      simp only [div_eq_mul_inv] at hz ⊢
      exact ((he 0).mul hz).mul_const D⁻¹
  have hvec : HasFDerivAt (fun x i => crossingChart D x i)
      (ContinuousLinearMap.pi (chartRow D p)) p := hasFDerivAt_pi.2 hrow
  exact (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (fun i => crossingChart D p i)).comp p hvec

theorem crossingChart_differentiableAt {D : ℝ} {p : R3} (hp : p ∈ chartSource D) :
    DifferentiableAt ℝ (crossingChart D) p := (crossingChart_hasFDerivAt hp).differentiableAt

theorem crossingChart_differential_coordinates {D : ℝ} {p u : R3}
    (hp : p ∈ chartSource D) :
    (fderiv ℝ (crossingChart D) p u) =
      WithLp.toLp 2 ![
        (p 0 * u 1 + p 1 * u 0) / D,
        (p 0 * u 2 + p 2 * u 0) / D,
        (p 0 * (-(p 1 / north D p) * u 1 + -(p 2 / north D p) * u 2) +
          north D p * u 0) / D] := by
  rw [(crossingChart_hasFDerivAt hp).fderiv]
  ext i
  change chartRow D p i u = _
  fin_cases i <;> simp [chartRow, div_eq_mul_inv, mul_comm D⁻¹] <;> ring

/-- The exact oriented Jacobian in the coordinates `(r,ξ,ζ)`. -/
theorem det_crossingChart {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D) :
    (fderiv ℝ (crossingChart D) p).det = p 0 ^ 2 / (D * north D p) := by
  let S := north D p
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![p 1 / D, p 0 / D, 0;
       p 2 / D, 0, p 0 / D;
       S / D, -(p 0 * p 1 / (D * S)), -(p 0 * p 2 / (D * S))]
  have hA : LinearMap.toMatrix b b (fderiv ℝ (crossingChart D) p).toLinearMap = A := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ (crossingChart D) p (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = A i j
    rw [EuclideanSpace.basisFun_apply, crossingChart_differential_coordinates hp]
    fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.of_apply] <;>
      field_simp [hD.ne', (north_pos hp).ne']
  change LinearMap.det (fderiv ℝ (crossingChart D) p).toLinearMap = _
  rw [← LinearMap.det_toMatrix b, hA, Matrix.det_fin_three]
  simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  have hS : S ^ 2 = D ^ 2 - p 1 ^ 2 - p 2 ^ 2 := north_sq hp
  have hSp : S ≠ 0 := (north_pos hp).ne'
  change _ = p 0 ^ 2 / (D * S)
  field_simp [hD.ne', hSp]
  linear_combination (p 0 ^ 2) * hS

/-- Angular metric control in the transverse `ξ` direction. -/
theorem transverse_tangent_norm_sq_le {D : ℝ} (hD : 0 < D) {p : R3}
    (hp : p ∈ chartSource D) :
    ‖fderiv ℝ (crossingChart D) p (EuclideanSpace.single 1 1)‖ ^ 2 ≤
      p 0 ^ 2 / north D p ^ 2 := by
  rw [crossingChart_differential_coordinates hp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  norm_num
  let S := north D p
  have hS : S ^ 2 = D ^ 2 - p 1 ^ 2 - p 2 ^ 2 := north_sq hp
  have hSp : 0 < S := north_pos hp
  have hdir : S ^ 2 + p 1 ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg (p 2)]
  change (p 0 / D) ^ 2 + (-(p 0 * (p 1 / S)) / D) ^ 2 ≤ p 0 ^ 2 / S ^ 2
  have h := mul_le_mul_of_nonneg_left hdir (sq_nonneg (p 0))
  apply (mul_le_mul_iff_left₀ (show 0 < D ^ 2 * S ^ 2 by positivity)).mp
  calc
    _ = p 0 ^ 2 * (S ^ 2 + p 1 ^ 2) := by field_simp [hD.ne', hSp.ne']
    _ ≤ p 0 ^ 2 * D ^ 2 := h
    _ = _ := by field_simp [hSp.ne']

/-- The chart's transverse stretching cancels two radial powers of its
Jacobian. The lower factor is its unscaled north coordinate. -/
theorem transverse_metric_cancel {D : ℝ} (hD : 0 < D) {p : R3} (hp : p ∈ chartSource D)
    {f : R3 → ℝ} (hf : DifferentiableAt ℝ f (crossingChart D p)) :
    (north D p / D) * (partialDeriv 1 (f ∘ crossingChart D) p) ^ 2 ≤
      (fderiv ℝ (crossingChart D) p).det * (∑ i, (partialDeriv i f (crossingChart D p)) ^ 2) := by
  let x := crossingChart D p
  let q := fun i => partialDeriv i f x
  let l := p 0 / D
  let m := -(p 0 * (p 1 / north D p)) / D
  let e₁ : R3 := EuclideanSpace.single 1 1
  let e₀ : R3 := EuclideanSpace.single 0 1
  let e₂ : R3 := EuclideanSpace.single 2 1
  have ht : fderiv ℝ (crossingChart D) p e₁ = l • e₀ + m • e₂ := by
    rw [crossingChart_differential_coordinates hp]
    ext i
    fin_cases i <;> simp [e₁, e₀, e₂, l, m]
  have htBound : l ^ 2 + m ^ 2 ≤ p 0 ^ 2 / north D p ^ 2 := by
    have H := transverse_tangent_norm_sq_le hD hp
    change ‖fderiv ℝ (crossingChart D) p e₁‖ ^ 2 ≤ _ at H
    rw [ht, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at H
    simpa [e₀, e₂, Real.norm_eq_abs] using H
  have htDer : partialDeriv 1 (f ∘ crossingChart D) p = l * q 0 + m * q 2 := by
    unfold partialDeriv
    rw [fderiv_comp p hf (crossingChart_differentiableAt hp)]
    change fderiv ℝ f x (fderiv ℝ (crossingChart D) p e₁) = _
    rw [ht, map_add, map_smul, map_smul]
    rfl
  have hCS : (l * q 0 + m * q 2) ^ 2 ≤ (l ^ 2 + m ^ 2) * (q 0 ^ 2 + q 2 ^ 2) := by
    nlinarith [sq_nonneg (l * q 2 - m * q 0)]
  have hsum : q 0 ^ 2 + q 2 ^ 2 ≤ ∑ i, q i ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [sq_nonneg (q 1)]
  have hMetric : (l * q 0 + m * q 2) ^ 2 ≤
      (p 0 ^ 2 / north D p ^ 2) * (∑ i, q i ^ 2) :=
    hCS.trans (mul_le_mul htBound hsum (by positivity) (by positivity))
  rw [htDer, det_crossingChart hD hp]
  calc
    _ ≤ (north D p / D) * ((p 0 ^ 2 / north D p ^ 2) * (∑ i, q i ^ 2)) :=
      mul_le_mul_of_nonneg_left hMetric (by have := north_pos hp; positivity)
    _ = _ := by
      field_simp [hD.ne', (north_pos hp).ne']
      rfl

/-- The volume weight is between two fixed multiples of radius squared on a
closed angular subpatch with positive lower north component. -/
theorem crossingJacobian_comparison {D s₀ : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀) {p : R3}
    (hp : p ∈ chartSource D) (hs : s₀ ≤ north D p) :
    p 0 ^ 2 / D ^ 2 ≤ (fderiv ℝ (crossingChart D) p).det ∧
      (fderiv ℝ (crossingChart D) p).det ≤ p 0 ^ 2 / (D * s₀) := by
  rw [det_crossingChart hD hp]
  constructor
  · refine div_le_div_of_nonneg_left (sq_nonneg _) (by have := north_pos hp; positivity) ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (north_le_D hD hp) hD.le
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hs hD.le)

/-- Exact change of variables on a measurable part of the crossing chart. -/
theorem crossingChart_integral {D : ℝ} (hD : 0 < D) {U : Set R3} (hU : MeasurableSet U)
    (hS : U ⊆ chartSource D) (f : R3 → ℝ) :
    ∫ x in crossingChart D '' U, f x =
      ∫ p in U, (p 0 ^ 2 / (D * north D p)) * f (crossingChart D p) := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun p hp => (crossingChart_hasFDerivAt (hS hp)).hasFDerivWithinAt)
    ((crossingChart_injOn hD).mono hS)]
  refine setIntegral_congr_fun hU fun p hp => ?_
  rw [← (crossingChart_hasFDerivAt (hS hp)).fderiv, det_crossingChart hD (hS hp),
    abs_of_nonneg (by have := north_pos (hS hp); positivity), smul_eq_mul]

theorem crossingChart_continuous (D : ℝ) : Continuous (crossingChart D) := by
  unfold crossingChart
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have p2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have pS : Continuous (north D) :=
    (((continuous_const.sub (p1.pow 2)).sub (p2.pow 2))).sqrt
  fin_cases i
  · exact (p0.mul p1).div_const D
  · exact (p0.mul p2).div_const D
  · exact (p0.mul pS).div_const D

/-- Dilation rescales the radius while it leaves both chart angles fixed. -/
def radialScale (R : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![R * p 0, p 1, p 2]

theorem crossingChart_radialScale (D R : ℝ) (p : R3) :
    crossingChart D (radialScale R p) = R • crossingChart D p := by
  have hN : north D (radialScale R p) = north D p := rfl
  ext i
  fin_cases i
  · change (R * p 0) * p 1 / D = R * (p 0 * p 1 / D)
    ring
  · change (R * p 0) * p 2 / D = R * (p 0 * p 2 / D)
    ring
  · change (R * p 0) * north D (radialScale R p) / D =
      R * (p 0 * north D p / D)
    rw [hN]
    ring

private theorem dilation_partialDeriv {f : R3 → ℝ} (hf : Differentiable ℝ f)
    (R : ℝ) (i : Fin 3) (x : R3) :
    partialDeriv i (fun y : R3 => f (R⁻¹ • y)) x = R⁻¹ * partialDeriv i f (R⁻¹ • x) := by
  let L : R3 →L[ℝ] R3 := R⁻¹ • ContinuousLinearMap.id ℝ R3
  have hL : HasFDerivAt (fun y : R3 => R⁻¹ • y) L x := L.hasFDerivAt
  have h := (hf (R⁻¹ • x)).hasFDerivAt.comp x hL
  change HasFDerivAt (fun y : R3 => f (R⁻¹ • y)) ((fderiv ℝ f (R⁻¹ • x)).comp L) x at h
  rw [partialDeriv, h.fderiv]
  simp [L, partialDeriv]

/-- The three-dimensional Dirichlet integral of the dilated cutoff scales
linearly with the radius. -/
theorem dilation_kinetic {f : R3 → ℝ} (hf : IsTest f) {R : ℝ} (hR : 0 < R) :
    (∫ x, ∑ i, partialDeriv i (fun y : R3 => f (R⁻¹ • y)) x ^ 2) =
      R * (∫ x, ∑ i, partialDeriv i f x ^ 2) := by
  simp_rw [dilation_partialDeriv (hf.smooth.differentiable (by simp)) R, mul_pow,
    ← Finset.mul_sum]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => ∑ i, partialDeriv i f x ^ 2) hR.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hR.ne']

/-- A smooth reference bump can be dilated to any positive annular radius.
A typical choice of `U` has radial range `(1/2,3)` and a larger angular
rectangle, while `K` has radial range `[1,2]` and the inner rectangle. -/
theorem exists_crossingBumps {D : ℝ} (hD : 0 < D) {U K : Set R3}
    (hU : IsOpen U) (hSrc : U ⊆ chartSource D) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ θ : ℝ → R3 → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0,
      IsTest (θ R) ∧ tsupport (θ R) ⊆ crossingChart D '' (radialScale R '' U) ∧
      (∀ p ∈ K, θ R (crossingChart D (radialScale R p)) = 1) ∧
      (∫ x, ∑ i, partialDeriv i (θ R) x ^ 2) = C * R := by
  obtain ⟨f, hf, hfS, _, _, _, hKin, hfOne⟩ := exists_cutoff_eq_one
    (crossingChart_image_isOpen hD hU hSrc) (hK.image (crossingChart_continuous D))
    (Set.image_mono hKU)
  refine ⟨fun R x => f (R⁻¹ • x), ∫ x, ∑ i, partialDeriv i f x ^ 2,
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun R hR => ?_⟩
  let e : R3 ≃ₜ R3 := Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')
  have hcomp : HasCompactSupport (fun x : R3 => f (R⁻¹ • x)) := hf.compact.comp_homeomorph e
  have hScale : ContDiff ℝ ∞ (fun x : R3 => R⁻¹ • x) := by
    change ContDiff ℝ ∞ ((fun _ : R3 => R⁻¹) • (id : R3 → R3))
    exact contDiff_const.smul contDiff_id
  refine ⟨⟨hf.smooth.comp hScale, hcomp⟩, ?_, ?_,
    (dilation_kinetic hf hR).trans (mul_comm _ _)⟩
  · intro x hx
    have heq : tsupport (fun z : R3 => f (R⁻¹ • z)) = e ⁻¹' tsupport f := by
      unfold tsupport
      rw [e.preimage_closure]
      rfl
    rw [heq] at hx
    have hx' : R⁻¹ • x ∈ tsupport f := hx
    obtain ⟨p, hpu, hpx⟩ := hfS hx'
    refine ⟨radialScale R p, ⟨p, hpu, rfl⟩, ?_⟩
    rw [crossingChart_radialScale, hpx, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · intro p hp
    change f (R⁻¹ • crossingChart D (radialScale R p)) = 1
    rw [crossingChart_radialScale, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact hfOne _ (hKin ⟨p, hp, rfl⟩)

end MolecularGround.Fractional.ReciprocalCrossing
