module

public import MolecularGround.Analysis.ScalarLocalAngular
public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.PowerWeight

/-! A chord-height version of the geometric angular barrier on the sphere. -/

open Set
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem sphereLinear_partial (n x : R3) (i : Fin 3) :
    partialDeriv i (fun z => ⟪n, z⟫_ℝ) x = n i := by
  have h := (innerSL ℝ n).hasFDerivAt (x := x)
  change HasFDerivAt (fun z => ⟪n, z⟫_ℝ) _ x at h
  rw [partialDeriv, h.fderiv]
  simp [EuclideanSpace.inner_single_right]

private theorem sphereLinear_lap (n x : R3) : Δ (fun z => ⟪n, z⟫_ℝ) x = 0 := by
  have hn : ContDiff ℝ ∞ (fun z => ⟪n, z⟫_ℝ) := (innerSL ℝ n).contDiff
  rw [laplacian_eq_sum_partialDeriv hn]
  have H (i : Fin 3) : partialDeriv i (fun z => ⟪n, z⟫_ℝ) = fun _ => n i :=
    funext fun y => sphereLinear_partial n y i
  simp [H, partialDeriv]

private theorem sphereLinear_sq_lap (n x : R3) :
    Δ (fun z => ⟪n, z⟫_ℝ ^ 2) x = 2 * ‖n‖ ^ 2 := by
  have hn : ContDiff ℝ ∞ (fun z => ⟪n, z⟫_ℝ) := (innerSL ℝ n).contDiff
  have h := laplacian_smul_eq hn hn x
  simp only [smul_eq_mul, sphereLinear_lap, sphereLinear_partial, mul_zero, zero_mul,
    zero_add, add_zero, ← pow_two] at h
  rw [h, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Exact spherical Laplacian of a quadratic in a single Euclidean
coordinate, computed in unit-sphere coordinates. -/
theorem angularLaplacian_quadraticCoordinate (n x : R3) (hx : ‖x‖ = 1) (A B C : ℝ) :
    angularLaplacian (fun z => A * ⟪n, z⟫_ℝ ^ 2 + B * ⟪n, z⟫_ℝ + C) x =
      2 * A * ‖n‖ ^ 2 - 6 * A * ⟪n, x⟫_ℝ ^ 2 - 2 * B * ⟪n, x⟫_ℝ := by
  let f := fun z : R3 => A * ⟪n, z⟫_ℝ ^ 2 + B * ⟪n, z⟫_ℝ + C
  have hn : ContDiff ℝ ∞ (fun z => ⟪n, z⟫_ℝ) := (innerSL ℝ n).contDiff
  have h₁ : ContDiff ℝ ∞ (fun z => A * ⟪n, z⟫_ℝ ^ 2) := contDiff_const.mul (hn.pow 2)
  have h₂ : ContDiff ℝ ∞ (fun z => B * ⟪n, z⟫_ℝ) := contDiff_const.mul hn
  have hSmooth : ContDiff ℝ ∞ f := (h₁.add h₂).add contDiff_const
  have hLap : Δ f x = 2 * A * ‖n‖ ^ 2 := by
    have hAdd := (h₁.add h₂).contDiffAt (x := x) |>.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    have hA := h₁.contDiffAt (x := x) |>.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    have hB := h₂.contDiffAt (x := x) |>.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    have hEq : Δ f x =
        (Δ (fun z => A * ⟪n, z⟫_ℝ ^ 2) x + Δ (fun z => B * ⟪n, z⟫_ℝ) x) + Δ (fun _ : R3 => C) x :=
      (hAdd.laplacian_add contDiffAt_const).trans
        (congrArg (fun z => z + Δ (fun _ : R3 => C) x) (hA.laplacian_add hB))
    rw [hEq]
    rw [show Δ (fun z => A * ⟪n, z⟫_ℝ ^ 2) x = A * Δ (fun z => ⟪n, z⟫_ℝ ^ 2) x by
      exact InnerProductSpace.laplacian_smul A ((hn.pow 2).contDiffAt.of_le (by simp)),
      show Δ (fun z => B * ⟪n, z⟫_ℝ) x = B * Δ (fun z => ⟪n, z⟫_ℝ) x by
        exact InnerProductSpace.laplacian_smul B (hn.contDiffAt.of_le (by simp)),
      sphereLinear_sq_lap, sphereLinear_lap]
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, add_zero]
    ring
  have hLine : (fun t : ℝ => f (t • x)) =
      fun t => A * (t * ⟪n, x⟫_ℝ) ^ 2 + B * (t * ⟪n, x⟫_ℝ) + C := by
    funext t
    simp only [f, real_inner_smul_right]
  have hDer (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • x))
      (2 * A * t * ⟪n, x⟫_ℝ ^ 2 + B * ⟪n, x⟫_ℝ) t := by
    rw [hLine]
    have hL := (hasDerivAt_id t).mul_const ⟪n, x⟫_ℝ
    convert (((hL.pow 2).const_mul A).add (hL.const_mul B)).const_add C using 1
    · funext s
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
      ring
    · change 2 * A * t * ⟪n, x⟫_ℝ ^ 2 + B * ⟪n, x⟫_ℝ =
        A * (2 * (t * ⟪n, x⟫_ℝ) ^ (2 - 1) * (1 * ⟪n, x⟫_ℝ)) +
          B * (1 * ⟪n, x⟫_ℝ)
      norm_num
      ring
  have hD : deriv (fun t : ℝ => f (t • x)) =
      fun t => 2 * A * t * ⟪n, x⟫_ℝ ^ 2 + B * ⟪n, x⟫_ℝ :=
    funext fun t => (hDer t).deriv
  have hD₂ : HasDerivAt (fun t : ℝ => 2 * A * t * ⟪n, x⟫_ℝ ^ 2 + B * ⟪n, x⟫_ℝ)
      (2 * A * ⟪n, x⟫_ℝ ^ 2) 1 := by
    simpa only [mul_one, id_eq] using
      ((((hasDerivAt_id (1 : ℝ)).const_mul (2 * A)).mul_const (⟪n, x⟫_ℝ ^ 2)).add_const
        (B * ⟪n, x⟫_ℝ))
  have H := scalar_polar_laplacian hSmooth x hx (show 0 < (1 : ℝ) by norm_num)
  rw [one_smul, hLap, hD, hD₂.deriv] at H
  norm_num [Fintype.card_fin, smul_eq_mul] at H
  change angularLaplacian f x = _
  linarith only [H]

/-- The squared chord distance from the midpoint, in physical angular
units. The spherical Laplacian is at most four. -/
theorem sphereChordSquared_operator_le {D : ℝ} (hD : D ≠ 0)
    {mid x : R3} (hm : ‖mid‖ = 1) (hx : ‖x‖ = 1) :
    angularLaplacian (fun z => 0 * ⟪mid, z⟫_ℝ ^ 2 +
      (-(2 * D ^ 2)) * ⟪mid, z⟫_ℝ + 2 * D ^ 2) x / D ^ 2 ≤ 4 := by
  rw [angularLaplacian_quadraticCoordinate mid x hx]
  have hi : ⟪mid, x⟫_ℝ ≤ 1 := by
    simpa only [hm, hx, mul_one] using real_inner_le_norm mid x
  apply (div_le_iff₀ (sq_pos_of_ne_zero hD)).2
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg D)]

/-- The signed chord height from the mirror is a usable distance barrier.
It supplies the same strict negative sign as the angular geodesic height. -/
theorem sphereChordHeight_operator_le {D : ℝ} (hD : 2 ≤ D)
    {normal x : R3} (hn : ‖normal‖ = 1) (hx : ‖x‖ = 1)
    (hs : D * ⟪normal, x⟫_ℝ ∈ Icc 0 1) :
    angularLaplacian (fun z => (-(D ^ 2 / 2)) * ⟪normal, z⟫_ℝ ^ 2 +
      D * ⟪normal, z⟫_ℝ + 0) x / D ^ 2 ≤ -(1 / 2 : ℝ) := by
  have hD₀ : 0 < D := by linarith
  rw [angularLaplacian_quadraticCoordinate normal x hx, hn]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hD₀.ne')).2
  have hS : (D * ⟪normal, x⟫_ℝ) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hs.1 hs.2 2
  have hP : 4 ≤ D ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hD 2
    norm_num at h ⊢
    exact h
  nlinarith only [hS, hP, hs.1]

/-- Chord height and midpoint distance for two points of the same sphere. -/
theorem chordMidpoint_bounds {D : ℝ} (hD : 0 < D) {a b : R3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hs : a + b ≠ 0) :
    let n := ‖a - b‖⁻¹ • (a - b)
    let mid := ‖a + b‖⁻¹ • (a + b)
    let s := D * ‖a - b‖ / 2
    ‖n‖ = 1 ∧ ‖mid‖ = 1 ∧ D * ⟪n, a⟫_ℝ = s ∧
      0 ≤ 2 * D ^ 2 * (1 - ⟪mid, a⟫_ℝ) ∧ 2 * D ^ 2 * (1 - ⟪mid, a⟫_ℝ) ≤ 2 * s ^ 2 := by
  intro n mid s
  have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hq : 0 < ‖a + b‖ := norm_pos_iff.mpr hs
  have hn : ‖n‖ = 1 := by
    change ‖‖a - b‖⁻¹ • (a - b)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hm : ‖mid‖ = 1 := by
    change ‖‖a + b‖⁻¹ • (a + b)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']
  have hInnerN : ⟪a - b, a⟫_ℝ = ‖a - b‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    ring
  have hInnerM : ⟪a + b, a⟫_ℝ = ‖a + b‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
    ring
  have hHeight : D * ⟪n, a⟫_ℝ = s := by
    change D * ⟪‖a - b‖⁻¹ • (a - b), a⟫_ℝ = D * ‖a - b‖ / 2
    rw [real_inner_smul_left, hInnerN]
    field_simp [hd.ne']
  have hMid : ⟪mid, a⟫_ℝ = ‖a + b‖ / 2 := by
    change ⟪‖a + b‖⁻¹ • (a + b), a⟫_ℝ = ‖a + b‖ / 2
    rw [real_inner_smul_left, hInnerM]
    field_simp [hq.ne']
  have hQ : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans_eq (by rw [ha, hb]; norm_num)
  have hS : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, ha, hb]
    ring
  have hChord : 2 * (1 - ‖a + b‖ / 2) ≤ ‖a - b‖ ^ 2 / 2 := by
    nlinarith only [hS, mul_nonneg hq.le (sub_nonneg.mpr hQ)]
  refine ⟨hn, hm, hHeight, ?_, ?_⟩
  · rw [hMid]
    exact mul_nonneg (by positivity) (by linarith only [hQ])
  · rw [hMid]
    dsimp only [s]
    nlinarith only [mul_le_mul_of_nonneg_left hChord (sq_nonneg D)]

/-- Remove the singular term only at the fixed positive evaluation radius.
The chord distance comparison gives the final linear bound. -/
theorem sphereChordBarrier_removeCutoff {A K Y₀ s q B : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hY₀ : 0 < Y₀)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hq : q ≤ 2 * s ^ 2)
    (hCmp : ∀ η > 0, |B| ≤ A * (s - s ^ 2 / 2) + K * q + η / Y₀) :
    |B| ≤ (A + 2 * K) * s := by
  by_contra! hn
  let η := Y₀ * (|B| - (A + 2 * K) * s) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have h := hCmp η hη
  have he : η / Y₀ = (|B| - (A + 2 * K) * s) / 2 := by
    dsimp only [η]
    field_simp [hY₀.ne']
  rw [he] at h
  have hSq := mul_nonneg hs₀ (sub_nonneg.mpr hs₁)
  have hTerm : K * q ≤ K * (2 * s) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hSq, hq]) hK
  nlinarith only [h, hn, hTerm, mul_nonneg hA (sq_nonneg s)]

end MolecularGround.Fractional.ReciprocalCrossing
