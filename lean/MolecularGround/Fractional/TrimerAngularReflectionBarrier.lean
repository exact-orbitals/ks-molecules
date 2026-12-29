module

public import MolecularGround.Fractional.TrimerStatements
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.Compact

/-! The signed angular reflection barrier and the order of its cutoff limits. -/

open Set Filter
open scoped ContDiff Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Radial part of the normalized angular operator, in the variable Y. -/
def reflectionRadial (D κ p : ℝ) (f : ℝ → ℝ) (Y : ℝ) : ℝ :=
  (Y ^ 2 / D ^ 2) * deriv (deriv f) Y + (2 * κ - 2 * p * Y / D ^ 2) * deriv f Y

theorem reflectionRadial_inv {D κ p Y : ℝ} (hD : D ≠ 0) (hY : 0 < Y) :
    reflectionRadial D κ p (fun s => s⁻¹) Y =
      2 / Y ^ 2 * ((1 + p) * Y / D ^ 2 - κ) := by
  have h₁ (s : ℝ) (hs : s ≠ 0) : deriv (fun t : ℝ => t⁻¹) s = -(s ^ 2)⁻¹ := by
    simpa only [one_div] using (hasDerivAt_inv hs).deriv
  have hEq : deriv (fun t : ℝ => t⁻¹) =ᶠ[𝓝 Y] fun s => -(s ^ 2)⁻¹ :=
    (show ∀ᶠ s in 𝓝 Y, s ∈ Ioi 0 from Ioi_mem_nhds hY).mono
      fun s hs => h₁ s (ne_of_gt hs)
  have h₂ : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 / Y ^ 3) Y := by
    convert (((hasDerivAt_id Y).pow 2).inv (pow_ne_zero 2 hY.ne')).neg using 1
    · funext s
      rfl
    · simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      field_simp [hY.ne']
  rw [reflectionRadial, hEq.deriv_eq, h₂.deriv, h₁ Y hY.ne']
  field_simp [hD, hY.ne']
  ring

/-- The singular radial barrier has the reviewed favorable sign on the
whole truncated strip. No claim at its degenerate lower edge is needed. -/
theorem reflectionRadial_inv_nonpos {D κ p Y : ℝ} (hD : D ≠ 0) (hY : 0 < Y)
    (hY₁ : Y ≤ 1) (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2) :
    reflectionRadial D κ p (fun s => s⁻¹) Y ≤ 0 := by
  rw [reflectionRadial_inv hD hY]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ?_)
  apply (div_le_iff₀ (sq_pos_of_ne_zero hD)).2
  exact (mul_le_of_le_one_right hp hY₁).trans hκ

theorem reflectionRadial_quadratic {D κ p Y Y₀ : ℝ} :
    reflectionRadial D κ p (fun s => 4 * (s - Y₀) ^ 2) Y =
      8 * (Y ^ 2 / D ^ 2) + 8 * (2 * κ - 2 * p * Y / D ^ 2) * (Y - Y₀) := by
  have h₁ (s : ℝ) : HasDerivAt (fun t => 4 * (t - Y₀) ^ 2) (8 * (s - Y₀)) s := by
    convert (((hasDerivAt_id s).sub_const Y₀).pow 2).const_mul 4 using 1
    · funext t; rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      ring
  have hEq : deriv (fun t => 4 * (t - Y₀) ^ 2) = fun s => 8 * (s - Y₀) :=
    funext fun s => (h₁ s).deriv
  have h₂ : HasDerivAt (fun s => 8 * (s - Y₀)) 8 Y := by
    simpa using ((hasDerivAt_id Y).sub_const Y₀).const_mul 8
  rw [reflectionRadial, hEq, h₂.deriv]
  ring

/-- A radius-independent upper bound for the radial quadratic barrier
on the truncated strip. -/
theorem reflectionRadial_quadratic_le {D κ p Y Y₀ : ℝ}
    (hD : D ≠ 0) (hY : Y ∈ Icc 0 1) (hY₀ : Y₀ ∈ Icc 0 (1 / 2)) :
    reflectionRadial D κ p (fun s => 4 * (s - Y₀) ^ 2) Y ≤
      8 / D ^ 2 + 8 * (2 * |κ| + 2 * |p| / D ^ 2) := by
  have hD₂ : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have hFirst : 8 * (Y ^ 2 / D ^ 2) ≤ 8 / D ^ 2 := by
    have H : Y ^ 2 / D ^ 2 ≤ 1 / D ^ 2 := div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_left₀ hY.1 hY.2 2) hD₂.le
    calc
      _ ≤ 8 * (1 / D ^ 2) := mul_le_mul_of_nonneg_left H (by norm_num)
      _ = _ := by ring
  have hLength : |Y - Y₀| ≤ 1 := abs_le.mpr ⟨by linarith [hY.1, hY₀.2], by linarith [hY.2, hY₀.1]⟩
  have hDrift : |2 * κ - 2 * p * Y / D ^ 2| ≤ 2 * |κ| + 2 * |p| / D ^ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hY.1,
      abs_of_nonneg hD₂.le]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hY.2) hD₂.le)
  have hSecond : (2 * κ - 2 * p * Y / D ^ 2) * (Y - Y₀) ≤
      2 * |κ| + 2 * |p| / D ^ 2 := by
    calc
      _ ≤ |(2 * κ - 2 * p * Y / D ^ 2) * (Y - Y₀)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ |2 * κ - 2 * p * Y / D ^ 2| :=
        mul_le_of_le_one_right (abs_nonneg _) hLength
      _ ≤ _ := hDrift
  rw [reflectionRadial_quadratic]
  linarith only [hFirst, hSecond]

/-- For a unit angular half-ball, the curvature contribution from the
signed distance term is at most minus one. -/
theorem reflectionDistance_operator_le {s lapS normGradS2 : ℝ}
    (hs : s ≤ 1) (hLap : lapS ≤ 0) (hGrad : 1 ≤ normGradS2) :
    (1 - s) * lapS - normGradS2 ≤ -1 := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) hLap
  linarith only [h, hGrad]

/-- Common explicit barrier with its auxiliary lower-strip regularizer. -/
def angularReflectionBarrier (A K η Y₀ Y s ρ : ℝ) : ℝ :=
  A * (s - s ^ 2 / 2) + K * (ρ ^ 2 + 4 * (Y - Y₀) ^ 2) + η / Y

/-- The differential bound for the complete barrier, using the geometric
curvature and radial estimates on exactly the reviewed summands. -/
theorem angularReflectionBarrier_operator_le {A K η L S J R Inv : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hS : S ≤ -1) (hJ : J ≤ 4) (hR : R ≤ L) (hInv : Inv ≤ 0) :
    A * S + K * (J + R) + η * Inv ≤ -A + K * (4 + L) := by
  have hs := mul_le_mul_of_nonneg_left hS hA
  have hj := mul_le_mul_of_nonneg_left (add_le_add hJ hR) hK
  have hi := mul_nonpos_of_nonneg_of_nonpos hη hInv
  linarith only [hs, hj, hi]

/-- The chosen slope strictly dominates two reflected source bounds. -/
theorem angularReflectionBarrier_slope {K η L C S J R Inv : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hS : S ≤ -1) (hJ : J ≤ 4) (hR : R ≤ L) (hInv : Inv ≤ 0) :
    let A := K * (4 + L) + 2 * C + 1
    A * S + K * (J + R) + η * Inv ≤ -2 * C - 1 := by
  intro A
  have h := angularReflectionBarrier_operator_le
    (show 0 ≤ A by dsimp only [A]; positivity) hK hη hS hJ hR hInv
  dsimp only [A] at h ⊢
  linarith only [h]

/-- The four faces of the truncated comparison region. On the mirror the
difference vanishes; on the other three faces the corresponding positive
term pays the full oscillation bound. -/
theorem angularReflectionBarrier_boundary {A K η Y₀ Y s ρ B : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hη : 0 ≤ η) (hY : 0 < Y)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hY₀ : Y₀ ≤ 1 / 2)
    (hB : |B| ≤ K) (hFace : (s = 0 ∧ B = 0) ∨ ρ = 1 ∨ Y = 1 ∨ K ≤ η / Y) :
    |B| ≤ angularReflectionBarrier A K η Y₀ Y s ρ := by
  have hS : 0 ≤ A * (s - s ^ 2 / 2) := by
    apply mul_nonneg hA
    nlinarith only [mul_nonneg hs₀ (sub_nonneg.mpr hs₁), hs₀]
  have hR : 0 ≤ K * ρ ^ 2 := by positivity
  have hT : 0 ≤ K * (4 * (Y - Y₀) ^ 2) := by positivity
  have hQ : 0 ≤ η / Y := div_nonneg hη hY.le
  unfold angularReflectionBarrier
  rcases hFace with ⟨_, rfl⟩ | hρ | hY₁ | hLower
  · rw [abs_zero]
    nlinarith only [hS, hR, hT, hQ]
  · rw [hρ] at hR ⊢
    nlinarith only [hB, hS, hT, hQ]
  · have hHeight : 1 ≤ 4 * (Y - Y₀) ^ 2 := by
      have h : (1 / 2 : ℝ) ^ 2 ≤ (Y - Y₀) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hY₁, hY₀]) 2
      linarith
    have hPay := mul_le_mul_of_nonneg_left hHeight hK
    nlinarith only [hB, hS, hR, hPay, hQ]
  · nlinarith only [hB, hS, hR, hT, hLower]

/-- Evaluate both reflected points at half their distance and remove the
singular regularizer after comparison on each truncated region. -/
theorem angularReflectionBarrier_removeCutoff {A K Y₀ s B : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hY₀ : 0 < Y₀) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hCmp : ∀ η > 0, |B| ≤ angularReflectionBarrier A K η Y₀ Y₀ s s) :
    |B| ≤ (A + K) * s := by
  have H (η : ℝ) : angularReflectionBarrier A K η Y₀ Y₀ s s ≤
      (A + K) * s + η / Y₀ := by
    have hS := mul_nonneg hA (sq_nonneg s)
    have hK' := mul_nonneg hK (mul_nonneg hs₀ (sub_nonneg.mpr hs₁))
    unfold angularReflectionBarrier
    nlinarith only [hS, hK']
  by_contra! hn
  let η := Y₀ * (|B| - (A + K) * s) / 2
  have hη : 0 < η := by
    dsimp only [η]
    positivity
  have h := (hCmp η hη).trans (H η)
  have he : η / Y₀ = (|B| - (A + K) * s) / 2 := by
    dsimp only [η]
    field_simp [hY₀.ne']
  rw [he] at h
  linarith only [h, hn]

/-- A local maximum has nonpositive second derivative, with no assumption
on the value of the first derivative beyond the local maximum itself. -/
theorem secondDeriv_nonpos_at_localMax {f : ℝ → ℝ} {r : ℝ}
    (h : IsLocalMax f r) (hc : ContinuousAt f r) : deriv (deriv f) r ≤ 0 := by
  by_contra! hneg
  have hm := isLocalMin_of_deriv_deriv_pos hneg h.deriv_eq_zero hc
  have hEq : f =ᶠ[𝓝 r] fun _ => f r := h.and hm |>.mono fun _ hy => hy.1.antisymm hy.2
  rw [hEq.deriv.deriv_eq] at hneg
  simp at hneg

/-- Nondivergence expression in local coordinates. The angular Laplacian
can be represented by its positive principal directions and first-order drift. -/
def angularBarrierOperator {ι : Type*} [Fintype ι]
    (coeff : R3 → ι → ℝ) (directions : R3 → ι → R3) (drift : R3 → R3)
    (f : R3 → ℝ) (x : R3) : ℝ :=
  (∑ i, coeff x i * deriv (deriv (fun t : ℝ => f (x + t • directions x i))) 0) +
    fderiv ℝ f x (drift x)

theorem angularBarrierOperator_nonpos_at_localMax {ι : Type*} [Fintype ι]
    {coeff : R3 → ι → ℝ} {directions : R3 → ι → R3} {drift : R3 → R3} {f : R3 → ℝ}
    {x : R3} (hc : ContinuousAt f x) (hm : IsLocalMax f x) (ha : ∀ i, 0 ≤ coeff x i) :
    angularBarrierOperator coeff directions drift f x ≤ 0 := by
  unfold angularBarrierOperator
  rw [hm.fderiv_eq_zero]
  simp only [zero_apply, add_zero]
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha i) ?_
  have hp : Continuous fun t : ℝ => x + t • directions x i := by fun_prop
  have hLine : Tendsto (fun t : ℝ => x + t • directions x i) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hp.continuousAt.tendsto (x := (0 : ℝ))
  have hMaxLine : IsLocalMax (fun t : ℝ => f (x + t • directions x i)) 0 :=
    hLine.eventually (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hm) |>.mono fun t ht => by simpa using ht
  exact secondDeriv_nonpos_at_localMax hMaxLine (hc.comp_of_eq hp.continuousAt (by simp))

/-- Strict maximum comparison on a compact truncated patch. Only the
interior of that compact set enters the operator sign test. -/
theorem angularBarrier_compare {ι : Type*} [Fintype ι]
    {coeff : R3 → ι → ℝ} {directions : R3 → ι → R3} {drift : R3 → R3}
    {K : Set R3} (hK : IsCompact K) {f : R3 → ℝ} (hC : ContinuousOn f K)
    (hCoeff : ∀ x ∈ interior K, ∀ i, 0 ≤ coeff x i)
    (hBoundary : ∀ x ∈ K, x ∉ interior K → f x ≤ 0)
    (hStrict : ∀ x ∈ interior K, 0 < angularBarrierOperator coeff directions drift f x) :
    ∀ x ∈ K, f x ≤ 0 := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hC
  by_contra! hPositive
  have hyPos := hPositive.trans_le (hmax hx)
  have hInt : y ∈ interior K := by
    by_contra hni
    exact (not_lt_of_ge (hBoundary y hy hni)) hyPos
  have hN : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hInt
  exact (not_lt_of_ge (angularBarrierOperator_nonpos_at_localMax
    ((hC y hy).continuousAt hN) (hmax.isLocalMax hN) (hCoeff y hInt))) (hStrict y hInt)

/-- Carry out the compact comparisons for both signs first, then remove the
lower-strip regularizer at the fixed reflected pair. The geometric boundary
classification and the strict interior operator bound refer to the same
truncated region. -/
theorem angularReflection_lipschitz {ι : Type*} [Fintype ι]
    {coeff : R3 → ι → ℝ} {directions : R3 → ι → R3} {drift : R3 → R3}
    {d s ρ Y : R3 → ℝ} {A K Y₀ : ℝ} {x₀ : R3}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hY₀ : 0 < Y₀) (hY₀' : Y₀ ≤ 1 / 2)
    (hCenter : Y x₀ = Y₀ ∧ ρ x₀ = s x₀ ∧ 0 ≤ s x₀ ∧ s x₀ ≤ 1)
    (hTrunc : ∀ η > 0, ∃ Q : Set R3, IsCompact Q ∧ x₀ ∈ Q ∧
      let H := fun x => angularReflectionBarrier A K η Y₀ (Y x) (s x) (ρ x)
      ContinuousOn d Q ∧ ContinuousOn H Q ∧
      (∀ x ∈ Q, 0 < Y x ∧ 0 ≤ s x ∧ s x ≤ 1 ∧ |d x| ≤ K) ∧
      (∀ x ∈ interior Q, ∀ i, 0 ≤ coeff x i) ∧
      (∀ x ∈ Q, x ∉ interior Q →
        (s x = 0 ∧ d x = 0) ∨ ρ x = 1 ∨ Y x = 1 ∨ K ≤ η / Y x) ∧
      (∀ x ∈ interior Q,
        0 < angularBarrierOperator coeff directions drift (fun y => d y - H y) x ∧
        0 < angularBarrierOperator coeff directions drift (fun y => -d y - H y) x)) :
    |d x₀| ≤ (A + K) * s x₀ := by
  apply angularReflectionBarrier_removeCutoff hA hK hY₀ hCenter.2.2.1 hCenter.2.2.2
  intro η hη
  obtain ⟨Q, hQ, hx₀, hd, hH, hPos, hCoeff, hFace, hOp⟩ := hTrunc η hη
  let H := fun x => angularReflectionBarrier A K η Y₀ (Y x) (s x) (ρ x)
  have hB (x : R3) (hx : x ∈ Q) (hb : x ∉ interior Q) : |d x| ≤ H x := by
    obtain ⟨hy, hs, hs', hdx⟩ := hPos x hx
    exact angularReflectionBarrier_boundary hA hK hη.le hy hs hs' hY₀' hdx (hFace x hx hb)
  have h1 := angularBarrier_compare hQ (hd.sub hH) hCoeff
    (fun x hx hb => sub_nonpos.mpr ((le_abs_self _).trans (hB x hx hb)))
    (fun x hx => (hOp x hx).1) x₀ hx₀
  have h2 := angularBarrier_compare hQ (hd.neg.sub hH) hCoeff
    (fun x hx hb => sub_nonpos.mpr ((neg_le_abs _).trans (hB x hx hb)))
    (fun x hx => (hOp x hx).2) x₀ hx₀
  change d x₀ - H x₀ ≤ 0 at h1
  change -d x₀ - H x₀ ≤ 0 at h2
  have h : |d x₀| ≤ H x₀ := abs_le.mpr ⟨by linarith only [h2], sub_nonpos.mp h1⟩
  simpa only [H, hCenter.1, hCenter.2.1] using h

end MolecularGround.Fractional.ReciprocalCrossing
