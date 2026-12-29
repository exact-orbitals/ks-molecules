module

public import MolecularGround.Fractional.TrimerCarrierShell
public import MolecularGround.Fractional.TrimerSphereBarrierGeometry
public import MolecularGround.Fractional.TrimerSphereAngularExtension

/-! The four barrier terms evaluated in the actual centered carrier gauge. -/

open Set Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The normalized nondivergence operator on the centered spatial chart. -/
def scaledCarrierGauge (D κ p : ℝ) (f : R3 → ℝ) (x : R3) : ℝ :=
  (‖x‖ ^ 2 / D ^ 2) * gaugeDrift (fun z => carrierWeight κ p ‖z‖) f x

theorem scaledCarrierGauge_congr {D κ p : ℝ} {f g : R3 → ℝ} {x : R3}
    (h : f =ᶠ[𝓝 x] g) : scaledCarrierGauge D κ p f x = scaledCarrierGauge D κ p g x := by
  have hp (i : Fin 3) : partialDeriv i f x = partialDeriv i g x := by
    unfold partialDeriv
    rw [h.fderiv_eq]
  simp only [scaledCarrierGauge, gaugeDrift, hp, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]

theorem scaledCarrierGauge_add (D κ p : ℝ) {f g : R3 → ℝ} {x : R3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    scaledCarrierGauge D κ p (fun y => f y + g y) x =
      scaledCarrierGauge D κ p f x + scaledCarrierGauge D κ p g x := by
  have hL : Δ (fun y => f y + g y) x = Δ f x + Δ g x := hf.laplacian_add hg
  simp only [scaledCarrierGauge, gaugeDrift, hL,
    partialDeriv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)), smul_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem scaledCarrierGauge_const_mul (D κ p c : ℝ) {f : R3 → ℝ} {x : R3}
    (hf : ContDiffAt ℝ 2 f x) :
    scaledCarrierGauge D κ p (fun y => c * f y) x = c * scaledCarrierGauge D κ p f x := by
  have hL : Δ (fun y => c * f y) x = c * Δ f x := InnerProductSpace.laplacian_smul c hf
  have hp (i : Fin 3) : partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
    have h := (hf.differentiableAt (by simp)).hasFDerivAt.const_mul c
    rw [partialDeriv, h.fderiv]
    rfl
  simp only [scaledCarrierGauge, gaugeDrift, hL, hp, smul_eq_mul]
  simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
  ring

theorem scaledCarrierGauge_sub (D κ p : ℝ) {f g : R3 → ℝ} {x : R3}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    scaledCarrierGauge D κ p (fun y => f y - g y) x =
      scaledCarrierGauge D κ p f x - scaledCarrierGauge D κ p g x := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (scaledCarrierGauge_add D κ p hf (contDiffAt_const.mul hg : ContDiffAt ℝ 2 (fun y => (-1 : ℝ) * g y) x)).trans
      (congrArg (scaledCarrierGauge D κ p f x + ·) (scaledCarrierGauge_const_mul D κ p (-1) hg))

/-- The chord version of the review's angular barrier at the actual
Cartesian point. -/
def carrierChordBarrier (D A K η Y₀ : ℝ) (n m : R3) (x : R3) : ℝ :=
  let s := exteriorChordHeight D n x
  let Y := exteriorInverseRadius D x
  A * (s - s ^ 2 / 2) + K * (exteriorChordSquared D m x + 4 * (Y - Y₀) ^ 2) + η / Y

private theorem trueInverseRadius_smooth {D : ℝ} :
    ContDiffOn ℝ ∞ (fun x : R3 => D ^ 2 / ‖x‖) ({0}ᶜ : Set R3) :=
  contDiffOn_const.div contDiffOn_norm (fun _ hx => norm_ne_zero_iff.mpr hx)

private theorem trueDirection_smooth :
    ContDiffOn ℝ ∞ (fun x : R3 => ‖x‖⁻¹ • x) ({0}ᶜ : Set R3) :=
  by
    have h : ContDiffOn ℝ ∞ (fun x : R3 => ‖x‖) ({0}ᶜ : Set R3) := contDiffOn_norm
    exact (h.inv (fun _ hx => norm_ne_zero_iff.mpr hx)).smul contDiffOn_id

private theorem scaledCarrierGauge_radial {D κ p : ℝ} (hD : D ≠ 0) {x : R3} (hx : x ≠ 0)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    scaledCarrierGauge D κ p (fun x => f (D ^ 2 / ‖x‖)) x =
      reflectionRadial D κ p f (D ^ 2 / ‖x‖) := by
  have hY : 0 < D ^ 2 / ‖x‖ := div_pos (sq_pos_of_ne_zero hD) (norm_pos_iff.mpr hx)
  have h1 : ∀ᶠ y in 𝓝 (D ^ 2 / ‖x‖), HasDerivAt f (deriv f y) y := by
    filter_upwards [Ioi_mem_nhds hY] with y hy
    exact ((hf.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
  have h2' := (hf.contDiffAt (Ioi_mem_nhds hY)).fderiv_right (m := ∞) (by simp)
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) (D ^ 2 / ‖x‖)) (D ^ 2 / ‖x‖) := by
    have H : DifferentiableAt ℝ (fun y => fderiv ℝ f y (1 : ℝ)) (D ^ 2 / ‖x‖) :=
      (h2'.differentiableAt (by simp)).clm_apply (differentiableAt_const _)
    simpa only [fderiv_apply_one_eq_deriv] using H.hasDerivAt
  have H := carrierGauge_radialExtension (κ := κ) (p := p) hD hf hx h1 h2
  change scaledCarrierGauge D κ p (fun x => f (D ^ 2 / ‖x‖)) x = _ at H
  rw [H, reflectionRadial]

private theorem scaledCarrierGauge_angular {D κ p : ℝ} (hD : D ≠ 0) {x : R3} (hx : x ≠ 0)
    {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    scaledCarrierGauge D κ p (fun z => f (‖z‖⁻¹ • z)) x =
      angularLaplacian f (‖x‖⁻¹ • x) / D ^ 2 := by
  rw [scaledCarrierGauge, carrierGauge_rayExtension (κ := κ) (p := p) hf hx]
  field_simp [hD, norm_ne_zero_iff.mpr hx]

/-- The exact four contributions from the chord barrier, at centered
exterior points. In particular the spherical part does not require a
geodesic-distance formula. -/
theorem carrierChordBarrier_scaledGauge {D κ p A K η Y₀ : ℝ} {n m x : R3}
    (hD : D ≠ 0) (hx : D ^ 2 < ‖x‖) :
    let u := ‖x‖⁻¹ • x
    let Y := D ^ 2 / ‖x‖
    let Hs := fun y : R3 => (-(D ^ 2 / 2)) * ⟪n, y⟫_ℝ ^ 2 + D * ⟪n, y⟫_ℝ + 0
    let Hq := fun y : R3 => 0 * ⟪m, y⟫_ℝ ^ 2 + (-(2 * D ^ 2)) * ⟪m, y⟫_ℝ + 2 * D ^ 2
    scaledCarrierGauge D κ p (carrierChordBarrier D A K η Y₀ n m) x =
      A * (angularLaplacian Hs u / D ^ 2) +
        K * (angularLaplacian Hq u / D ^ 2 +
          reflectionRadial D κ p (fun y => 4 * (y - Y₀) ^ 2) Y) +
        η * reflectionRadial D κ p (fun y => y⁻¹) Y := by
  intro u Y Hs Hq
  have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((sq_nonneg D).trans_lt hx))
  let s := fun y : R3 => Hs (‖y‖⁻¹ • y)
  let q := fun y : R3 => Hq (‖y‖⁻¹ • y)
  let rQ := fun y : ℝ => 4 * (y - Y₀) ^ 2
  let rad := fun y : R3 => rQ (D ^ 2 / ‖y‖)
  let inv := fun y : R3 => (D ^ 2 / ‖y‖)⁻¹
  have hs : ContDiff ℝ ∞ Hs :=
    ((contDiff_const.mul ((innerSL ℝ n).contDiff.pow 2)).add
      (contDiff_const.mul (innerSL ℝ n).contDiff)).add contDiff_const
  have hq : ContDiff ℝ ∞ Hq :=
    ((contDiff_const.mul ((innerSL ℝ m).contDiff.pow 2)).add
      (contDiff_const.mul (innerSL ℝ m).contDiff)).add contDiff_const
  have hrQ : ContDiff ℝ ∞ rQ := by unfold rQ; fun_prop
  have hIv : ContDiffOn ℝ ∞ (fun a : ℝ => a⁻¹) (Ioi 0) :=
    contDiffOn_id.inv fun y hy => ne_of_gt hy
  have hNear : ({0}ᶜ : Set R3) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx₀
  have hs' : ContDiffAt ℝ 2 s x :=
    ((hs.comp_contDiffOn trueDirection_smooth).contDiffAt hNear).of_le (by simp)
  have hq' : ContDiffAt ℝ 2 q x :=
    ((hq.comp_contDiffOn trueDirection_smooth).contDiffAt hNear).of_le (by simp)
  have hRad' : ContDiffAt ℝ 2 rad x :=
    ((hrQ.comp_contDiffOn trueInverseRadius_smooth).contDiffAt hNear).of_le (by simp)
  have hInv' : ContDiffAt ℝ 2 inv x := by
    have H := hIv.comp (trueInverseRadius_smooth (D := D)) (fun y hy =>
      div_pos (sq_pos_of_ne_zero hD) (norm_pos_iff.mpr hy))
    exact (H.contDiffAt hNear).of_le (by simp)
  have hEq : carrierChordBarrier D A K η Y₀ n m =ᶠ[𝓝 x]
      fun y => A * s y + K * (q y + rad y) + η * inv y := by
    have hNear' : ∀ᶠ y : R3 in 𝓝 x, D ^ 2 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [hNear'] with y hy
    have hMax : max (D ^ 2) ‖y‖ = ‖y‖ := max_eq_right hy.le
    simp only [carrierChordBarrier, exteriorChordHeight, exteriorChordSquared, exteriorInverseRadius,
      exteriorDirection, hMax, s, q, rad, inv, rQ, Hs, Hq]
    ring
  rw [scaledCarrierGauge_congr hEq,
    scaledCarrierGauge_add _ _ _ ((contDiffAt_const.mul hs').add (contDiffAt_const.mul (hq'.add hRad')))
      (contDiffAt_const.mul hInv'),
    scaledCarrierGauge_add _ _ _ (contDiffAt_const.mul hs') (contDiffAt_const.mul (hq'.add hRad')),
    scaledCarrierGauge_const_mul _ _ _ _ hs', scaledCarrierGauge_const_mul _ _ _ _ (hq'.add hRad'),
    scaledCarrierGauge_const_mul _ _ _ _ hInv', scaledCarrierGauge_add _ _ _ hq' hRad']
  change A * scaledCarrierGauge D κ p s x + K * (scaledCarrierGauge D κ p q x +
    scaledCarrierGauge D κ p rad x) + η * scaledCarrierGauge D κ p inv x = _
  have hS : scaledCarrierGauge D κ p s x = angularLaplacian Hs u / D ^ 2 :=
    scaledCarrierGauge_angular hD hx₀ hs
  have hQ : scaledCarrierGauge D κ p q x = angularLaplacian Hq u / D ^ 2 :=
    scaledCarrierGauge_angular hD hx₀ hq
  have hR : scaledCarrierGauge D κ p rad x = reflectionRadial D κ p rQ Y :=
    scaledCarrierGauge_radial hD hx₀ hrQ.contDiffOn
  have hI : scaledCarrierGauge D κ p inv x = reflectionRadial D κ p (fun y => y⁻¹) Y :=
    scaledCarrierGauge_radial hD hx₀ hIv
  rw [hS, hQ, hR, hI]

/-- A fixed finite chord-barrier slope dominates the reflected source
throughout every truncated shell. -/
def carrierChordSlope (D κ p K C : ℝ) : ℝ :=
  2 * (K * (4 + (8 / D ^ 2 + 8 * (2 * |κ| + 2 * |p| / D ^ 2))) + 2 * C + 1)

theorem carrierChordSlope_nonneg (D κ p : ℝ) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    0 ≤ carrierChordSlope D κ p K C := by unfold carrierChordSlope; positivity

theorem carrierChordBarrier_strict {D κ p K C η Y₀ : ℝ} {n m x : R3}
    (hD : 2 ≤ D) (hx : D ^ 2 < ‖x‖) (hK : 0 ≤ K) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hp : 0 ≤ 1 + p) (hκ : 1 + p ≤ κ * D ^ 2)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hY₀ : Y₀ ∈ Icc 0 (1 / 2))
    (hs : exteriorChordHeight D n x ∈ Icc 0 1) :
    scaledCarrierGauge D κ p (carrierChordBarrier D (carrierChordSlope D κ p K C) K η Y₀ n m) x ≤
      -2 * C - 1 := by
  have hd₀ : 0 < D := by linarith
  have hr : 0 < ‖x‖ := (sq_nonneg D).trans_lt hx
  let u : R3 := ‖x‖⁻¹ • x
  let Y := D ^ 2 / ‖x‖
  have hu : ‖u‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hs' : D * ⟪n, u⟫_ℝ ∈ Icc 0 1 := by
    simpa only [exteriorChordHeight, exteriorDirection, max_eq_right hx.le, u] using hs
  have hY : Y ∈ Icc 0 1 :=
    ⟨by dsimp [Y]; positivity, (div_le_one hr).mpr hx.le⟩
  have hYp : 0 < Y := div_pos (sq_pos_of_ne_zero hd₀.ne') hr
  have hS := sphereChordHeight_operator_le hD hn hu hs'
  have hQ := sphereChordSquared_operator_le hd₀.ne' hm hu
  have hR := reflectionRadial_quadratic_le (κ := κ) (p := p) hd₀.ne' hY hY₀
  have hI := reflectionRadial_inv_nonpos hd₀.ne' hYp hY.2 hp hκ
  rw [carrierChordBarrier_scaledGauge hd₀.ne' hx]
  have hA := mul_le_mul_of_nonneg_left hS (carrierChordSlope_nonneg D κ p hK hC)
  have hB := mul_le_mul_of_nonneg_left (add_le_add hQ hR) hK
  have hE := mul_nonpos_of_nonneg_of_nonpos hη hI
  dsimp only [carrierChordSlope] at hA ⊢
  linarith only [hA, hB, hE]

end MolecularGround.Fractional.ReciprocalCrossing
