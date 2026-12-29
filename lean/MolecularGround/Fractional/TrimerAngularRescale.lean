module

public import MolecularGround.Fractional.TrimerTaggedReduction
public import MolecularGround.Analysis.ScalarLocalAngular
public import MolecularGround.Analysis.RadialWeight

/-! The exact radial gauge and inverse-radius scaling used by the signed angular test. -/

open Filter Set Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The positive representative of `exp(-κr) r^p` for positive radius. -/
def carrierWeight (κ p r : ℝ) : ℝ := Real.exp (-κ * r + p * Real.log r)

theorem carrierWeight_deriv {κ p r : ℝ} (hr : 0 < r) :
    HasDerivAt (carrierWeight κ p) ((-κ + p / r) * carrierWeight κ p r) r := by
  have hA := (hasDerivAt_id r).const_mul (-κ)
  have hB := ((hasDerivAt_id r).log hr.ne').const_mul p
  unfold carrierWeight
  convert (hA.add hB).exp using 1
  · funext t
    rfl
  · change (-κ + p / r) * Real.exp (-κ * r + p * Real.log r) =
      Real.exp (-κ * r + p * Real.log r) * (-κ * 1 + p * (1 / r))
    ring

/-- The weighted scalar equation in ordinary polar coordinates. The signed
projection remains the same function when imposing the common gauge. -/
theorem carrierGauge_polar {Ω : Set R3} (hΩ : IsOpen Ω) {b : R3 → ℝ}
    (hb : ContDiffOn ℝ ∞ b Ω) {dir : R3} (hdir : ‖dir‖ = 1)
    {r κ p : ℝ} (hr : 0 < r) (hx : r • dir ∈ Ω) :
    gaugeDrift (fun x => carrierWeight κ p ‖x‖) b (r • dir) =
      deriv (deriv (fun s : ℝ => b (s • dir))) r +
        (-2 * κ + 2 * (p + 1) / r) * deriv (fun s : ℝ => b (s • dir)) r +
        (1 / r ^ 2) * angularLaplacian b (r • dir) := by
  let x : R3 := r • dir
  have hnorm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr.le, hdir]
  have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hr.ne')
  have hout (i : Fin 3) : partialDeriv i (fun x : R3 => carrierWeight κ p ‖x‖) x /
      carrierWeight κ p ‖x‖ = (-κ + p / r) * dir i := by
    have h : HasDerivAt (carrierWeight κ p)
        ((-κ + p / r) * carrierWeight κ p r) ‖x‖ := by
      rw [hnorm]
      exact carrierWeight_deriv hr
    have hC := h.comp_hasFDerivAt x
      ((contDiffAt_norm (n := 1) ℝ hx₀).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (fun y : R3 => carrierWeight κ p ‖y‖) _ x at hC
    rw [partialDeriv, hC.fderiv]
    change ((-κ + p / r) * carrierWeight κ p r) *
      fderiv ℝ (fun x : R3 => ‖x‖) x (EuclideanSpace.single i 1) /
        carrierWeight κ p ‖x‖ = _
    rw [fderiv_norm_apply hx₀, EuclideanSpace.inner_single_right, hnorm]
    have hp : 0 < carrierWeight κ p r := Real.exp_pos _
    have hCoeff : x i = r * dir i := rfl
    rw [hCoeff]
    field_simp [hr.ne', hp.ne']
    simp [mul_assoc, mul_comm, mul_left_comm]
  have hline : HasDerivAt (fun s : ℝ => b (s • dir)) (fderiv ℝ b x dir) r :=
    ((hb.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const dir)
  have hInner : (∑ i, dir i * partialDeriv i b x) = deriv (fun s : ℝ => b (s • dir)) r := by
    rw [hline.deriv, fderiv_apply_eq_sum]
    rfl
  have hPolar := scalar_polar_laplacian_local hΩ hb dir hdir hr hx
  unfold gaugeDrift
  change Δ b x + (2 : ℝ) * (∑ i,
      (partialDeriv i (fun y : R3 => carrierWeight κ p ‖y‖) x / carrierWeight κ p ‖x‖) *
        partialDeriv i b x) = _
  rw [hPolar]
  simp_rw [hout, mul_assoc, ← Finset.mul_sum]
  rw [hInner]
  norm_num [Fintype.card_fin]
  ring

/-- The radial part of the angular test under `Y=D²/r`. Here `f''` and
`f'` are derivatives of the same signed carrier in the new variable. -/
theorem inverseRadius_radial {D κ p r : ℝ} (hr : 0 < r)
    {f f' f'' : ℝ → ℝ}
    (h1 : ∀ᶠ y in 𝓝 (D ^ 2 / r), HasDerivAt f (f' y) y)
    (h2 : HasDerivAt f' (f'' (D ^ 2 / r)) (D ^ 2 / r)) :
    let F := fun s => f (D ^ 2 / s)
    let Y := D ^ 2 / r
    deriv (deriv F) r + (-2 * κ + 2 * (p + 1) / r) * deriv F r =
      (D ^ 4 / r ^ 4) * f'' Y +
        (D ^ 2 / r ^ 2) * (2 * κ - 2 * p / r) * f' Y := by
  intro F Y
  have hY (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t => D ^ 2 / t) (-(D ^ 2) / s ^ 2) s := by
    convert (hasDerivAt_inv hs.ne').const_mul (D ^ 2) using 1
    · funext t
      ring
    · ring
  have hF : (HasDerivAt F (f' (D ^ 2 / r) * (-(D ^ 2) / r ^ 2)) r) :=
    h1.self_of_nhds.comp r (hY r hr)
  have hEq : deriv F =ᶠ[𝓝 r] fun s => f' (D ^ 2 / s) * (-(D ^ 2) / s ^ 2) := by
    have hYc : Tendsto (fun t => D ^ 2 / t) (𝓝 r) (𝓝 (D ^ 2 / r)) := (hY r hr).continuousAt
    have h1' : ∀ᶠ s in 𝓝 r, HasDerivAt f (f' (D ^ 2 / s)) (D ^ 2 / s) := hYc.eventually h1
    filter_upwards [Ioi_mem_nhds hr, h1'] with s hs hs'
    exact (hs'.comp s (hY s hs)).deriv
  have hK : HasDerivAt (fun s : ℝ => -(D ^ 2) / s ^ 2) ((2 * D ^ 2) / r ^ 3) r := by
    convert (hasDerivAt_const r (-(D ^ 2))).div ((hasDerivAt_id r).pow 2)
      (pow_ne_zero 2 hr.ne') using 1
    · funext s
      rfl
    · change (2 * D ^ 2) / r ^ 3 = (0 * r ^ 2 - (-(D ^ 2)) * ((2 : ℕ) * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2
      norm_num
      field_simp [hr.ne']
  have hL : HasDerivAt (fun s => f' (D ^ 2 / s) * (-(D ^ 2) / s ^ 2))
      ((f'' (D ^ 2 / r) * (-(D ^ 2) / r ^ 2)) * (-(D ^ 2) / r ^ 2) +
        f' (D ^ 2 / r) * (2 * D ^ 2 / r ^ 3)) r := (h2.comp r (hY r hr)).mul hK
  rw [hEq.deriv_eq, hL.deriv, hF.deriv]
  dsimp only [Y]
  field_simp [hr.ne']
  ring

/-- The normalized angular error operator in the variable `Y=D²/r`.
The angular Laplacian in the last term is on the unit sphere direction
and acquires the factor `1/D²` for the radius-`D` sphere. -/
theorem carrierGauge_inverseRadius {Ω : Set R3} (hΩ : IsOpen Ω) {b : R3 → ℝ}
    (hb : ContDiffOn ℝ ∞ b Ω) {dir : R3} (hdir : ‖dir‖ = 1)
    {D r κ p : ℝ} (hD : D ≠ 0) (hr : 0 < r) (hx : r • dir ∈ Ω)
    {f f' f'' : ℝ → ℝ}
    (hRep : (fun s : ℝ => b (s • dir)) =ᶠ[𝓝 r] fun s => f (D ^ 2 / s))
    (h1 : ∀ᶠ y in 𝓝 (D ^ 2 / r), HasDerivAt f (f' y) y)
    (h2 : HasDerivAt f' (f'' (D ^ 2 / r)) (D ^ 2 / r)) :
    let Y := D ^ 2 / r
    (r ^ 2 / D ^ 2) * gaugeDrift (fun x => carrierWeight κ p ‖x‖) b (r • dir) =
      (Y ^ 2 / D ^ 2) * f'' Y + (2 * κ - 2 * p * Y / D ^ 2) * f' Y +
        angularLaplacian b (r • dir) / D ^ 2 := by
  intro Y
  rw [carrierGauge_polar hΩ hb hdir hr hx, hRep.deriv.deriv_eq, hRep.deriv_eq,
    inverseRadius_radial (D := D) (κ := κ) (p := p) hr h1 h2]
  dsimp only [Y]
  field_simp [hD, hr.ne']

end MolecularGround.Fractional.ReciprocalCrossing
