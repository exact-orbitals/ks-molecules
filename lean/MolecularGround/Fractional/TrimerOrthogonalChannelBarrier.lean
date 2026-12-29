module

public import MolecularGround.Fractional.TrimerTaggedErrorComparison
public import MolecularGround.Fractional.TrimerCarrierLaplacian

/-! A fixed positive spectator gap gives an inverse-square loss relative to
the common radial carrier. The comparison keeps the full Hilbert norm. -/

open Filter MeasureTheory Set Topology Metric
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exterior inhomogeneous comparison, with boundary determined by one
inner sphere and decay at infinity. -/
theorem taggedError_compare_exterior {R : ℝ} {u l : R3 → H}
    {G : Fin 3 → R3 → H} {V S b : R3 → ℝ}
    (hu : HasH2Laplacian u G l) (huc : Continuous u)
    (hDecay : ∀ ε > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ → ‖u x‖ < ε)
    (hV : ContinuousOn V {x | R < ‖x‖}) (hVp : ∀ x, R < ‖x‖ → 0 < V x)
    (hS : ContinuousOn S {x | R < ‖x‖}) (hSp : ∀ x, R < ‖x‖ → 0 ≤ S x)
    (hEq : ∀ᵐ x ∂volume, R < ‖x‖ →
      2 * (V x * ‖u x‖ ^ 2 - S x * ‖u x‖) ≤ ⟪u x,l x⟫_ℝ)
    (hbc : Continuous b) (hb : ContDiffOn ℝ ∞ b {x | R < ‖x‖})
    (hb₀ : ∀ x, R ≤ ‖x‖ → 0 ≤ b x)
    (hBarrier : ∀ x, R < ‖x‖ → S x ≤ -(Δ b x)/2 + V x * b x)
    (hSphere : ∀ x, ‖x‖ = R → ‖u x‖ ≤ b x) :
    ∀ x, R ≤ ‖x‖ → ‖u x‖ ≤ b x := by
  intro x hx
  by_contra! hx'
  let ε := (‖u x‖ - b x)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hx')
  obtain ⟨L₀, hL₀⟩ := hDecay ε hε
  let L := max L₀ (‖x‖ + 1)
  let K : Set R3 := {y | R ≤ ‖y‖} ∩ closedBall 0 L
  let Ω : Set R3 := {y | R < ‖y‖} ∩ ball 0 L
  have hK : IsCompact K := (isCompact_closedBall (0 : R3) L).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hΩK : Ω ⊆ K := fun y hy => ⟨(show R < ‖y‖ from hy.1).le, ball_subset_closedBall hy.2⟩
  have hxL : ‖x‖ < L := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hxK : x ∈ K := ⟨hx, mem_closedBall_zero_iff.mpr hxL.le⟩
  let b' := fun y => b y + ε
  have hb' : ContDiffOn ℝ ∞ b' Ω := (hb.mono inter_subset_left).add contDiffOn_const
  have hb'Δ (y) (hy : y ∈ Ω) : Δ b' y = Δ b y := by
    rw [show b' = b + fun _ => ε from rfl]
    rw [((hb.mono inter_subset_left).contDiffAt (hΩ.mem_nhds hy)).of_le (by simp) |>.laplacian_add
      (contDiffAt_const)]
    simp [InnerProductSpace.laplacian_const]
  have hBar (y) (hy : y ∈ Ω) : S y ≤ -(Δ b' y)/2 + V y * b' y := by
    rw [hb'Δ y hy]
    have ht := mul_nonneg (hVp y hy.1).le hε.le
    dsimp [b']
    linarith only [hBarrier y hy.1,ht]
  have hBound (y) (hy : y ∈ K) (hyN : y ∉ Ω) : ‖u y‖ ≤ b' y := by
    by_cases hyR : ‖y‖ = R
    · exact (hSphere y hyR).trans (le_add_of_nonneg_right hε.le)
    have hyR' : R < ‖y‖ := lt_of_le_of_ne hy.1 (fun h => hyR h.symm)
    have hyL : L ≤ ‖y‖ := by
      by_contra! h
      exact hyN ⟨hyR',mem_ball_zero_iff.mpr h⟩
    have hsmall := hL₀ y ((le_max_left _ _).trans hyL)
    exact hsmall.le.trans (le_add_of_nonneg_left (hb₀ y hy.1))
  have h := taggedError_compare_compact hK hΩ hΩK hu huc
    (hV.mono inter_subset_left) (fun y hy => hVp y hy.1)
    (hS.mono inter_subset_left) (fun y hy => hSp y hy.1)
    (hEq.mono fun y hy hyΩ => hy hyΩ.1) (hbc.add continuous_const) hb' hBar hBound x hxK
  dsimp [b', ε] at h
  linarith

/-- Exact rewriting of the inverse-square profile in the original carrier
gauge. -/
theorem carrierWeight_sub_two {κ p r : ℝ} (hr : 0 < r) :
    carrierWeight κ (p-2) r = carrierWeight κ p r / r^2 := by
  rw [carrierWeight, carrierWeight, show -κ*r+(p-2)*Real.log r =
    -κ*r+p*Real.log r + -(2*Real.log r) by ring, Real.exp_add, Real.exp_neg,
    show Real.exp (2 * Real.log r) = r^2 by
      rw [two_mul, Real.exp_add, Real.exp_log hr, pow_two], div_eq_mul_inv]

/-- Beyond a fixed-molecule radius the positive gap controls the full
radial residual of the inverse-square carrier. -/
theorem orthogonalCarrier_barrier {κ p δ R B : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R)
    (hlarge : 4 * (|κ*(p-1)| + |(p-2)*(p-1)|/2) ≤ δ * R)
    (hB : 0 ≤ B) {x : R3} (hx : R < ‖x‖) :
    (B * (δ/4)) * (carrierWeight κ p ‖x‖ / ‖x‖^2) ≤
      -(Δ (fun y : R3 => B * carrierWeight κ (p-2) ‖y‖) x)/2 +
      (κ^2/2+δ/2) * (B * carrierWeight κ (p-2) ‖x‖) := by
  let r := ‖x‖
  let w := fun y : R3 => carrierWeight κ (p-2) ‖y‖
  have hr1 : 1 ≤ r := hR.trans hx.le
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp hr.ne'
  have hw : 0 < w x := Real.exp_pos _
  have hq := carrierWeight_laplacian_half (κ := κ) (p := p-2) hx₀
  change Δ w x / (2 * w x) = κ^2/2 - κ*((p-2)+1)/r + (p-2)*((p-2)+1)/(2*r^2) at hq
  have hΔ := (div_eq_iff (mul_ne_zero (by norm_num) hw.ne')).mp hq
  have hV : δ/4 ≤ δ/2 + κ*(p-1)/r - (p-2)*(p-1)/(2*r^2) := by
    let a := κ*(p-1)
    let c := (p-2)*(p-1)
    have ha := neg_abs_le a
    have hc := le_abs_self c
    have h₁ : (-|a|)/r ≤ a/r := div_le_div_of_nonneg_right ha hr.le
    have h₂ : c/(2*r^2) ≤ |c|/(2*r) := by
      refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr1)])
    have h₃ : (|a| + |c|/2)/r ≤ δ/4 := by
      apply (div_le_iff₀ hr).mpr
      have ht := mul_le_mul_of_nonneg_left hx.le hδ.le
      change 4 * (|a| + |c|/2) ≤ δ * R at hlarge
      nlinarith only [hlarge,ht]
    change δ/4 ≤ δ/2 + a/r - c/(2*r^2)
    rw [neg_div] at h₁
    rw [add_div, div_div] at h₃
    linarith only [h₁,h₂,h₃]
  have hs : ContDiffAt ℝ 2 w x :=
    ((contDiffAt_const.mul (contDiffAt_norm ℝ hx₀)).add
      (contDiffAt_const.mul ((contDiffAt_norm ℝ hx₀).log hr.ne'))).exp
  rw [← carrierWeight_sub_two hr]
  change B * (δ/4) * w x ≤ -(Δ (B • w) x)/2 + (κ^2/2+δ/2) * (B*w x)
  rw [InnerProductSpace.laplacian_smul B hs, hΔ]
  change _ ≤ -(B * _)/2 + _
  rw [show p-2+1 = p-1 by ring]
  nlinarith only [mul_le_mul_of_nonneg_left hV (mul_nonneg hB hw.le)]


/-- The other-channel Hilbert norm is bounded by the common carrier with
two extra inverse powers, once its diagonal gap and directional source
are available outside a fixed sphere. -/
theorem orthogonalChannel_decay {u l : R3 → H} {G : Fin 3 → R3 → H}
    {κ p δ C R₀ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hu : HasH2Laplacian u G l) (huc : Continuous u)
    (hDecay : ∀ ε > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ → ‖u x‖ < ε)
    (hEq : ∀ᵐ x ∂volume, R₀ < ‖x‖ →
      2 * ((κ^2/2+δ/2) * ‖u x‖^2 -
        (C * (carrierWeight κ p ‖x‖ / ‖x‖^2)) * ‖u x‖) ≤ ⟪u x,l x⟫_ℝ) :
    ∃ R B : ℝ, R₀ ≤ R ∧ 1 ≤ R ∧ 0 ≤ B ∧
      ∀ x, R ≤ ‖x‖ → ‖u x‖ ≤ B * (carrierWeight κ p ‖x‖ / ‖x‖^2) := by
  let R := max R₀ (max 1 (4*(|κ*(p-1)|+|(p-2)*(p-1)|/2)/δ))
  have hR₀ : R₀ ≤ R := le_max_left _ _
  have hR : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRlarge : 4 * (|κ*(p-1)|+|(p-2)*(p-1)|/2) ≤ δ*R := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : R3) R).exists_bound_of_continuousOn huc.continuousOn
  let B := max (4*C/δ) (M/carrierWeight κ (p-2) R)
  have hB : 0 ≤ B := (by positivity : 0 ≤ 4*C/δ).trans (le_max_left _ _)
  have hBC : C ≤ B*(δ/4) := by
    have h := (div_le_iff₀ hδ).mp (show 4*C/δ ≤ B from le_max_left _ _)
    nlinarith only [h]
  let w := fun x : R3 => carrierWeight κ (p-2) ‖x‖
  let b := fun x : R3 => B * carrierWeight κ (p-2) (max R ‖x‖)
  let W := fun x : R3 => C * (carrierWeight κ p ‖x‖ / ‖x‖^2)
  let Ω : Set R3 := {x | R < ‖x‖}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hmax : Continuous (fun x : R3 => max R ‖x‖) := continuous_const.max continuous_norm
  have hlog : Continuous (fun x : R3 => Real.log (max R ‖x‖)) :=
    hmax.log fun x => (hRpos.trans_le (le_max_left _ _)).ne'
  have hbc : Continuous b := by
    have hr : Continuous (fun x : R3 => -κ * max R ‖x‖ + (p-2)*Real.log (max R ‖x‖)) :=
      (continuous_const.mul hmax).add (continuous_const.mul hlog)
    exact continuous_const.mul (Real.continuous_exp.comp hr)
  have hEqb (x : R3) (hx : x ∈ Ω) :
      b =ᶠ[𝓝 x] fun y => B * w y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp only [b,w,max_eq_right (show R < ‖y‖ from hy).le]
  have hWsmooth (q : ℝ) (x : R3) (hx : x ∈ Ω) :
      ContDiffAt ℝ ∞ (fun y : R3 => carrierWeight κ q ‖y‖) x := by
    have hr : 0 < ‖x‖ := hRpos.trans hx
    have hn : ContDiffAt ℝ ∞ (fun y : R3 => ‖y‖) x :=
      contDiffAt_norm ℝ (norm_ne_zero_iff.mp hr.ne')
    exact ((contDiffAt_const.mul hn).add (contDiffAt_const.mul (hn.log hr.ne'))).exp
  have hbS : ContDiffOn ℝ ∞ b Ω := fun x hx =>
    ((contDiffAt_const.mul (hWsmooth (p-2) x hx)).congr_of_eventuallyEq
      (hEqb x hx)).contDiffWithinAt
  have hWc : ContinuousOn W Ω := fun x hx => by
    have hr : 0 < ‖x‖ := hRpos.trans hx
    exact (continuousAt_const.mul ((hWsmooth p x hx).continuousAt.div
      (continuous_norm.continuousAt.pow 2) (pow_ne_zero _ hr.ne'))).continuousWithinAt
  have hBpoint : ∀ x, R ≤ ‖x‖ → b x = B * (carrierWeight κ p ‖x‖ / ‖x‖^2) := by
    intro x hx
    rw [show b x = B * carrierWeight κ (p-2) ‖x‖ from by simp only [b,max_eq_right hx],
      carrierWeight_sub_two (hRpos.trans_le hx)]
  have hBar : ∀ x, R < ‖x‖ → W x ≤ -(Δ b x)/2 + (κ^2/2+δ/2) * b x := by
    intro x hx
    have hbL := (InnerProductSpace.laplacian_congr_nhds (hEqb x hx)).eq_of_nhds
    rw [hbL, (hEqb x hx).eq_of_nhds]
    exact (mul_le_mul_of_nonneg_right hBC (div_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans
      (orthogonalCarrier_barrier hδ hR hRlarge hB hx)
  have hSph : ∀ x, ‖x‖ = R → ‖u x‖ ≤ b x := by
    intro x hx
    have hMx := hM x (mem_sphere_zero_iff_norm.mpr hx)
    have hBw : M ≤ B * carrierWeight κ (p-2) R :=
      (div_le_iff₀ (Real.exp_pos _)).mp (show M/carrierWeight κ (p-2) R ≤ B from le_max_right _ _)
    exact hMx.trans (by simpa only [b,hx,max_self] using hBw)
  refine ⟨R,B,hR₀,hR,hB,fun x hx => ?_⟩
  rw [← hBpoint x hx]
  exact taggedError_compare_exterior hu huc hDecay continuousOn_const
    (fun _ _ => add_pos_of_nonneg_of_pos (by positivity) (half_pos hδ)) hWc
    (fun _ _ => mul_nonneg hC (div_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    (hEq.mono fun x hh hx => hh (hR₀.trans_lt hx)) hbc hbS
    (fun _ _ => mul_nonneg hB (Real.exp_pos _).le) hBar hSph x hx

end MolecularGround.Fractional.ReciprocalCrossing
