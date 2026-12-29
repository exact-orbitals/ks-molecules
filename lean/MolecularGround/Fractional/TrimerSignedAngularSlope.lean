module

public import MolecularGround.Fractional.TrimerCrossingAnnuli
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import MolecularGround.Fractional.TrimerSignedProfile

/-! Transverse chart slopes from the centered signed-carrier Lipschitz bound. -/

open Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The centered unit direction indexed by the reviewed transverse and
latitude coordinates. -/
def unitAngularPoint (D ξ ζ : ℝ) : R3 := crossingChart D (chartPoint 1 ξ ζ)

/-- A purely angular coordinate bound, uniform on patches where the north
coordinate stays bounded below. -/
theorem unitAngularPoint_transverse_chord {D ξ ξ₀ ζ m s₀ : ℝ}
    (hD : 0 < D) (hs₀ : 0 < s₀)
    (hξ : |ξ| ≤ m) (hξ₀ : |ξ₀| ≤ m)
    (hN : s₀ ≤ north D (chartPoint 1 ξ ζ)) (hN₀ : s₀ ≤ north D (chartPoint 1 ξ₀ ζ)) :
    D * ‖unitAngularPoint D ξ ζ - unitAngularPoint D ξ₀ ζ‖ ≤
      (1 + m / s₀) * |ξ - ξ₀| := by
  let S := north D (chartPoint 1 ξ ζ)
  let S₀ := north D (chartPoint 1 ξ₀ ζ)
  have hPos : 0 < S := hs₀.trans_le hN
  have hPos₀ : 0 < S₀ := hs₀.trans_le hN₀
  have hSq : S ^ 2 = D ^ 2 - ξ ^ 2 - ζ ^ 2 := by
    change Real.sqrt (D ^ 2 - ξ ^ 2 - ζ ^ 2) ^ 2 = _
    exact Real.sq_sqrt (Real.sqrt_pos.mp hPos).le
  have hSq₀ : S₀ ^ 2 = D ^ 2 - ξ₀ ^ 2 - ζ ^ 2 := by
    change Real.sqrt (D ^ 2 - ξ₀ ^ 2 - ζ ^ 2) ^ 2 = _
    exact Real.sq_sqrt (Real.sqrt_pos.mp hPos₀).le
  have hS : |S - S₀| ≤ (m / s₀) * |ξ - ξ₀| := by
    have hSum : 0 < S + S₀ := add_pos hPos hPos₀
    have hDef : (S - S₀) * (S + S₀) = -(ξ - ξ₀) * (ξ + ξ₀) := by
      nlinarith only [hSq, hSq₀]
    have hAbs := congrArg abs hDef
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hSum] at hAbs
    have hUp : |ξ + ξ₀| ≤ 2 * m :=
      (abs_add_le _ _).trans ((add_le_add hξ hξ₀).trans_eq (by ring))
    have hMul : |S - S₀| * (2 * s₀) ≤ 2 * m * |ξ - ξ₀| := by
      calc
        _ ≤ |S - S₀| * (S + S₀) := mul_le_mul_of_nonneg_left
          (by linarith [hN, hN₀]) (abs_nonneg _)
        _ = |ξ - ξ₀| * |ξ + ξ₀| := hAbs
        _ ≤ |ξ - ξ₀| * (2 * m) := mul_le_mul_of_nonneg_left hUp (abs_nonneg _)
        _ = _ := by ring
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * s₀ by positivity)).mp
    have hId : m / s₀ * |ξ - ξ₀| * (2 * s₀) = 2 * m * |ξ - ξ₀| := by
      field_simp [hs₀.ne']
    simpa only [mul_comm (2 * s₀)] using hMul.trans_eq hId.symm
  let e₀ : R3 := EuclideanSpace.single 0 1
  let e₂ : R3 := EuclideanSpace.single 2 1
  have heq : D • (unitAngularPoint D ξ ζ - unitAngularPoint D ξ₀ ζ) =
      (ξ - ξ₀) • e₀ + (S - S₀) • e₂ := by
    ext i
    fin_cases i <;> simp [unitAngularPoint, chartPoint, e₀, e₂, S, S₀] <;>
      field_simp [hD.ne']
  have hnorm : D * ‖unitAngularPoint D ξ ζ - unitAngularPoint D ξ₀ ζ‖ =
      ‖(ξ - ξ₀) • e₀ + (S - S₀) • e₂‖ := by
    rw [← heq, norm_smul, Real.norm_of_nonneg hD.le]
  rw [hnorm]
  calc
    _ ≤ ‖(ξ - ξ₀) • e₀‖ + ‖(S - S₀) • e₂‖ := norm_add_le _ _
    _ = |ξ - ξ₀| + |S - S₀| := by simp [e₀, e₂, norm_smul, Real.norm_eq_abs]
    _ ≤ _ := (add_le_add le_rfl hS).trans_eq (by ring)

/-- The pointwise reflected-carrier bound on nearby actual directions
bounds the transverse derivative of the same signed error profile. -/
theorem transverse_deriv_of_angularLipschitz {f : ℝ → ℝ} {ξ L : ℝ}
    (hf : DifferentiableAt ℝ f ξ)
    (h : ∀ᶠ t in 𝓝[≠] ξ, |f t - f ξ| ≤ L * |t - ξ|) :
    |deriv f ξ| ≤ L := by
  have hLim := hf.hasDerivAt.tendsto_slope
  have hAbs : Tendsto (fun t => |slope f ξ t|) (𝓝[≠] ξ) (𝓝 |deriv f ξ|) :=
    continuous_abs.continuousAt.tendsto.comp hLim
  apply le_of_tendsto hAbs
  filter_upwards [self_mem_nhdsWithin, h] with t ht hle
  have ht' : t ≠ ξ := ht
  have hPos : 0 < |t - ξ| := abs_pos.mpr (sub_ne_zero.mpr ht')
  change |slope f ξ t| ≤ L
  simp only [slope, smul_eq_mul, abs_mul, abs_inv]
  have H := (div_le_iff₀ hPos).mpr hle
  change |t - ξ|⁻¹ * |f t - f ξ| ≤ L
  simpa only [div_eq_mul_inv, mul_comm] using H

/-- The same signed error's transverse derivative on the physical slice.
The lower north margin and angular bounds remain explicit. -/
theorem centered_signedError_transverse {D r ξ ζ M s₀ L : ℝ} (hD : 0 < D)
    (hs₀ : 0 < s₀) (hL : 0 ≤ L) {E : R3 → ℝ}
    (hξ : |ξ| ≤ M) (hN₀ : s₀ ≤ north D (chartPoint 1 ξ ζ))
    (hf : DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ)
    (hAng : ∀ᶠ t in 𝓝[≠] ξ, |t| ≤ M ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
      |E (r • unitAngularPoint D t ζ) - E (r • unitAngularPoint D ξ ζ)| ≤
        L * (D * ‖unitAngularPoint D t ζ - unitAngularPoint D ξ ζ‖)) :
    |deriv (fun t => E (r • unitAngularPoint D t ζ)) ξ| ≤ L * (1 + M / s₀) := by
  apply transverse_deriv_of_angularLipschitz hf
  filter_upwards [hAng] with t ht
  exact ht.2.2.trans ((mul_le_mul_of_nonneg_left
    (unitAngularPoint_transverse_chord hD hs₀ ht.1 hξ ht.2.1 hN₀) hL).trans_eq (by ring))

/-- The actual signed carrier is the reviewed reference plus the same
physical error on the centered slice. The Lipschitz estimate controls that
error's derivative, and the amplitude estimate controls the two signs. -/
theorem trueSignedSlice_root_slope {D r ζ l u M s₀ L d ε : ℝ} (hD : 0 < D)
    (hs₀ : 0 < s₀) (hL : 0 ≤ L) (hlu : l < u) {E : R3 → ℝ} {P : ℝ → ℝ}
    (hP : DifferentiableOn ℝ P (interior (Icc l u)))
    (hPl : P l < -ε) (hPu : ε < P u)
    (hPSlope : ∀ ξ ∈ interior (Icc l u), d + ε ≤ deriv P ξ)
    (hAmp : ∀ ξ ∈ Icc l u, |E (r • unitAngularPoint D ξ ζ)| ≤ ε)
    (hAngular : ∀ ξ ∈ interior (Icc l u),
      |ξ| ≤ M ∧ s₀ ≤ north D (chartPoint 1 ξ ζ) ∧
      DifferentiableAt ℝ (fun t => E (r • unitAngularPoint D t ζ)) ξ)
    (hLip : ∀ ξ ∈ interior (Icc l u), ∀ᶠ t in 𝓝[≠] ξ,
      |t| ≤ M ∧ s₀ ≤ north D (chartPoint 1 t ζ) ∧
      |E (r • unitAngularPoint D t ζ) - E (r • unitAngularPoint D ξ ζ)| ≤
        L * (D * ‖unitAngularPoint D t ζ - unitAngularPoint D ξ ζ‖))
    (hSmall : L * (1 + M / s₀) ≤ ε)
    (hCont : ContinuousOn (fun ξ => P ξ + E (r • unitAngularPoint D ξ ζ)) (Icc l u)) :
    let B := fun ξ => P ξ + E (r • unitAngularPoint D ξ ζ)
    (∃ root ∈ Ioo l u, B root = 0) ∧ ∀ ξ ∈ interior (Icc l u), d ≤ deriv B ξ := by
  intro B
  apply signedRoot_of_referenceErrors hlu hCont hPl hPu
  · rw [add_sub_cancel_left]
    exact hAmp l (left_mem_Icc.mpr hlu.le)
  · rw [add_sub_cancel_left]
    exact hAmp u (right_mem_Icc.mpr hlu.le)
  · exact hPSlope
  · intro ξ hξ
    obtain ⟨hx, hN, hDiff⟩ := hAngular ξ hξ
    have hErr := centered_signedError_transverse hD hs₀ hL hx hN hDiff (hLip ξ hξ)
    have hDP := (hP ξ hξ).differentiableAt (isOpen_interior.mem_nhds hξ)
    change |deriv (fun t => P t + E (r • unitAngularPoint D t ζ)) ξ - deriv P ξ| ≤ ε
    rw [deriv_fun_add hDP hDiff, add_sub_cancel_left]
    exact hErr.trans hSmall

end MolecularGround.Fractional.ReciprocalCrossing
