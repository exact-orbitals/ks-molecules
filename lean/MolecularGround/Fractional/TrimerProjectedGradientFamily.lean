module

public import MolecularGround.Fractional.TrimerProjectedAnnularEnergy
public import MolecularGround.Fractional.TrimerCarrierDriftBounds
public import MolecularGround.Fractional.TrimerCrossingAnnuli
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The actual projected radial gauge supplies the quadratic annular
gradient bound consumed by the logarithmic cutoff family. -/

open Filter MeasureTheory Set Metric
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem annularBump_mass_le {θ : R3 → ℝ} (hθ : IsTest θ) {R : ℝ} (hR : 0 < R)
    (hS : tsupport θ ⊆ ball 0 (4 * R)) (hB : ∀ x, θ x ∈ Icc (0 : ℝ) 1) :
    mass θ ≤ (64 * (Real.pi * 4 / 3)) * R ^ 3 := by
  let U := ball (0 : R3) (4 * R)
  have hC : Continuous (fun x => θ x ^ 2) := hθ.smooth.continuous.pow 2
  have hI := hC.integrable_of_hasCompactSupport (μ := volume)
    (hθ.compact.comp_left (g := fun z : ℝ => z ^ 2) (by simp))
  have hU : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hOne : Integrable (U.indicator (fun _ : R3 => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hU)
  have he := integral_mono hI hOne fun x => by
    change θ x ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      simpa using pow_le_pow_left₀ (hB x).1 (hB x).2 2
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))]
      norm_num
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one] at he
  change mass θ ≤ (volume U).toReal at he
  refine he.trans_eq ?_
  dsimp [U]
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * R),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- The fixed chart and the projected source bound on a larger exterior
rectangle imply a uniform quadratic gradient bound on the inner annulus.
In particular, neither a separate derivative bound on the projected
profile nor a derivative bound on its root curve is needed. -/
theorem projectedGradientFamily_of_carrierSource {D κ p R₀ M F : ℝ} (hD : 0 < D)
    (hR₀ : 4 ≤ R₀) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {U K Ω : Set R3} (hU : IsOpen U) (hUSrc : U ⊆ chartSource D)
    (hURad : ∀ x ∈ U, x 0 ∈ Ioo (1 / 4) 4) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΩ : IsOpen Ω) {B : R3 → ℝ} (hB : ContDiffOn ℝ ∞ B Ω)
    (hSrc : ∀ R ≥ R₀, ∀ x ∈ crossingChart D '' (radialScale R '' U),
      x ∈ Ω ∧ |B x| ≤ M ∧
        |gaugeDrift (fun y : R3 => carrierWeight κ p ‖y‖) B x| ≤ F / ‖x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ R₀,
      (∫ x in crossingChart D '' (radialScale R '' K), ∑ i, partialDeriv i B x ^ 2) ≤ C * R ^ 2 := by
  obtain ⟨θ, E, hE, hθ⟩ := exists_boundedCrossingBumps hD hU hUSrc hK hKU
  let W := 64 * (Real.pi * 4 / 3)
  let A := 2 * (|κ| + |p|)
  let G := (4 * |κ| + 2 * |p|) / (1 / 4 : ℝ)
  let C := M ^ 2 * (1 + A / 2) * E +
    (M * (16 * F) + M ^ 2 * (G / 2 + (3 * A) / 2)) * W
  have hW0 : 0 ≤ W := by dsimp [W]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  let T := crossingChart D '' (radialScale R '' K)
  let S := crossingChart D '' (radialScale R '' U)
  have hTC : IsCompact T := by
    have he : T = (fun x : R3 => R • x) '' (crossingChart D '' K) := by
      change crossingChart D '' (radialScale R '' K) = _
      rw [image_image, image_image]
      exact Set.image_congr fun x _ => crossingChart_radialScale D R x
    rw [he]
    have hScale : Continuous (fun x : R3 => R • x) := by
      change Continuous ((fun _ : R3 => R) • (id : R3 → R3))
      exact continuous_const.smul continuous_id
    exact (hK.image (crossingChart_continuous D)).image hScale
  have hRad (x : R3) (hx : x ∈ S) : R / 4 < ‖x‖ ∧ ‖x‖ < 4 * R := by
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    have h := hURad p hp
    rw [crossingChart_radialScale, norm_smul, Real.norm_of_nonneg hR0.le, norm_crossingChart hD (hUSrc hp)]
    exact ⟨(by nlinarith [mul_lt_mul_of_pos_left h.1 hR0]), (by nlinarith [mul_lt_mul_of_pos_left h.2 hR0])⟩
  let Ω' := Ω ∩ ({0}ᶜ : Set R3)
  have hΩ' : IsOpen Ω' := hΩ.inter isOpen_compl_singleton
  have hSΩ : S ⊆ Ω' := fun x hx => ⟨(hSrc R hR x hx).1, by
    have h := (hRad x hx).1
    exact norm_ne_zero_iff.mp (by linarith : ‖x‖ ≠ 0)⟩
  obtain ⟨hθT, hθS, hθB, ⟨V, hV, hTV, hθ1⟩, hθE⟩ := hθ R hR0
  have hθMass := annularBump_mass_le hθT hR0
    (fun x hx => mem_ball_zero_iff.mpr ((hRad x (hθS hx)).2)) hθB
  have hVsub : T ⊆ V := hTV
  have hθK : kinetic (θ R) ≤ E * R := hθE.le
  refine projected_annular_gradient_le hΩ' hV hVsub hTC.measurableSet (hB.mono inter_subset_left)
    hθT (hθS.trans hSΩ) hθ1 (fun i => (carrierDrift_contDiffOn κ p i).mono inter_subset_right)
    hR1 hM (by positivity : 0 ≤ 16 * F) hA0 hG0 hE hW0 hθK hθMass ?_
  intro x hx
  have hxS := hθS hx
  have hR4 := (hRad x hxS).1
  have hnorm1 : 1 ≤ ‖x‖ := by linarith
  have hBand : (1 / 4 : ℝ) * R ≤ ‖x‖ := by linarith
  obtain ⟨hDrift, hDiv⟩ := carrierDrift_bounds (by norm_num : 0 < (1 / 4 : ℝ)) hR0 hnorm1 hBand
  obtain ⟨_, hBx, hEq⟩ := hSrc R hR x hxS
  have he : Δ B x + ∑ i, carrierDrift κ p i x * partialDeriv i B x =
      gaugeDrift (fun y : R3 => carrierWeight κ p ‖y‖) B x := by
    simp only [carrierDrift, gaugeDrift, smul_eq_mul, Finset.mul_sum, mul_assoc]
  refine ⟨hBx, ?_, hDrift, hDiv⟩
  rw [he]
  have hSq : (R / 4) ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hR4.le 2
  refine hEq.trans ((div_le_div_of_nonneg_left hF (by positivity) hSq).trans_eq ?_)
  ring

/-- The rectangle of the strip cutoff has the same outer annular
gradient bound, obtained from a slightly enlarged reference chart. -/
theorem projectedGradientFamily_outerBox {D κ p R₀ M F l u z₀ z₁ : ℝ} (hD : 0 < D)
    (hR₀ : 4 ≤ R₀) (hM : 0 ≤ M) (hF : 0 ≤ F)
    {U Ω : Set R3} (hU : IsOpen U) (hUSrc : U ⊆ chartSource D)
    (hURad : ∀ x ∈ U, x 0 ∈ Ioo (1 / 4) 4)
    (hKU : chartBox (Icc (1 / 2) 3) (Icc z₀ z₁) (Icc l u) ⊆ U)
    (hΩ : IsOpen Ω) {B : R3 → ℝ} (hB : ContDiffOn ℝ ∞ B Ω)
    (hSrc : ∀ R ≥ R₀, ∀ x ∈ crossingChart D '' (radialScale R '' U),
      x ∈ Ω ∧ |B x| ≤ M ∧
        |gaugeDrift (fun y : R3 => carrierWeight κ p ‖y‖) B x| ≤ F / ‖x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ R₀,
      (∫ x in crossingChart D '' chartBox (Icc (R / 2) (3 * R)) (Icc z₀ z₁) (Icc l u),
        ∑ i, partialDeriv i B x ^ 2) ≤ C * R ^ 2 := by
  obtain ⟨C, hC, hAux⟩ := projectedGradientFamily_of_carrierSource hD hR₀ hM hF hU hUSrc hURad
    (chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc) hKU hΩ hB hSrc
  refine ⟨C, hC, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h := hAux R hR
  rwa [radialScale_chartBox, image_mul_left_Icc' hR0,
    show R * (1 / 2) = R / 2 by ring, show R * 3 = 3 * R by ring] at h

end MolecularGround.Fractional.ReciprocalCrossing
