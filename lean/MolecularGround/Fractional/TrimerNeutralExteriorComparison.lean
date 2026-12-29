module

public import MolecularGround.Fractional.TrimerNeutralNormKato
public import MolecularGround.Fractional.TrimerCarrierMaximum
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Exterior comparison uses smoothness only where the norm is positive. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem pointwise_of_weak_laplacian_lower {Ω : Set R3} (hΩ : IsOpen Ω)
    {u V : R3 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hV : ContinuousOn V Ω)
    (hWeak : ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ Ω → (∀ x, 0 ≤ η x) →
      (∫ y, 2 * V y * u y * η y) ≤ ∫ y, Δ η y * u y) :
    ∀ x ∈ Ω, 2 * V x * u x ≤ Δ u x := by
  have hL : ContinuousOn (Δ u) Ω := by
    exact (continuousOn_finsetSum (s := Finset.univ) fun (i : Fin 3) _ =>
      (contDiffOn_partialDeriv hΩ (contDiffOn_partialDeriv hΩ hu i) i).continuousOn).congr
      (fun y hy => real_laplacian_sum_on hΩ hu hy)
  let f := fun y => 2 * V y * u y - Δ u y
  have hf : ContinuousOn f Ω :=
    ((continuousOn_const.mul hV).mul hu.continuousOn).sub hL
  intro x hx
  by_contra! hFailure
  let U := Ω ∩ {y | 0 < f y}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (hΩ.mem_nhds hy.1)
      ((hf.continuousAt (hΩ.mem_nhds hy.1)).preimage_mem_nhds (Ioi_mem_nhds hy.2))
  have hxU : x ∈ U := ⟨hx, sub_pos.mpr hFailure⟩
  obtain ⟨η, hη, hηU, hη₀, W, _, hxW, hOne⟩ :=
    exists_cutoff_eq_one hU (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hxU)
  have hηΩ : tsupport η ⊆ Ω := hηU.trans inter_subset_left
  have hη₀' : ∀ y, 0 ≤ η y := fun y => (hη₀ y).1
  have hLeft : Integrable (fun y => 2 * V y * u y * η y) := by
    have H : ContinuousOn (fun y => 2 * V y * u y) Ω :=
      (continuousOn_const.mul hV).mul hu.continuousOn
    exact ((LocallyMemLp.of_continuousOn (p := 1) H).integrable_smul le_rfl
      hη.smooth.continuous hη.compact hηΩ).congr
      (ae_of_all _ fun y => by
        change η y * (2 * V y * u y) = _
        exact mul_comm _ _)
  obtain ⟨hRight, hPair⟩ := real_laplacian_pair_on hΩ hu hη hηΩ
  have hInt : Integrable (fun y => f y * η y) := by
    simpa only [f, sub_mul, Pi.sub_def] using hLeft.sub hRight
  have hNonneg (y : R3) : 0 ≤ f y * η y := by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hηU (subset_tsupport _ hy)).2.le (hη₀' y)
  have hPos : 0 < ∫ y, f y * η y := by
    apply (integral_pos_iff_support_of_nonneg hNonneg hInt).2
    apply Measure.measure_pos_of_mem_nhds volume (x := x)
    have hcont := (hf.mul hη.smooth.continuous.continuousOn).continuousAt (hΩ.mem_nhds hx)
    have hxη : η x = 1 := hOne x (hxW rfl)
    have hfx : 0 < f x * η x := by rw [hxη, mul_one]; exact hxU.2
    exact mem_of_superset (hcont.preimage_mem_nhds (Ioi_mem_nhds hfx)) fun _ hy => ne_of_gt hy
  have h := hWeak η hη hηΩ hη₀'
  rw [hPair] at h
  have hSub : (∫ y, f y * η y) =
      (∫ y, 2 * V y * u y * η y) - (∫ y, Δ u y * η y) := by
    simpa only [f, sub_mul] using integral_sub hLeft hRight
  linarith only [h, hPos, hSub]

/-- Comparison with a nonnegative scalar supersolution, using one finite sphere.
Only the open positive set of the continuous subsolution needs to be smooth. -/
theorem neutralNorm_exterior_compare {R : ℝ} {u V b : R3 → ℝ}
    (hu : Continuous u)
    (huS : ContDiffOn ℝ ∞ u ({x | R < ‖x‖} ∩ {x | 0 < u x}))
    (hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε)
    (hV : ContinuousOn V {x | R < ‖x‖}) (hV₀ : ∀ x, R < ‖x‖ → 0 < V x)
    (hWeak : ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {x | R < ‖x‖} →
      (∀ x, 0 ≤ η x) →
      (∫ y, 2 * V y * u y * η y) ≤ ∫ y, Δ η y * u y)
    (hb : ContinuousOn b {x | R ≤ ‖x‖}) (hbS : ContDiffOn ℝ ∞ b {x | R < ‖x‖})
    (hb₀ : ∀ x, R ≤ ‖x‖ → 0 ≤ b x)
    (hbΔ : ∀ x, R < ‖x‖ → Δ b x ≤ 2 * V x * b x)
    (hSphere : ∀ x, ‖x‖ = R → u x ≤ b x) :
    ∀ x, R ≤ ‖x‖ → u x ≤ b x := by
  let Ω : Set R3 := {x | R < ‖x‖}
  let U : Set R3 := Ω ∩ {x | 0 < u x}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hU : IsOpen U := hΩ.inter (isOpen_lt continuous_const hu)
  have hP := pointwise_of_weak_laplacian_lower hU huS (hV.mono inter_subset_left)
    (fun η hη hs h₀ => hWeak η hη (hs.trans inter_subset_left) h₀)
  intro x hx
  by_contra! hxPos
  let ε := (u x - b x) / 2
  obtain ⟨S, hS⟩ := hDecay ε (by dsimp [ε]; linarith)
  let L := max S (‖x‖ + 1)
  let K := {y : R3 | R ≤ ‖y‖} ∩ Metric.closedBall 0 L
  have hK : IsCompact K := (isCompact_closedBall (0 : R3) L).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hxK : x ∈ K := ⟨hx, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by linarith : ‖x‖ ≤ ‖x‖ + 1).trans (le_max_right _ _)⟩
  let f := fun y => u y - b y
  have hC : ContinuousOn f K := hu.continuousOn.sub (hb.mono inter_subset_left)
  obtain ⟨y, hyK, hMax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hC
  have hyF : f x ≤ f y := hMax hxK
  have hyPos : 0 < f y := lt_of_lt_of_le (sub_pos.mpr hxPos) hyF
  have hyR : R < ‖y‖ := by
    refine lt_of_le_of_ne hyK.1 fun he => ?_
    exact hyPos.not_ge (sub_nonpos.mpr (hSphere y he.symm))
  have hyL : ‖y‖ < L := by
    have h := hyK.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    refine lt_of_le_of_ne h fun he => ?_
    have hUy := hS y (he ▸ le_max_left S (‖x‖ + 1))
    have hBy := hb₀ y hyR.le
    dsimp [f, ε] at *
    linarith only [hUy, hBy, hyF, hxPos]
  have hyU : y ∈ U := ⟨hyR, lt_of_le_of_lt (hb₀ y hyR.le) (sub_pos.mp hyPos)⟩
  have hyN : K ∈ 𝓝 y := by
    suffices H : Ω ∩ Metric.ball 0 L ⊆ K from mem_of_superset
      ((hΩ.inter Metric.isOpen_ball).mem_nhds ⟨hyR, by
        simpa only [Metric.mem_ball, dist_zero_right] using hyL⟩) H
    intro z hz
    exact ⟨(show R < ‖z‖ from hz.1).le, Metric.ball_subset_closedBall hz.2⟩
  have hu₂ := (huS.contDiffAt (hU.mem_nhds hyU)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hb₂ := (hbS.contDiffAt (hΩ.mem_nhds hyR)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hΔ : Δ f y ≤ 0 := by
    have H := gaugeDrift_nonpos_at_localMax (w := fun _ => (1 : ℝ))
      (hu₂.sub hb₂) (hMax.isLocalMax hyN)
    simpa [gaugeDrift, partialDeriv] using H
  have hDiff : Δ f y = Δ u y - Δ b y := ContDiffAt.laplacian_sub hu₂ hb₂
  have hLower := hP y hyU
  have hUpper := hbΔ y hyR
  have hV' : 0 < V y := hV₀ y hyR
  have hProd : 0 < 2 * V y * f y := by positivity
  dsimp only [f] at hProd
  linarith only [hΔ, hDiff, hLower, hUpper, hProd]

end MolecularGround.Fractional.ReciprocalCrossing
