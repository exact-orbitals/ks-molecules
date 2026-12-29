module

public import MolecularGround.Fractional.TrimerTaggedKatoPointwise
public import MolecularGround.Fractional.TrimerCarrierMaximum
public import MolecularGround.Analysis.Smoothing

/-! A weak maximum principle for the continuous length of a tagged-vector error. -/

open Filter MeasureTheory Set Topology Metric ContinuousLinearMap
open scoped ContDiff Laplacian Convolution

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem strict_weakLap_no_boundary_gap {f : R3 → ℝ} (hf : Continuous f)
    {z : R3} {r R e c : ℝ} (hr : 0 < r) (hrR : r < R) (he : 0 < e) (hc : 0 < c)
    (hb : ∀ y ∈ sphere z r, f y ≤ f z - e)
    (hw : ∀ {η : R3 → ℝ}, IsTest η → (∀ y, 0 ≤ η y) → tsupport η ⊆ ball z R →
      c * (∫ y, η y) ≤ ∫ y, Δ η y * f y) : False := by
  have hUC := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall z R).uniformContinuousOn_of_continuous hf.continuousOn)
  obtain ⟨δ, hδ, hclose⟩ := hUC (e/3) (by positivity)
  let s := min δ (R-r)
  have hs : 0 < s := lt_min hδ (sub_pos.mpr hrR)
  let b : ContDiffBump (0 : R3) := ⟨s/2, s, by positivity, half_lt_self hs⟩
  let η := b.normed (volume : Measure R3)
  let F := η ⋆[lsmul ℝ ℝ, volume] f
  have hTest : IsTest η := ⟨b.contDiff_normed,b.hasCompactSupport_normed⟩
  have hF : ContDiff ℝ ∞ F := contDiff_convolution hTest hf.locallyIntegrable
  have hδ' : s ≤ δ := min_le_left _ _
  have hs' : s ≤ R-r := min_le_right _ _
  have hnear (y) (hy : y ∈ closedBall z r) : dist (F y) (f y) ≤ e/3 := by
    refine b.dist_normed_convolution_le hf.aestronglyMeasurable fun w hw' => ?_
    have hy' : y ∈ closedBall z R :=
      mem_closedBall.mpr ((mem_closedBall.mp hy).trans hrR.le)
    have hwδ : dist w y < s := mem_ball.mp hw'
    have hwR : w ∈ closedBall z R := by
      have htri := dist_triangle w y z
      have hyd := mem_closedBall.mp hy
      exact mem_closedBall.mpr (by linarith)
    exact (hclose w hwR y hy' (hwδ.trans_le hδ')).le
  have hLap (y) (hy : y ∈ ball z r) : c ≤ Δ F y := by
    let θ := fun w => η (y-w)
    have hθ : IsTest θ := isTest_reflect hTest y
    have hθs : tsupport θ ⊆ ball z R := by
      refine (closure_minimal (t := closedBall y s) ?_ isClosed_closedBall).trans ?_
      · intro w hw'
        have h := show y-w ∈ Function.support η from hw'
        rw [show Function.support η = ball 0 s from b.support_normed_eq] at h
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        exact (mem_ball_zero_iff.mp h).le
      · intro w hw'
        have hwd := mem_closedBall.mp hw'
        have hyd := mem_ball.mp hy
        have htri := dist_triangle w y z
        exact mem_ball.mpr (by linarith)
    have hθI : ∫ w, θ w = 1 := by
      rw [show θ = fun w => η (y-w) from rfl, integral_sub_left_eq_self, b.integral_normed]
    let m := ∫ w, Δ θ w * f w
    have hm : c ≤ m := by
      simpa only [hθI, mul_one] using hw hθ (fun w => b.nonneg_normed (y-w)) hθs
    have hmEq : ∫ w, θ w * m = m := by
      rw [integral_mul_const, hθI, one_mul]
    have hConv := laplacian_convolution_of_weak_at hTest hf.locallyIntegrable
      (l := fun _ => m) y (show ∫ w, Δ θ w * f w = ∫ w, θ w * m from hmEq.symm)
    change Δ F y = _ at hConv
    rw [convolution_eq_swap] at hConv
    change Δ F y = ∫ w, θ w * m at hConv
    exact hm.trans_eq ((hConv.trans hmEq).symm)
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z,mem_closedBall_self hr.le⟩ hF.continuous.continuousOn
  have hyInt : y ∈ ball z r := by
    by_contra hyn
    have hySphere := mem_sphere.mpr ((mem_closedBall.mp hy).antisymm (not_lt.mp hyn))
    have hyD := abs_le.mp (by simpa only [Real.dist_eq] using hnear y hy)
    have hzD := abs_le.mp (by simpa only [Real.dist_eq] using hnear z (mem_closedBall_self hr.le))
    have hk : F z ≤ F y := hmax (mem_closedBall_self hr.le)
    exact (by linarith [hb y hySphere,hyD.2,hzD.1] : False)
  have hN : closedBall z r ∈ 𝓝 y :=
    mem_of_superset (isOpen_ball.mem_nhds hyInt) ball_subset_closedBall
  have hn := gaugeDrift_nonpos_at_localMax (w := fun _ => 1)
    (hF.contDiffAt.of_le (by simp)) (hmax.isLocalMax hN)
  have hΔ : Δ F y ≤ 0 := by simpa [gaugeDrift,partialDeriv] using hn
  exact hc.not_ge ((hLap y hyInt).trans hΔ)

private theorem norm_sub_sq_laplacian (z y : R3) :
    Δ (fun x : R3 => ‖x-z‖ ^ 2) y = 6 := by
  have hu : ContDiff ℝ ∞ (fun x : R3 => x-z) := contDiff_id.sub contDiff_const
  have hd (i : Fin 3) :
      partialDeriv i (fun x : R3 => x-z) = fun _ => EuclideanSpace.single i (1 : ℝ) := by
    funext x
    unfold partialDeriv
    have h := (hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) z x)
    change HasFDerivAt (fun y => y-z) _ x at h
    rw [h.fderiv]
    simp
  have hL : Δ (fun x : R3 => x-z) y = 0 := by
    rw [laplacian_eq_sum_partialDeriv hu]
    simp [hd, partialDeriv]
  rw [taggedNorm_sq_laplacian hu y, hL]
  have hn (i : Fin 3) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.norm_eq_one i
  norm_num [hd, hn, Finset.sum_const]

/-- A strictly positive distributional Laplacian near a point rules out a
local maximum of a continuous function. -/
theorem weakLap_not_localMax {f : R3 → ℝ} (hf : Continuous f)
    {z : R3} {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hw : ∀ {η : R3 → ℝ}, IsTest η → (∀ y, 0 ≤ η y) → tsupport η ⊆ ball z R →
      c * (∫ y, η y) ≤ ∫ y, Δ η y * f y) : ¬ IsLocalMax f z := by
  intro hm
  have hN : {x | f x ≤ f z} ∈ 𝓝 z := hm
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.mem_nhds_iff.mp hN
  let r := min r₀ R / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hR)
  have hrr₀ : r < r₀ := (half_lt_self (lt_min hr₀ hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hr₀ hR)).trans_le (min_le_right _ _)
  let a := c / 12
  let q := fun x : R3 => a * ‖x-z‖ ^ 2
  have hq₀ : ContDiff ℝ ∞ (fun x : R3 => ‖x-z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul hq₀
  have hqΔ (x) : Δ q x = c / 2 := by
    change Δ (a • (fun x : R3 => ‖x-z‖ ^ 2)) x = c / 2
    rw [InnerProductSpace.laplacian_smul a (hq₀.contDiffAt.of_le (by simp)), norm_sub_sq_laplacian]
    simp [a]
    ring
  let F := f - q
  have hF : Continuous F := hf.sub hq.continuous
  have he : 0 < a * r ^ 2 := mul_pos (div_pos hc (by norm_num)) (sq_pos_of_pos hr)
  refine strict_weakLap_no_boundary_gap hF (z := z) hr hrR he (half_pos hc) ?_ ?_
  · intro y hy
    have hdist := mem_sphere.mp hy
    have hfy : f y ≤ f z := hBall (mem_ball.mpr (hdist.trans_lt hrr₀))
    have hnorm : ‖y-z‖ = r := by simpa only [dist_eq_norm] using hdist
    change f y - a * ‖y-z‖ ^ 2 ≤ f z - a * ‖z-z‖ ^ 2 - a*r^2
    simpa [hnorm] using sub_le_sub_right hfy (a * r ^ 2)
  · intro η hη hη0 hS
    have hfI : Integrable fun y => Δ η y * f y :=
      hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hη.laplacian.smooth.continuous hη.laplacian.compact
    obtain ⟨-, hqIBP⟩ := real_laplacian_pair_on isOpen_univ hq.contDiffOn hη (subset_univ _)
    have hqI' : Integrable fun y => Δ η y * q y :=
      hq.continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hη.laplacian.smooth.continuous hη.laplacian.compact
    have hqIBP' : ∫ y, Δ η y * q y = (c/2) * ∫ y, η y := by
      simpa only [hqΔ, integral_const_mul] using hqIBP
    simp only [F, Pi.sub_apply, mul_sub, integral_sub hfI hqI', hqIBP']
    have h := hw hη hη0 hS
    nlinarith only [h]


/-- Maximum comparison on a compact region whose interior contains every
point where the two continuous functions could violate the boundary bound. -/
theorem weakPotential_compare_compact {K Ω : Set R3} {f V : R3 → ℝ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hf : Continuous f) (hV : ContinuousOn V Ω) (hVpos : ∀ x ∈ Ω, 0 < V x)
    (hBoundary : ∀ x ∈ K, x ∉ Ω → f x ≤ 0)
    (hWeak : ∀ {η : R3 → ℝ}, IsTest η → (∀ x, 0 ≤ η x) → tsupport η ⊆ Ω →
      (∫ x, η x * (V x * f x)) ≤ ∫ x, Δ η x * f x) : ∀ x ∈ K, f x ≤ 0 := by
  intro x hx
  by_contra! hPos
  obtain ⟨y, hy, hM⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hf.continuousOn
  have hyPos : 0 < f y := hPos.trans_le (hM hx)
  have hyΩ : y ∈ Ω := by
    by_contra h
    exact hyPos.not_ge (hBoundary y hy h)
  have hN : Ω ∈ 𝓝 y := hΩ.mem_nhds hyΩ
  have hC : ContinuousAt (fun z => V z * f z) y :=
    ((hV.continuousWithinAt hyΩ).continuousAt hN).mul hf.continuousAt
  let c := V y * f y / 2
  have hc : 0 < c := half_pos (mul_pos (hVpos y hyΩ) hyPos)
  have hlt : c < V y * f y := half_lt_self (mul_pos (hVpos y hyΩ) hyPos)
  have hN' : {z | c < V z * f z} ∈ 𝓝 y := hC (Ioi_mem_nhds hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hN hN')
  have hLoc : IsLocalMax f y := hM.isLocalMax (mem_of_superset hN hΩK)
  refine weakLap_not_localMax hf (z := y) hr hc (fun {η} hη hη0 hηB => ?_) hLoc
  have hηΩ : tsupport η ⊆ Ω := fun z hz => (hball (hηB hz)).1
  refine le_trans ?_ (hWeak hη hη0 hηΩ)
  rw [← integral_const_mul]
  have hI : Integrable fun z => η z * (V z * f z) :=
    (LocallyMemLp.of_continuousOn (p := 1) (hV.mul hf.continuousOn)).integrable_smul
      le_rfl hη.smooth.continuous hη.compact hηΩ
  refine integral_mono
    ((hη.smooth.continuous.integrable_of_hasCompactSupport hη.compact).const_mul c) hI fun z => ?_
  by_cases hz : η z = 0
  · simp [hz]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left ((hball (hηB (subset_tsupport _ hz))).2.le) (hη0 z)

end MolecularGround.Fractional.ReciprocalCrossing
