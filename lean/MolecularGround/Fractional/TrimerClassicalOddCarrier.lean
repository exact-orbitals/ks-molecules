module

public import MolecularGround.Analysis.LocalSmoothEquation
public import MolecularGround.Analysis.PositiveSolutions
public import MolecularGround.Fractional.TrimerOddRatioConsumer
public import Mathlib.Topology.Order.Lattice

/-! Smooth positive representatives of the Dirichlet weak zero orbital
on an open crossing patch with a smooth representing potential. -/

open Filter MeasureTheory Set Metric Topology
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Local elliptic regularity for a real distributional zero-mode with
smooth potential on the region. -/
theorem exists_classical_real_zeroMode {Ω : Set R3} (hΩ : IsOpen Ω)
    {H v : R3 → ℝ} (hH : MemLp H 2 volume) (hv : ContDiffOn ℝ ∞ v Ω)
    (hL : LocallyIntegrable (fun x => 2 * (v x * H x)) volume)
    (hW : HasWeakLaplacianIn Ω H (fun x => 2 * (v x * H x))) :
    ∃ w : R3 → ℝ, ContDiffOn ℝ ∞ w Ω ∧ (∀ᵐ x, x ∈ Ω → H x = w x) ∧
      ∀ x ∈ Ω, Δ w x = 2 * v x * w x := by
  let P : R3 → ℂ := fun x => Complex.ofReal (2 * v x)
  let U : R3 → ℂ := fun x => Complex.ofReal (H x)
  let L : R3 → ℂ := fun x => Complex.ofReal (2 * (v x * H x))
  have hP : ContDiffOn ℝ ∞ P Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn (hv.const_smul (2 : ℝ))
  have hWeakC : HasWeakLaplacianIn Ω U L := by
    intro η hη hηΩ
    have hi := hη.laplacian.integrable_mul (hH.locallyIntegrable one_le_two)
    have hj := hη.integrable_mul hL
    have he := congrArg Complex.ofRealCLM (hW η hη hηΩ)
    change Complex.ofRealCLM (∫ x, Δ η x * H x) =
      Complex.ofRealCLM (∫ x, η x * (2 * (v x * H x))) at he
    rw [← Complex.ofRealCLM.integral_comp_comm hi,
      ← Complex.ofRealCLM.integral_comp_comm hj] at he
    simpa only [U, L, Complex.ofReal_mul, Complex.real_smul, Complex.ofRealCLM_apply] using he
  have hLocal (x : R3) (hx : x ∈ Ω) :
      ∃ r > 0, ball x r ⊆ Ω ∧ ∃ w : R3 → ℝ, ContDiffOn ℝ ∞ w (ball x r) ∧
        (∀ᵐ y, y ∈ ball x r → H y = w y) ∧ ∀ y ∈ ball x r, Δ w y = 2 * v y * w y := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hΩ x hx
    let s := r / 2
    have hs : 0 < s := by positivity
    have hcl : closedBall x s ⊆ Ω := (closedBall_subset_ball (by dsimp [s]; linarith)).trans hsub
    have hB : ball x s ⊆ Ω := ball_subset_closedBall.trans hcl
    obtain ⟨C, hC⟩ := (isCompact_closedBall x s).exists_bound_of_continuousOn
      (hv.continuousOn.mono hcl)
    have hmem : MemLp (fun x => 2 * (v x * H x)) 2 (volume.restrict (ball x s)) := by
      refine (hH.restrict (ball x s)).of_le_mul (c := 2 * |C|) hL.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hb := (hC y (ball_subset_closedBall hy)).trans (le_abs_self C)
      change ‖2 * (v y * H y)‖ ≤ (2 * |C|) * ‖H y‖
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (norm_nonneg _)
    obtain ⟨w, hw, hwe, hwEq⟩ := exists_classical_local_solution_ball
      (Complex.ofRealCLM.comp_memLp' (hH.restrict (ball x s))) (Complex.ofRealCLM.comp_memLp' hmem)
      (hP.mono hB) (show EqOn L (fun y => P y * U y) (ball x s) from fun y _ => by
        simp only [L, P, U, Complex.ofReal_mul]; ring)
      (show HasWeakLaplacianIn (ball x s) U L from fun η hη hηB => hWeakC η hη (hηB.trans hB))
    let f := Complex.reCLM ∘ w
    refine ⟨s, hs, hB, f, Complex.reCLM.contDiff.comp_contDiffOn hw,
      hwe.mono (fun y hy hys => ?_), fun y hy => ?_⟩
    · exact congrArg Complex.re (hy hys)
    · have hc : ContDiffAt ℝ 2 w y := (hw.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
      change Δ (Complex.reCLM ∘ w) y = _
      rw [hc.laplacian_CLM_comp_left, Function.comp_apply, hwEq y hy]
      simp only [Complex.reCLM_apply, P, f, Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,  mul_zero, add_zero, zero_mul, sub_zero, Function.comp_apply]
  obtain ⟨W, hWs, hWE⟩ := exists_contDiffOn_of_local (f := H) (Ω := Ω) (fun x hx => by
    obtain ⟨s, hs, _, w, hw, hwe, _⟩ := hLocal x hx
    obtain ⟨χ, hχ, hχB, _, V, hV, hxV, hχone⟩ :=
      exists_cutoff_eq_one (Ω := ball x s) isOpen_ball isCompact_singleton (singleton_subset_iff.2 (mem_ball_self hs))
    have hχw : IsTest (fun y => χ y * w y) := by
      refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, hχ.compact.mul_right⟩
      by_cases hy : y ∈ ball x s
      · exact hχ.smooth.contDiffAt.mul (hw.contDiffAt (isOpen_ball.mem_nhds hy))
      · have hz : (fun z => χ z * w z) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hy (hχB h))] with z hz
          simp [image_eq_zero_of_notMem_tsupport hz]
        exact contDiffAt_const.congr_of_eventuallyEq hz
    refine ⟨V, hV, hxV (mem_singleton x), (fun y => χ y * w y), hχw.smooth, hwe.mono fun y hy hyV => ?_⟩
    have hyB : y ∈ ball x s := hχB (subset_tsupport _ (by simp [hχone y hyV]))
    change H y = χ y * w y
    rw [hχone y hyV, one_mul, hy hyB])
  refine ⟨W, hWs, hWE, fun x hx => ?_⟩
  obtain ⟨s, hs, hsub, w, hw, hwe, hwEq⟩ := hLocal x hx
  have he : EqOn W w (ball x s) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball
      (hWs.continuousOn.mono hsub) hw.continuousOn
    apply (ae_restrict_iff' measurableSet_ball).2
    filter_upwards [hwe, hWE] with y hy hy' hys
    exact (hy' (hsub hys)).symm.trans (hy hys)
  have hBallN : ball x s ∈ 𝓝 x := isOpen_ball.mem_nhds (mem_ball_self hs)
  have heN : W =ᶠ[𝓝 x] w := Filter.Eventually.mono hBallN he
  have hp := InnerProductSpace.laplacian_congr_nhds heN
  rw [hp.eq_of_nhds, hwEq x (mem_ball_self hs), he (mem_ball_self hs)]

/-- Essential local positivity of the weak carrier becomes pointwise
positivity of the smooth representative. -/
theorem smooth_zeroMode_pos_of_local_lower {Ω : Set R3} (hΩ : IsOpen Ω)
    {H w : R3 → ℝ} (hw : ContinuousOn w Ω) (he : ∀ᵐ x, x ∈ Ω → H x = w x)
    (hPos : ∀ x ∈ Ω, ∃ R > 0, ∃ m > 0, ∀ᵐ y, y ∈ ball x R → m ≤ H y) :
    ∀ x ∈ Ω, 0 < w x := by
  intro x hx
  obtain ⟨r, hr, m, hm, hLower⟩ := hPos x hx
  let U := Ω ∩ ball x r
  have hU : IsOpen U := hΩ.inter isOpen_ball
  have hEq : EqOn (fun y => max (w y) m) w U := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU
      ((hw.mono inter_subset_left).sup continuousOn_const) (hw.mono inter_subset_left)
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [he, hLower] with y hy hl hyU
    exact max_eq_left (by rw [← hy hyU.1]; exact hl hyU.2)
  have hh := hEq (show x ∈ U from ⟨hx, mem_ball_self hr⟩)
  exact hm.trans_le (le_max_right (w x) m |>.trans_eq hh)

end MolecularGround.Fractional.ReciprocalCrossing
