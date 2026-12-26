module

public import MolecularGround.Analysis.ContinuumPositiveBound
public import MolecularGround.Analysis.ContinuumSheetPhysicalAgreement

/-!
# The resolvent continues across the positive axis

`g` vanishes outside a ball and `f` decays exponentially. The pairing `∫ f (h - E)⁻¹ g` continues
from the upper half-plane across each positive energy `b`. On a ball of `x` the continuation is the
solution on a contour that is real there and ends with a small angle. The angle is so small that the
growth of the continued solution is weaker than the decay of `f`, so the pairings over the balls
converge, uniformly in the energy.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- The pairing `∫ f (h - E)⁻¹ g` continues from the upper half-plane across the positive energy
`b`, if `g` vanishes outside a ball and `exp (κ |x|) f` is square integrable. -/
theorem Molecule.exists_continuation_resolvent (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ)
    (hCpot : 0 ≤ Cpot)
    (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v, ‖W v‖ ^ 2 ≤ Cpot * ∑ i : Fin 3, ‖continuumPhysicalH1Jet (some i) v‖ ^ 2)
    {R : ℝ} (hR : 0 < R) (hN : ∀ i, Real.exp (1 / 4) * (4 * ‖mol.position i‖ + 1) ≤ R)
    (g f : ContinuumL2) (hg : ∀ᵐ x : R3, R < ‖x‖ → g x = 0) {κ : ℝ} (hκ : 0 < κ)
    (hf : MemLp (fun x : R3 => Real.exp (κ * ‖x‖) • f x) 2 volume) {b : ℝ} (hb : 0 < b) :
    ∃ r > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball (b : ℂ) r) ∧
      ∀ E ∈ ball (b : ℂ) r, 0 < E.im → Ψ E =
        continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W E) g f := by
  have hQ (i) : 4 * ‖mol.position i‖ + 1 ≤ R :=
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.2 (by norm_num))).trans (hN i)
  -- The final angle `α`, and the contour that is regular at `b`.
  obtain ⟨K, C, hK, hC, hout⟩ := mol.exists_norm_solution_le
  obtain ⟨α₂, hα₂, M, hM, hgrow⟩ :=
    exists_lens_growth_le hC (by positivity : 0 < 2 + √(2 * b)) hκ
  obtain ⟨α₁, hα₁, hα₁1, hprof⟩ :=
    mol.exists_profile_isUnit hLC hn W Cpot hCpot hW hWkin hR hN hQ hb
  obtain ⟨p, hpa, hp, hpu⟩ := hprof (min α₁ α₂) (lt_min hα₁ hα₂) (min_le_left _ _)
  have hp0 : 0 < p.a := hpa ▸ lt_min hα₁ hα₂
  have hp1 : p.a ≤ 1 := hpa ▸ (min_le_left _ _).trans hα₁1
  have hp2 : p.a ≤ α₂ := hpa ▸ min_le_right _ _
  -- Contours that are real up to the radius `L n`.
  let L (n : ℕ) : ℝ := K * (2 * R + 1) + n
  have hRL (n : ℕ) : R ≤ L n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [L]
    nlinarith
  choose q hqa hqL using fun n => continuumSheetProfile_fixed R (L n) p.a hR (hRL n) p.ha p.haπ
  have hvalid (n : ℕ) {z : ℂ} (hz : p.valid mol W hR hQ z) : (q n).valid mol W hR hQ z :=
    (p.compare_log_ball (q n) mol hLC W Cpot hCpot hW hWkin hR hN g hg z R
      (fun r hr => (p.left r hr.le).trans ((q n).left r hr.le).symm) hz
      (by rw [hqa]; exact hz.1) (by rw [hqa]; exact hz.2.1)).1
  let V (n : ℕ) := continuumSheetBallValue (fun _ : Unit => q n) mol W hR hQ g (L n)
  have hVa (n : ℕ) : AnalyticOnNhd ℂ (V n) {z | p.valid mol W hR hQ z} :=
    (continuumSheetBallValue_analytic _ mol hLC W Cpot hCpot hW hWkin hR hN g hg (L n)
      fun _ r hr => hqL n r hr.le).mono fun z hz => ⟨(), hvalid n hz⟩
  have hVn (n m : ℕ) (hnm : n ≤ m) {z : ℂ} (hz : p.valid mol W hR hQ z) :
      continuumBallMultiplier (L n) (V m z) = V n z :=
    continuumSheetBallValue_nested _ _ mol hLC W Cpot hCpot hW hWkin hR hN g hg (L n) (L m)
      (by simpa [L] using hnm) (fun _ r hr => hqL n r hr.le) (fun _ r hr => hqL m r hr.le) z
      ⟨(), hvalid n hz⟩ ⟨(), hvalid m hz⟩
  -- A ball about `log b` on which all bounds hold.
  have hexp : Complex.exp (Real.log b) = b := by
    rw [← Complex.ofReal_exp, Real.exp_log hb]
  have hz₀ : p.valid mol W hR hQ (Real.log b) := by
    refine ⟨by simpa using hp0, ?_, by rwa [hexp]⟩
    simp only [Complex.ofReal_im, add_zero]
    linarith [Real.pi_gt_three]
  have hU := p.valid_open mol W hR hQ
  have hu : ContinuousAt (fun z => p.solution mol W hR hQ g (Complex.exp z)) (Real.log b) :=
    ((p.solution_analytic mol W hR hQ g _ hz₀.2.2).continuousAt).comp
      Complex.continuous_exp.continuousAt
  have he : ContinuousAt (fun z : ℂ => Real.exp z.re) (Real.log b) := by fun_prop
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hU.eventually_mem hz₀).and
    ((hu.norm.eventually_lt continuousAt_const (lt_add_one _)).and
    (((hVa 0 _ hz₀).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).and
    (he.eventually_lt (continuousAt_const (y := 2 * b))
      (by simp only [Complex.ofReal_re, Real.exp_log hb]; linarith)))))
  set N₀ := ‖p.solution mol W hR hQ g (Complex.exp (Real.log b))‖ + 1
  set N₁ := ‖V 0 (Real.log b)‖ + 1
  have hN₀ : 0 ≤ N₀ := by positivity
  -- The limit of the pairings over the balls.
  have hOuter (n : ℕ) (z : ℂ) (hz : z ∈ ball (Real.log b : ℂ) ρ) : ∀ᵐ x : R3,
      L 0 ≤ ‖x‖ → ‖V n z x‖ ≤ M * N₀ * Real.exp (κ * ‖x‖ / 2) := by
    obtain ⟨hzU, hz1, -, hz3⟩ := hball z hz
    have hVz : V n z = continuumBallMultiplier (L n)
        ((q n).solution mol W hR hQ g (Complex.exp z)) :=
      continuumSheetBallValue_eq _ mol hLC W Cpot hCpot hW hWkin hR hN g hg (L n)
        (fun _ r hr => hqL n r hr.le) z () (hvalid n hzU)
    rw [hVz]
    filter_upwards [continuumBallMultiplier_value_ae (L n) _, hout hLC W Cpot hCpot hW hWkin hR hN
      hQ p (q n) (fun r hr => (hp r hr).trans hpa.symm) (hqa n) (L n) (fun r hr => hqL n r hr.le)
      g hg z hzU] with x hx hxb hxL
    rw [hx]
    split_ifs with h
    · refine (hxb (by simpa [L] using hxL) h).trans ?_
      refine (mul_le_mul (hgrow p.a (2 + √(Real.exp z.re)) ‖x‖ p.ha hp2 (by positivity)
        (by gcongr) (norm_nonneg _)) hz1.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [norm_zero]
      positivity
  obtain ⟨A, -, hA, hlim, -⟩ := continuumSheetScalar_analytic_limit V (ball (Real.log b : ℂ) ρ)
    {z | p.valid mol W hR hQ z} hU (fun z hz => (hball z hz).1) _ isOpen_ball Subset.rfl L
    (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop) f κ (M * N₀) N₁ (L 0) hκ
    (by positivity) hf hVa (fun n m hnm z hz => hVn n m hnm (hball z hz).1) hOuter
    (fun n z hz => by
      rw [hVn 0 n n.zero_le (hball z hz).1]
      exact (hball z hz).2.2.1.le)
  -- Above the axis the limit is the resolvent.
  have hAe (z : ℂ) (hz : z ∈ ball (Real.log b : ℂ) ρ) (h0 : 0 < z.im) (hπ : z.im < Real.pi) :
      A z = continuumMatrixResolvent
        (continuumRealCoulombForm continuumPhysicalH1Jet W (Complex.exp z)) g f := by
    refine tendsto_nhds_unique (hlim.tendsto_at hz) ?_
    rw [continuumMatrixResolvent_solution]
    refine (continuumMatrix_ball_trunc_tendsto f _ L
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)).congr fun n => ?_
    rw [← continuumSheetBallValue_real_form (fun _ : Unit => q n) mol hLC W Cpot hCpot hW hWkin hR
      hN g hg (L n) (fun _ r hr => hqL n r hr.le) z h0 hπ ⟨(), hvalid n (hball z hz).1⟩]
  -- Back to the energy.
  have hb' : (b : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.2 hb
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1
    ((Complex.isOpen_slitPlane.eventually_mem hb').and
      ((continuousAt_clog hb').eventually_mem (by
        rw [← Complex.ofReal_log hb.le]
        exact ball_mem_nhds _ hρ)))
  refine ⟨r, hr, fun E => A (Complex.log E), fun E hE => ?_, fun E hE hEi => ?_⟩
  · exact ((hA.differentiableAt (isOpen_ball.mem_nhds (hrb E hE).2)).comp E
      (Complex.differentiableAt_log (hrb E hE).1)).differentiableWithinAt
  · have hReduced : E ≠ 0 := fun h => by simp [h] at hEi
    have harg : 0 < E.arg := (Complex.arg_nonneg_iff.2 hEi.le).lt_of_ne fun h =>
      hEi.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have hlog := hAe _ (hrb E hE).2 (by rwa [Complex.log_im])
      (by rw [Complex.log_im]; exact Complex.arg_lt_pi_iff.2 (Or.inr hEi.ne'))
    rwa [Complex.exp_log hReduced] at hlog

end MolecularGround
