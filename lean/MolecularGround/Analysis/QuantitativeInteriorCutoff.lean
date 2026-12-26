module

public import MolecularGround.Analysis.LocalElliptic

/-!
# Quantitative radial cutoffs

A smooth cutoff which is one on the inner ball and zero before the outer radius has
first-derivative bound inversely proportional to the radial gap. The constant depends
only on the dimension.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- The derivative of a fixed smooth transition is bounded on the whole real line. -/
lemma smoothTransition_deriv_bound : ∃ M ≥ 0, ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_
    intro x hx
    by_cases hx' : x < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hx'] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq]
      simp
    · have hx1 : 1 < x := by
        by_contra h
        exact hx ⟨le_of_not_gt hx',le_of_not_gt h⟩
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq]
      simp
  have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous (hCD.continuous_deriv (by simp))
  exact ⟨max M 0,le_max_right _ _,fun t => (hM t).trans (le_max_left _ _)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cutoff with controlled gradient on two concentric real balls. -/
theorem exists_quantitative_ball_cutoff :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : EuclideanSpace ℝ ι) (r R : ℝ), 0 ≤ r → r < R →
      ∃ a : EuclideanSpace ℝ ι → ℝ, IsTest a ∧ tsupport a ⊆ ball z R ∧
        (∀ y, |a y| ≤ 1) ∧ (∀ y ∈ closedBall z r, a y = 1) ∧
        ∀ y, ∑ i, partialDeriv i a y ^ 2 ≤ (K/(R-r))^2 := by
  obtain ⟨M,hM,hMb⟩ := smoothTransition_deriv_bound
  refine ⟨4*M*√(Fintype.card ι : ℝ),by positivity,fun z r R hr hR => ?_⟩
  let T := (r+R)/2
  have hTr : r < T := by dsimp [T]; linarith
  have hTR : T < R := by dsimp [T]; linarith
  have hT0 : 0 < T := hr.trans_lt hTr
  let D := T^2-r^2
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (T-r),mul_nonneg hr (sub_nonneg.2 hTr.le)]
  let q := fun y : EuclideanSpace ℝ ι => (‖y-z‖^2-r^2)/D
  let a := fun y : EuclideanSpace ℝ ι => 1-Real.smoothTransition (q y)
  have hq : ContDiff ℝ ∞ q := by
    unfold q
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const |>.div_const _
  have ha : ContDiff ℝ ∞ a :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp hq)
  have ha0 : ∀ y, 0 ≤ a y := fun y => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have ha1 : ∀ y, a y ≤ 1 := fun y => sub_le_self _ (Real.smoothTransition.nonneg _)
  have hzero (y : EuclideanSpace ℝ ι) (hy : y ∉ closedBall z T) : a y = 0 := by
    have hy' : T < ‖y-z‖ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    have hq1 : 1 ≤ q y := by
      dsimp [q,D]
      rw [le_div_iff₀ hD,one_mul]
      nlinarith [sq_nonneg (‖y-z‖-T),mul_nonneg hT0.le (sub_nonneg.2 hy'.le)]
    simp [a,Real.smoothTransition.one_of_one_le hq1]
  have hts : tsupport a ⊆ closedBall z T := closure_minimal
    (fun y hy => by by_contra hy'; exact hy (hzero y hy')) isClosed_closedBall
  refine ⟨a,⟨ha,(isCompact_closedBall z T).of_isClosed_subset (isClosed_tsupport a) hts⟩,
    hts.trans (fun y hy => (mem_closedBall.1 hy).trans_lt hTR),
    fun y => by rw [abs_of_nonneg (ha0 y)]; exact ha1 y,?_ ,?_⟩
  · intro y hy
    have hy' : ‖y-z‖ ≤ r := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    have hq0 : q y ≤ 0 := by
      dsimp [q]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2
        (pow_le_pow_left₀ (norm_nonneg _) hy' 2)) hD.le
    simp [a,Real.smoothTransition.zero_of_nonpos hq0]
  · intro y
    have hD' : D ≥ T*(R-r)/2 := by
      dsimp [D,T]
      nlinarith [mul_nonneg hr (sub_nonneg.2 hR.le)]
    have hder (i : ι) : |partialDeriv i a y| ≤ 4*M/(R-r) := by
      by_cases hy : y ∈ closedBall z T
      · have hy' : ‖y-z‖ ≤ T := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
        have he : HasFDerivAt (fun y : EuclideanSpace ℝ ι => ‖y-z‖^2)
            ((2:ℝ) • innerSL ℝ (y-z)) y := by
          have hh := (hasStrictFDerivAt_norm_sq (y-z)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).sub_const z)
          refine hh.congr_fderiv ?_
          ext x
          simp [two_smul]
        have hqd : HasFDerivAt q ((D⁻¹*2) • innerSL ℝ (y-z)) y := by
          have hh := (he.sub_const (r^2)).const_smul D⁻¹
          have heq : q = fun x => D⁻¹ • (‖x-z‖^2-r^2) := by
            funext x
            simp [q,div_eq_mul_inv,smul_eq_mul,mul_comm]
          rw [heq]
          change HasFDerivAt (fun x => D⁻¹ • (‖x-z‖^2-r^2))
            (D⁻¹ • (2:ℝ) • innerSL ℝ (y-z)) y at hh
          rw [smul_smul] at hh
          exact hh
        have hCD : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
        have had := (hasFDerivAt_const (1:ℝ) y).sub
          ((hCD.differentiable (by simp) (q y)).hasDerivAt.comp_hasFDerivAt y hqd)
        change HasFDerivAt a _ y at had
        have hcoord : ⟪y-z,EuclideanSpace.single i 1⟫_ℝ = (y-z) i := by simp [EuclideanSpace.inner_single_right]
        have hformula : partialDeriv i a y = -(deriv Real.smoothTransition (q y) * (D⁻¹*2) * (y-z) i) := by
          rw [partialDeriv,had.fderiv]
          simp [EuclideanSpace.inner_single_right]
          ring
        rw [hformula,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤D⁻¹*2)]
        have hcoord' : |(y-z) i| ≤ T := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (y-z) i).trans hy'
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (hMb _) (by positivity)) hcoord'
          (abs_nonneg _) (by positivity)).trans ?_
        have hgap : 0 < R-r := sub_pos.2 hR
        rw [show M * (D⁻¹*2) * T = (2*M*T)/D by ring,div_le_div_iff₀ hD hgap]
        nlinarith [mul_le_mul_of_nonneg_left hD' (show 0 ≤ 4*M by positivity)]
      · have hz : partialDeriv i a y = 0 := partialDeriv_eq_zero_of_notMem isClosed_closedBall hzero i y hy
        rw [hz,abs_zero]
        positivity
    calc
      _ ≤ ∑ _i : ι, (4*M/(R-r))^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (partialDeriv i a y)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hder i) 2
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        simp only [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card ι:ℝ))]
        ring

end MolecularGround
