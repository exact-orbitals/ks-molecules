module

public import MolecularGround.Analysis.ContinuumPotentialMultiplier
public import MolecularGround.Analysis.ReducedOperator

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround
def continuumBallIndicator (R : ℝ) (x : R3) : ℂ := by
  classical
  exact if x∈ball 0 R then 1 else 0

theorem continuumBallIndicator_measurable (R : ℝ) : Measurable (continuumBallIndicator R) :=
  measurable_const.ite measurableSet_ball measurable_const

theorem continuumBallIndicator_bound (R : ℝ) (x : R3) : ‖continuumBallIndicator R x‖≤1 := by
  unfold continuumBallIndicator
  split <;> simp

def continuumBallMultiplier (R : ℝ) : ContinuumL2 →L[ℂ] ContinuumL2 :=
  continuumBoundedMultiplier (continuumBallIndicator R) 1 (by norm_num)
    (continuumBallIndicator_measurable R) (continuumBallIndicator_bound R)

theorem continuumBallMultiplier_normSq (R : ℝ) (f : ContinuumL2) :
    ‖continuumBallMultiplier R f‖^2 = ∫ x in ball 0 R, ‖f x‖^2 := by
  rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _),← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [continuumBoundedMultiplier_ae (continuumBallIndicator R) 1 (by norm_num)
    (continuumBallIndicator_measurable R) (continuumBallIndicator_bound R) f] with x hx
  change (continuumBallMultiplier R f) x=continuumBallIndicator R x*f x at hx
  rw [hx]
  by_cases h : x∈ball (0:R3) R <;> simp [continuumBallIndicator,h]

/-- Unit-ball sequential compactness criterion, with the approximation of
closure points carried out explicitly. -/
theorem continuumCompactOperator_of_subseq {H G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : H →L[ℂ] G)
    (hseq : ∀ f : ℕ → H, (∀ k, ‖f k‖≤1) →
      ∃ φ : ℕ → ℕ, ∃ y : G, StrictMono φ ∧ Tendsto (fun k => T (f (φ k))) atTop (𝓝 y)) :
    IsCompactOperator T := by
  change IsCompactOperator (T.toLinearMap : H → G)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap (by norm_num : (0:ℝ)<1)]
  apply isCompact_iff_isSeqCompact.2
  intro y hy
  have happrox (n : ℕ) : ∃ x : H, ‖x‖≤1 ∧ dist (y n) (T x)<1/((n:ℝ)+1) := by
    have hε : 0<(1:ℝ)/((n:ℝ)+1) := by positivity
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := Metric.mem_closure_iff.1 (hy n) _ hε
    exact ⟨x,by simpa [mem_closedBall,dist_zero_right] using hx,hz⟩
  choose f hf hdist using happrox
  obtain ⟨φ,z,hφ,hz⟩ := hseq f hf
  have hsmall : Tendsto (fun k => 1/((φ k:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop
  have hlim : Tendsto (fun k => y (φ k)) atTop (𝓝 z) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hz (ε/2) (by positivity)
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.1 hsmall (ε/2) (by positivity)
    refine ⟨max N M,fun k hk => ?_⟩
    have ht := dist_triangle (y (φ k)) (T (f (φ k))) z
    have h1 := hN k ((le_max_left _ _).trans hk)
    have h2 := hM k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h2
    linarith [hdist (φ k)]
  exact ⟨z,isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall (fun k => hy (φ k))),φ,hφ,hlim⟩

def continuumLocalEmbedding (R : ℝ) : ContinuumH1 →L[ℂ] ContinuumL2 :=
  continuumBallMultiplier R ∘L continuumH1Jet none

set_option maxHeartbeats 1000000 in
/-- The map from `H¹` to the functions in `L²` on a ball is compact, by local compactness. -/
theorem continuumLocalEmbedding_compact (hLC : LocalCompactness) (R : ℝ) :
    IsCompactOperator (continuumLocalEmbedding R) := by
  apply continuumCompactOperator_of_subseq
  intro f hf
  let u : ℕ → ContinuumL2 := fun k => continuumH1Jet none (f k)
  let g : ℕ → Fin 3 → R3 → ℂ := fun k i => continuumH1Jet (some i) (f k)
  have hG : ∀ k, HasH1Gradient (u k) (g k) := fun k => hasH1Gradient_sobolevSpace (f k)
  have hK : ∀ k, (∑ i,∫ x,‖g k i x‖^2)+‖u k‖^2≤1 := by
    intro k
    have hn := continuumH1_normSq (f k)
    have hs (i : Fin 3) : (∫ x, ‖g k i x‖^2)=‖continuumH1Jet (some i) (f k)‖^2 := by
      rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _)]
    simp_rw [hs]
    change _+‖continuumH1Jet none (f k)‖^2≤1
    rw [add_comm,← hn]
    nlinarith [hf k,norm_nonneg (f k)]
  obtain ⟨φ,e,hφ,he,he0,hest⟩ := hLC.exists_dist_ball_le hG hK R
  have hdist (j k : ℕ) :
      dist (continuumLocalEmbedding R (f (φ j))) (continuumLocalEmbedding R (f (φ k))) ≤ e j+e k := by
    have hh := hest j k
    rw [dist_eq_norm,← map_sub]
    change ‖continuumBallMultiplier R (u (φ j)-u (φ k))‖ ≤ _
    have hn := continuumBallMultiplier_normSq R (u (φ j)-u (φ k))
    rw [← hn] at hh
    exact le_of_sq_le_sq hh (add_nonneg (he0 j) (he0 k))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_add he hdist)
  exact ⟨φ,z,hφ,hz⟩

end MolecularGround
