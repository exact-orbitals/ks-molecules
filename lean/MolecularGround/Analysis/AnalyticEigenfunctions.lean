module

public import MolecularGround.Analysis.QuantitativeAnalyticRegularity
public import MolecularGround.Analysis.PointSingularity
public import MolecularGround.Analysis.NucleusPotential

/-!
# Eigenfunctions are analytic off the nuclei

A continuous solution of `Δ u = W u` with an analytic coefficient is the restriction of a
holomorphic function near every point (`exists_analytic_of_hasWeakLaplacianIn`). For a function in a
level this holds off the nuclei, so it is smooth there and solves its equation pointwise.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u l : EuclideanSpace ℝ ι → ℂ}
  {z : EuclideanSpace ℝ ι} {Ω : Set (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
lemma Continuous.memLp_ball (hu : Continuous u) (s : ℝ) :
    MemLp u 2 (volume.restrict (ball z s)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z s).exists_bound_of_continuousOn hu.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball z s)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact MemLp.of_bound hu.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => hC x (ball_subset_closedBall hx))

/-- **A continuous solution with an analytic coefficient is analytic.** -/
theorem exists_analytic_of_hasWeakLaplacianIn (hu : Continuous u) (hΩ : Ω ∈ 𝓝 z)
    {W : EuclideanSpace ℂ ι → ℂ} (hW : AnalyticAt ℂ W (realEmbed z))
    (h : HasWeakLaplacianIn Ω u fun x => W (realEmbed x) * u x) :
    ∃ F : EuclideanSpace ℂ ι → ℂ, AnalyticAt ℂ F (realEmbed z) ∧
      (∀ᶠ x in 𝓝 z, u x = F (realEmbed x)) ∧ ContDiffAt ℝ ∞ u z ∧
        Δ u z = W (realEmbed z) * u z := by
  obtain ⟨c, C, hc, -, -, hex⟩ := exists_quantitative_holomorphic_solution (ι := ι)
  set B := ‖W (realEmbed z)‖ + 1
  have hB : 0 < B := by positivity
  have h1 : ∀ᶠ y in 𝓝 (realEmbed z), ‖W y‖ < B :=
    hW.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hW.eventually_analyticAt)
  obtain ⟨σ, hσ, h3⟩ := Metric.mem_nhds_iff.1 hΩ
  set s := min (min ρ σ) (√B)⁻¹
  have hs : 0 < s := by positivity
  have h4 : ball (realEmbed z) s ⊆ ball (realEmbed z) ρ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have h5 : ball z s ⊆ Ω := (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans h3
  have h6 : B ≤ 1 / s ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h7 : s ^ 2 ≤ B⁻¹ := by
      refine (pow_le_pow_left₀ hs.le (min_le_right _ _) 2).trans (le_of_eq ?_)
      rw [inv_pow, Real.sq_sqrt hB.le]
    exact (mul_le_mul_of_nonneg_left h7 hB.le).trans_eq (mul_inv_cancel₀ hB.ne')
  have h10 : ContDiffOn ℝ ∞ (fun x => W (realEmbed x)) (ball z s) := fun x hx =>
    (((h2 _ (h4 (realEmbed_ball hx))).2.contDiffAt.restrict_scalars ℝ).comp x
      (realEmbed (ι := ι)).toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt
  have h7 := h10.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall z s).exists_bound_of_continuousOn hu.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball z s)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have h8 : MemLp (fun x => W (realEmbed x) * u x) 2 (volume.restrict (ball z s)) := by
    refine MemLp.of_bound ((h7.mul hu.continuousOn).aestronglyMeasurable measurableSet_ball)
      (B * M) ((ae_restrict_mem measurableSet_ball).mono fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul (h2 _ (h4 (realEmbed_ball hx))).1.le (hM x (ball_subset_closedBall hx))
      (norm_nonneg _) hB.le
  obtain ⟨F, hF, hF', -⟩ := hex z s hs u _ W (Continuous.memLp_ball hu s) h8
    (fun y hy => (h2 y (h4 hy)).2) (fun y hy => (h2 y (h4 hy)).1.le.trans h6)
    (fun x _ => rfl) (fun η hη hs => h η hη (hs.trans h5))
  obtain ⟨U, hU, hU', hU2⟩ := exists_classical_local_solution_ball (Continuous.memLp_ball hu s) h8
    h10 (fun x _ => rfl) (fun η hη hs => h η hη (hs.trans h5))
  have h11 : u =ᶠ[𝓝 z] U := by
    filter_upwards [ball_mem_nhds z hs] with x hx using Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' measurableSet_ball).2 hU') isOpen_ball hu.continuousOn hU.continuousOn hx
  have hcs : 0 < c * s := by positivity
  refine ⟨F, hF _ (mem_ball_self hcs), ?_,
    (hU.contDiffAt (ball_mem_nhds z hs)).congr_of_eventuallyEq h11,
    by rw [scalar_laplacian_congr h11, hU2 z (mem_ball_self hs), h11.eq_of_nhds]⟩
  have h9 : EqOn u (fun x => F (realEmbed x)) (ball z (c * s)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' measurableSet_ball).2 hF') isOpen_ball hu.continuousOn fun x hx => ?_
    exact ((hF _ (realEmbed_ball hx)).continuousAt.comp
      realEmbed.continuous.continuousAt).continuousWithinAt
  filter_upwards [ball_mem_nhds z hcs] with x hx using h9 hx

end General

/-- The inverse length `|v|⁻¹` of a vector whose squared length is given by an analytic function. -/
lemma exists_analytic_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : E → ℂ} {z : E}
    (hP : AnalyticAt ℂ P z) {r : ℝ} (hr : 0 < r) (h : P z = (r ^ 2 : ℝ)) :
    AnalyticAt ℂ (fun y => P y ^ (-(1 / 2) : ℂ)) z ∧
      ∀ y (ρ : ℝ), 0 ≤ ρ → P y = (ρ ^ 2 : ℝ) → P y ^ (-(1 / 2) : ℂ) = (ρ⁻¹ : ℝ) := by
  refine ⟨hP.cpow analyticAt_const ?_, fun y ρ hρ hy => ?_⟩
  · rw [h]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  · rw [hy, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hρ]

lemma analyticAt_coord {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℂ ι) :
    AnalyticAt ℂ (fun y : EuclideanSpace ℂ ι => y i) z :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt z

/-- The equation of a function in a level in terms of its Laplacian. -/
lemma IsInLevel.hasWeakLaplacianIn {mol : Molecule} {b : ℝ} {u : R3 → ℂ}
    (hu : IsInLevel mol b u) :
    HasWeakLaplacianIn univ u fun y => ((-2 * (mol.potential y + b) : ℝ) : ℂ) * u y := by
  rcases hu with rfl | hu
  · exact fun η _ _ => by simp
  intro η hη _
  have h1 : Integrable fun y => (mol.oneElectron η y - b * η y) • u y :=
    L2Limit.integrable_smul (hη.oneElectron_memLp mol b) hu.memLp
  have h2 : Integrable fun y => Δ η y • u y := L2Limit.integrable_smul hη.laplacian.memLp hu.memLp
  have h3 : ∀ y, η y • (((-2 * (mol.potential y + b) : ℝ) : ℂ) * u y) =
      Δ η y • u y + (2 : ℝ) • ((mol.oneElectron η y - b * η y) • u y) := fun y => by
    simp only [Molecule.oneElectron, Complex.real_smul]
    push_cast
    ring
  simp only [h3]
  rw [integral_add h2 (by exact h1.smul (2 : ℝ)), integral_smul, hu.equation η hη, smul_zero,
    add_zero]

/-- **A function in a level is analytic off the nuclei** and solves its equation there. -/
theorem IsInLevel.exists_analytic {mol : Molecule} {b : ℝ} {u : R3 → ℂ} (hu : IsInLevel mol b u)
    {z : R3} (hz : ∀ c, z ≠ mol.position c) :
    ∃ F : EuclideanSpace ℂ (Fin 3) → ℂ, AnalyticAt ℂ F (realEmbed z) ∧
      (∀ᶠ x in 𝓝 z, u x = F (realEmbed x)) ∧ ContDiffAt ℝ ∞ u z ∧
        Δ u z = ((-2 * (mol.potential z + b) : ℝ) : ℂ) * u z := by
  set P : Fin mol.numNuclei → EuclideanSpace ℂ (Fin 3) → ℂ := fun c y =>
    ∑ i, (y i - mol.position c i) ^ 2
  have hP : ∀ c y, P c (realEmbed y) = (dist y (mol.position c) ^ 2 : ℝ) := fun c y => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [P, Real.dist_eq, sq_abs]
  have h1 := fun c => exists_analytic_inv (z := realEmbed z) (P := P c)
    (Finset.analyticAt_fun_sum _ fun i _ => ((analyticAt_coord i _).sub analyticAt_const).pow 2)
    (dist_pos.2 (hz c)) (hP c z)
  set W : EuclideanSpace ℂ (Fin 3) → ℂ := fun y =>
    -2 * (∑ c, mol.charge c * P c y ^ (-(1 / 2) : ℂ) + b)
  have h2 : ∀ y, W (realEmbed y) = ((-2 * (mol.potential y + b) : ℝ) : ℂ) := fun y => by
    simp only [W, Molecule.potential, fun c => (h1 c).2 _ _ dist_nonneg (hP c y)]
    push_cast
    simp only [div_eq_mul_inv]
  have h3 : AnalyticAt ℂ W (realEmbed z) := by
    refine analyticAt_const.mul (AnalyticAt.add ?_ analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul (h1 c).1
  simpa only [h2] using exists_analytic_of_hasWeakLaplacianIn hu.continuous univ_mem h3
    (by simpa only [h2] using hu.hasWeakLaplacianIn)

/-- **A function in a level that vanishes near a point is zero.** -/
theorem IsInLevel.eq_zero {mol : Molecule} {b : ℝ} {u : R3 → ℂ} (hu : IsInLevel mol b u) {z : R3}
    (h : ∀ᶠ y in 𝓝 z, u y = 0) : u = 0 := by
  have hS : (range mol.position).Countable := countable_range _
  have h1 : AnalyticOnNhd ℝ u (range mol.position)ᶜ := fun y hy => by
    obtain ⟨F, h2, h3, -⟩ := hu.exists_analytic (z := y) fun c hc => hy ⟨c, hc.symm⟩
    exact ((h2.restrictScalars (𝕜 := ℝ)).comp
      ((realEmbed (ι := Fin 3)).toContinuousLinearMap.analyticAt y)).congr (EventuallyEq.symm h3)
  have h2 : Dense (range mol.position)ᶜ := hS.dense_compl ℝ
  obtain ⟨y, hy, hy'⟩ := h2.exists_mem_open isOpen_interior
    ⟨z, mem_interior_iff_mem_nhds.2 h⟩
  have h3 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hS.isPathConnected_compl_of_one_lt_rank
      (Module.lt_rank_of_lt_finrank (by simp))).isConnected.isPreconnected hy
    (mem_interior_iff_mem_nhds.1 hy')
  exact hu.continuous.ext_on h2 continuous_const h3

end MolecularGround
