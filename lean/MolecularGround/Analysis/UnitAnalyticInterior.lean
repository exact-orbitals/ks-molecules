module
public import MolecularGround.Analysis.FactorialPointwise
public import MolecularGround.Analysis.LocalSmoothEquation
open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unit-ball elliptic analytic derivative bounds from local weak L² input.
The representative is a compact smooth function equal to the solution on the half ball.
The constants are independent of the holomorphic coefficient when its unit-ball bound is one. -/
theorem exists_unit_analytic_derivative_solution :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
      ∀ (u l : EuclideanSpace ℝ ι → ℂ) (W : EuclideanSpace ℂ ι → ℂ),
      MemLp u 2 (volume.restrict (ball 0 1)) →
      MemLp l 2 (volume.restrict (ball 0 1)) →
      AnalyticOnNhd ℂ W (ball 0 1) →
      (∀ y ∈ ball 0 1, ‖W y‖ ≤ 1) →
      Set.EqOn l (fun x => W (realEmbed x)*u x) (ball 0 1) →
      HasWeakLaplacianIn (ball 0 1) u l →
      ∃ f : EuclideanSpace ℝ ι → ℂ, IsTest f ∧
        (∀ᵐ x, x ∈ ball 0 (1/2) → u x = f x) ∧
        ∀ x ∈ ball 0 (1/8), ∀ w : List ι,
          ‖partialWord w f x‖ ≤
            K*l2NormOn (ball 0 1) u*D^w.length*(w.length.factorial:ℝ) := by
  let C := 2*Real.exp 1
  obtain ⟨B,hB,hest⟩ := exists_local_factorial_L2_bound (ι:=ι) 1 C (by norm_num) (by positivity)
  let B' := max 1 B
  have hB' : 1 ≤ B' := le_max_left _ _
  obtain ⟨K,D,hK,hD,hpoint⟩ := exists_pointwise_factorial_bound (ι:=ι) B' hB'
  refine ⟨K,D,hK,hD,fun u l W hu hl hW hWnorm heq hw => ?_⟩
  let Wr := fun x : EuclideanSpace ℝ ι => W (realEmbed x)
  have hWr : ContDiffOn ℝ ∞ Wr (ball 0 1) := by
    have h := (hW.contDiffOn isOpen_ball.uniqueDiffOn : ContDiffOn ℂ ∞ W (ball 0 1)).restrict_scalars ℝ
    exact h.comp ((realEmbed : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι).toContinuousLinearMap.contDiff.contDiffOn)
      (fun x hx => by simpa using realEmbed_ball (z:=0) hx)
  obtain ⟨U,hU,hUae,hUpde⟩ := exists_classical_local_solution_ball hu hl hWr heq hw
  obtain ⟨K₀,hK₀,hcut⟩ := exists_quantitative_ball_cutoff (ι:=ι)
  obtain ⟨a,ha,has,ha1,haone,-⟩ := hcut 0 (1/2) 1 (by norm_num) (by norm_num)
  let f := fun x => a x • U x
  let V := fun x => a x • Wr x
  have hf : IsTest f := ha.smul_of_contDiffOn isOpen_ball has hU
  have hV : IsTest V := ha.smul_of_contDiffOn isOpen_ball has hWr
  have hfU : Set.EqOn f U (ball 0 (1/2)) := fun x hx => by simp [f,haone x (ball_subset_closedBall hx)]
  have hVeq : Set.EqOn V Wr (ball 0 (1/2)) := fun x hx => by simp [V,haone x (ball_subset_closedBall hx)]
  have hfpde : Set.EqOn (Δ f) (fun x => V x*f x) (ball 0 (1/2)) := by
    intro x hx
    have hfu : f =ᶠ[𝓝 x] U := by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hfU hy
    change Δ f x = V x*f x
    rw [(InnerProductSpace.laplacian_congr_nhds hfu).eq_of_nhds,hVeq hx,hfU hx]
    exact hUpde x (ball_subset_ball (by norm_num) hx)
  have hfae : ∀ᵐ x, x ∈ ball 0 (1/2) → u x = f x := by
    filter_upwards [hUae] with x hx hx'
    rw [hfU hx']
    exact hx (ball_subset_ball (by norm_num) hx')
  have hcoef (w : List ι) (x : EuclideanSpace ℝ ι) (hx : x ∈ ball 0 (1/2)) :
      ‖partialWord w V x‖ ≤ 1*C^w.length*(w.length.factorial:ℝ) := by
    have hWa : AnalyticOnNhd ℂ W (ball (realEmbed (0:EuclideanSpace ℝ ι)) 1) := by simpa using hW
    have hWb : ∀ y ∈ ball (realEmbed (0:EuclideanSpace ℝ ι)) 1, ‖W y‖ ≤ 1 := by simpa using hWnorm
    have hh := word_of_analytic_coefficient hWa hWb (by norm_num) (by norm_num : (1/2:ℝ)<1)
      hV.smooth hVeq w x hx
    convert hh using 2
    dsimp [C]
    ring
  have hL2 := hest 0 f V hf hV.smooth hfpde hcoef
  have hnorm : l2NormOn (ball (0:EuclideanSpace ℝ ι) (1/2)) f ≤ l2NormOn (ball 0 1) u := by
    have he : l2NormOn (ball (0:EuclideanSpace ℝ ι) (1/2)) f =
        l2NormOn (ball 0 (1/2)) u := by
      unfold l2NormOn
      rw [eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
        (hfae.mono fun x hx hx' => (hx hx').symm))]
    rw [he]
    exact l2NormOn_mono (ball_subset_ball (by norm_num)) hu
  have hb (w : List ι) : l2NormOn (ball (0:EuclideanSpace ℝ ι) (1/4)) (partialWord w f) ≤
      l2NormOn (ball 0 1) u * B'^w.length*(w.length.factorial:ℝ) := by
    apply (hL2 w).trans
    have hh := pow_le_pow_left₀ hB.le (le_max_right 1 B) w.length
    have hnn := l2NormOn_nonneg (ball (0:EuclideanSpace ℝ ι) (1/2)) f
    exact mul_le_mul_of_nonneg_right (mul_le_mul hnorm hh (pow_nonneg hB.le _) (l2NormOn_nonneg _ _)) (by positivity)
  exact ⟨f,hf,hfae,hpoint f hf _ (l2NormOn_nonneg _ _) hb⟩

end MolecularGround
