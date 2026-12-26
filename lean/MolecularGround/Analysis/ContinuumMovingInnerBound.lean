module
public import MolecularGround.Analysis.ContinuumMovingRealBound
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem Molecule.ContinuumThresholdSheetData.moving_inner_bound
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ (j : Fin 4) (e γ : ℝ), 0 < e → e ≤ P.κ →
      e*(P.S₀*Real.exp P.w) ≤ P.ε₁ →
      let a := continuumThresholdGridAngle P.η P.δ j
      let θ := continuumTurningAngle R P.η P.S₀ P.w a
      4*P.η ≤ 2*a+γ → 2*a+γ ≤ Real.pi-4*P.η →
      ∃ (hθ : ContDiff ℝ ∞ θ) (hτ : ∀ r,|r*deriv θ r| ≤ 1),
      (∀ r,|θ r| ≤ 4) ∧ (∀ r ≤ R,θ r=0) ∧ (∀ r ≥ P.S₀*Real.exp P.w,θ r=a) ∧
      let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
      let Aθ := mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      IsUnit Aθ ∧
      ∀ (g : ContinuumL2), (∀ᵐ x : R3,x∉ball (0:R3) R → g x=0) →
      let u := continuumL2FormSolution Aθ (continuumSlopeWeightedSource θ hθ 1 (by norm_num) hτ g)
      l2NormOn (ball (0:R3) R) u ≤ Real.sqrt R*D*‖g‖ := by
  obtain ⟨D,hD,hMoving⟩ := P.moving_bound hLC Cpot hCpot hW hWkin hN
  refine ⟨D,hD,?_⟩
  intro j e γ he heκ heS a θ hγ hγ'
  obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨hθ,hτ,hUnit,hSol⟩ := hMoving j P.S₀ e γ le_rfl he heκ heS hγ hγ'
  obtain ⟨hθ',hτ',hRange,hLeft,hCommon,hTail,hEst⟩ := P.turn a P.S₀ ha ha' le_rfl
  have hBθ (r : ℝ) : |θ r| ≤ 4 := by
    obtain ⟨hh,hh'⟩ := hRange r
    rw [abs_of_nonneg hh]
    linarith [hh',ha',P.hδ',Real.pi_lt_four]
  refine ⟨hθ,hτ,hBθ,hLeft,hTail,hUnit,?_⟩
  intro g hg u
  let g' : R3→ℂ := (ball (0:R3) R).indicator g
  have hg' : MemLp g' 2 volume := (Lp.memLp g).indicator (measurableSet_ball (x:=(0:R3)) (ε:=R)).nullMeasurableSet
  have hge : g'=ᵐ[volume] g := by
    filter_upwards [hg] with x hx
    unfold g'
    by_cases h : x∈ball (0:R3) R
    · simp [h]
    · simp [h,hx h]
  have hgLp : hg'.toLp g'=g := by
    apply Lp.ext
    exact hg'.coeFn_toLp.trans hge
  have hg'L (x : R3) (hx : x∉ball (0:R3) P.L) : g' x=0 :=
    indicator_of_notMem (fun h=>hx (ball_subset_ball (by linarith [P.hL]) h)) _
  obtain ⟨y,hy,hKI,hMI,hX⟩ := hSol g' hg' hg'L
  rw [hgLp] at hX
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
  let T₀ := mol.continuumContourOperator W θ hθ E R 1 hRp (by norm_num) hQ hτ
  have hy' : ContinuumWeakEquation continuumPhysicalH1Jet T₀ (fun x=>continuumPhysicalSlope θ ‖x‖) y g := by
    intro z
    rw [hy z]
    apply integral_congr_ae
    filter_upwards [hge] with x hx
    rw [hx]
  have hEq := continuumContour_solution_eq T₀ hUnit θ hθ 1 (by norm_num) hτ g y hy'
  change l2NormOn (ball (0:R3) R) (continuumL2FormSolution T₀ _)≤_
  rw [hEq]
  exact (continuumMovingBallMass_le y R e hRp.le he.le hKI hMI).trans (by
    have h := mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg R)
    nlinarith only [h])

end MolecularGround
