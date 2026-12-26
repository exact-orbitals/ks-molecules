module
public import MolecularGround.Analysis.ContinuumSheetOuterGlobal
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
theorem Molecule.ContinuumThresholdSheetData.ball_inner_global
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R R' : ℝ}
    {hR : 1 ≤ R} {hR' : 1 ≤ R'} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    {hQ' : ∀ i,4*‖mol.position i‖+1 ≤ R'}
    (P : mol.ContinuumThresholdSheetData W R' hR' hQ') (hRR : R ≤ R') (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R) :
    ∃ D : ℝ, 0 < D ∧
    ∀ (p : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (hFlat : ∀ j r,r < L → (p j).θ r=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R ≤ ‖x‖ → g x=0) (z : ℂ),
      z∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ →
      Real.exp z.re ≤ P.κ → Real.exp z.re*(P.S₀*Real.exp P.w) ≤ P.ε₁ →
      -Real.pi-P.δ ≤ z.im → z.im ≤ Real.pi-12*P.η →
      ‖continuumBallMultiplier R' (continuumSheetBallValue p mol W (zero_lt_one.trans_le hR) hQ g L z)‖ ≤
        Real.sqrt R'*D*‖g‖ := by
  have hN' (i) := (hN i).trans hRR
  obtain ⟨D,hD,hInner⟩ := P.moving_inner_bound hLC Cpot hCpot hW hWkin hN'
  refine ⟨D,hD,?_⟩
  intro p L hFlat g hg z hz he hsmall hlo hhi
  obtain ⟨j,hj,hj'⟩ := continuumThresholdGridAngle_cover P.η P.δ z.im P.hη P.hδ P.hδ' hlo hhi
  let a := continuumThresholdGridAngle P.η P.δ j
  let θ := continuumTurningAngle R' P.η P.S₀ P.w a
  obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨hθ,hτ,hBθ,hLeft,hRight,hUnit,hInnerB⟩ := hInner j (Real.exp z.re) z.im (Real.exp_pos _) he hsmall hj hj'
  obtain ⟨_,_,hRange,_,_,_,_⟩ := P.turn a P.S₀ ha ha' le_rfl
  have hRA : R ≤ P.S₀*Real.exp P.w := hRR.trans
    ((by linarith [P.hL] : R' ≤ P.L).trans (P.hS₀.trans
        (le_mul_of_one_le_right (by linarith [P.hL,P.hS₀]) (Real.one_le_exp_iff.mpr P.hw.le))))
  have hRp := zero_lt_one.trans_le hR
  let q : ContinuumSheetProfile R := ⟨θ,P.S₀*Real.exp P.w,a,4,1,hRA,
    by linarith [P.hη],by linarith [P.hδ',Real.pi_pos],by norm_num,by norm_num,hθ,hRange,hBθ,hτ,
    fun r hr=>hLeft r (hr.trans hRR),hRight⟩
  have hgR : ∀ᵐ x : R3,R < ‖x‖ → g x=0 := by
    filter_upwards [hg] with x hx hr
    exact hx hr.le
  have hgR' : ∀ᵐ x : R3,x∉ball (0:R3) R' → g x=0 := by
    filter_upwards [hg] with x hx hr
    exact hx (hRR.trans (by simpa [mem_ball,dist_zero_right,not_lt] using hr))
  have hq₀ : 0 < 2*q.a+z.im := by change 0 < 2*a+z.im;linarith [P.hη]
  have hq₁ : 2*q.a+z.im < Real.pi := by change 2*a+z.im < Real.pi;linarith [P.hη]
  have hAgree := (continuumSheetBallValue_agrees p q mol hLC W Cpot hCpot hW hWkin hRp hN g hgR L hFlat z hq₀ hq₁ hz).2
  let E := Complex.exp z
  let v := q.solution mol W hRp hQ g E
  let V := continuumSheetBallValue p mol W hRp hQ g L z
  have hS : continuumSlopeWeightedSource θ hθ 1 (by norm_num) hτ g=g :=
    continuumSlopeWeightedSource_eq_inner θ hθ R 1 (by norm_num) hτ q.left g hgR
  have hEq := mol.continuumContourOperator_radius_irrel W θ hθ E R R' 1 hRp hRR (by norm_num) hQ hQ' hτ hLeft
  have hBound := hInnerB g hgR'
  rw [hS,←continuumSheetExp_decompose,←hEq] at hBound
  change l2NormOn (ball (0:R3) R') v ≤ _ at hBound
  have hOutside := continuumSheetBallValue_outside p mol W hRp hQ g L z hz
  have hSq : ‖continuumBallMultiplier R' V‖^2 ≤ l2NormOn (ball (0:R3) R') v ^2 := by
    rw [continuumBallMultiplier_normSq,l2NormOn_sq ((Lp.memLp v).restrict _)]
    apply integral_mono_ae ((Lp.memLp V).restrict _ |>.integrable_norm_pow two_ne_zero) ((Lp.memLp v).restrict _ |>.integrable_norm_pow two_ne_zero)
    filter_upwards [hAgree.filter_mono (ae_mono Measure.restrict_le_self),
      hOutside.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:R3)) (ε:=R'))] with x hx ho hr
    by_cases hl : ‖x‖ < L
    · have hr' : ‖x‖≤R' := (by simpa [mem_ball,dist_zero_right] using hr : ‖x‖<R').le
      have hθ0 : q.θ ‖x‖=0 := hLeft _ hr'
      change ‖V x‖^2 ≤ ‖v x‖^2
      rw [show V x=v x from hx hl hθ0]
    · change ‖V x‖^2 ≤ ‖v x‖^2
      rw [show V x=0 from ho (le_of_not_gt hl),norm_zero]
      simpa using sq_nonneg ‖v x‖
  exact (le_of_sq_le_sq hSq (l2NormOn_nonneg _ _)).trans hBound

end MolecularGround
