module
public import MolecularGround.Analysis.ContinuumThresholdStretched
public import MolecularGround.Analysis.ContinuumThresholdCommonComparison
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem Molecule.continuumFirstContour_stretched (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1 ≤ R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (M : ℝ) (hM : 0 ≤ M) (hMd : ∀ r,|deriv Real.smoothTransition r| ≤ M) :
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let θ := continuumFixedThresholdAngle R η
    ∃ L a D κ : ℝ, 2*R < L ∧ 0 < a ∧ 0 < D ∧ 0 < κ ∧ κ ≤ 1 ∧
      let ν := continuumStretchedLogWeight L a
      ∃ (hθ : ContDiff ℝ ∞ θ) (hτ : ∀ r,|r*deriv θ r| ≤ 1),
      let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
      ∀ e γ : ℝ,0 < e → e ≤ κ → 4*η ≤ 8*η+γ → 8*η+γ ≤ Real.pi-4*η →
        IsUnit (T ((e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I))) ∧
        ∀ (v : ContinuumPhysicalH1) (g : ContinuumL2) (hg : MemLp (continuumWeightedSourceRight ν g) 2 volume),
        ContinuumWeakEquation continuumPhysicalH1Jet (T ((e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I))) (fun x=>continuumPhysicalSlope θ ‖x‖) v g →
        Integrable (continuumWeightedKineticDensity continuumPhysicalH1Jet ν v) ∧
        Integrable (continuumWeightedMassDensity continuumPhysicalH1Jet ν e v) ∧
        continuumWeightedXNorm continuumPhysicalH1Jet ν e v ≤ D*‖hg.toLp _‖ := by
  intro η θ
  obtain ⟨L,μ,C,ε,hε,hη,hδ,hδ',hL,hC,hμ,hμp,hGrow,hTail,hAdm,hθ,hτ,hθB,hFlat,hPlateau,hEst⟩ :=
    mol.continuumFixedThresholdEstimate_general hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  obtain ⟨L',μ',C',κ,K,hη',hδ₀,hδ₀',hL',hC',hκ,hκ1,hK,hμ',hμp',hGrow',hTail',
    hθ',hτ',hθB',hFlat',hPlateau',hEst',hFirst⟩ :=
    mol.continuumFirstContour_threshold_common hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  obtain ⟨a,ha,hν⟩ := continuumThresholdWeight_stretched L ε M (by linarith) hε hM hMd
  let ν := continuumStretchedLogWeight L a
  let D := C*(1+Real.sqrt L*K)
  have hD : 0 < D := by unfold D;positivity
  have hQ (i) : 4*‖mol.position i‖+1 ≤ R := le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
  let J := continuumPhysicalH1Jet
  refine ⟨L,a,D,κ,hL,ha,hD,hκ,hκ1,hθ,hτ,?_⟩
  intro hQ₀ T e γ he heκ hγ hγ'
  obtain ⟨hU,hUnweighted⟩ := hFirst e γ he heκ hγ hγ'
  refine ⟨hU,?_⟩
  intro v g hg hv
  have hmeas : AEStronglyMeasurable (continuumRadiusMass g) volume := by
    unfold continuumRadiusMass
    exact ((Real.continuous_sqrt.measurable.comp measurable_norm).mul (Lp.stronglyMeasurable g).measurable.norm).aestronglyMeasurable
  obtain ⟨hg₀,hg₀B⟩ := continuumWeightedSourceRight_unweighted_le ν (continuumStretchedLogWeight_nonneg L a ha.le) g hg hmeas
  have hX₀ := hUnweighted v g hg₀ hv
  have hν₀ : ContinuumThresholdWeight L ε (fun _=>0) :=
    ⟨contDiff_const,by simp,by simp,by simp,by simpa using hε.le,by intro r hr;simpa using hε.le⟩
  let hg₀' : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume :=
    (continuumWeightedSourceRight_zero g).symm ▸ hg₀
  obtain ⟨hKI,hMI,hMass⟩ := hEst (fun _=>0) hν₀ e γ he.le (heκ.trans hκ1) hγ hγ' v g hg₀' hv
  have hBall := continuumMovingBallMass_le v L e (by linarith) he.le hKI hMI
  have hNorm : ‖continuumBallMultiplier L (J none v)‖=l2NormOn (ball (0:R3) L) (J none v) := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (l2NormOn_nonneg _ _)
      rw [continuumBallMultiplier_normSq,l2NormOn_sq ((Lp.memLp _).restrict _)]
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [continuumBallMultiplier_normSq,l2NormOn_sq ((Lp.memLp _).restrict _)]
  have hLocal : ‖continuumBallMultiplier L (J none v)‖ ≤ Real.sqrt L*K*‖hg.toLp _‖ := by
    rw [hNorm]
    exact hBall.trans (by
      have h := mul_le_mul_of_nonneg_left (hX₀.trans (mul_le_mul_of_nonneg_left hg₀B hK.le)) (Real.sqrt_nonneg L)
      nlinarith only [h])
  obtain ⟨hKI',hMI',hX⟩ := hEst ν hν e γ he.le (heκ.trans hκ1) hγ hγ' v g hg hv
  refine ⟨hKI',hMI',hX.trans ?_⟩
  change ‖continuumBallMultiplier L (continuumPhysicalH1Jet none v)‖ ≤ Real.sqrt L*K*‖hg.toLp _‖ at hLocal
  calc
    _ ≤ C*(‖hg.toLp _‖+Real.sqrt L*K*‖hg.toLp _‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hLocal) hC.le
    _ = _ := by unfold D;ring

end MolecularGround
