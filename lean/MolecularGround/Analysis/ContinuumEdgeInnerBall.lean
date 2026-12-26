module
public import MolecularGround.Analysis.ContinuumEdgeBaseProfiles
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def ContinuumSheetProfile.lowerRadius {R R' : ℝ} (p : ContinuumSheetProfile R') (hRR : R≤R') :
    ContinuumSheetProfile R :=
  ⟨p.θ,p.A,p.a,p.B,p.T,hRR.trans p.hRA,p.ha,p.haπ,p.hB,p.hT,p.smooth,p.range,p.angle_bound,p.slope_bound,
    fun r hr=>p.left r (hr.trans hRR),p.right⟩

theorem ContinuumSheetProfile.lowerRadius_solution {R R' : ℝ} (p : ContinuumSheetProfile R') (hRR : R≤R')
    (mol : Molecule) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hR : 0<R) (hQ : ∀ i,4*‖mol.position i‖+1≤ R) (hQ' : ∀ i,4*‖mol.position i‖+1≤ R')
    (g : ContinuumL2) (E : ℂ) :
    (p.lowerRadius hRR).solution mol W hR hQ g E=p.solution mol W (hR.trans_le hRR) hQ' g E := by
  unfold ContinuumSheetProfile.solution ContinuumSheetProfile.operator
  change continuumL2FormSolution (mol.continuumContourOperator W p.θ p.smooth E R p.T hR p.hT hQ p.slope_bound) g=
    continuumL2FormSolution (mol.continuumContourOperator W p.θ p.smooth E R' p.T (hR.trans_le hRR) p.hT hQ' p.slope_bound) g
  rw [mol.continuumContourOperator_radius_irrel W p.θ p.smooth E R R' p.T hR hRR p.hT hQ hQ' p.slope_bound p.left]

set_option maxHeartbeats 1200000 in
theorem Molecule.continuumEdge_inner_ball (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R R' : ℝ) (hR : 1≤R) (hRR : R≤R') (hR' : 1≤R')
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (hQ' : ∀ i,4*‖mol.position i‖+1≤ R')
    (p q : ContinuumSheetProfile R') (z z' : ℂ) (hE : Complex.exp z=Complex.exp z')
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0)
    (hp₀ : 0<2*p.a+z.im) (hp₁ : 2*p.a+z.im<Real.pi)
    (hq₀ : 0<2*q.a+z'.im) (hq₁ : 2*q.a+z'.im<Real.pi)
    (b : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (hFlat : ∀ j r,r<L → (b j).θ r=0) :
    let V := fun z=>continuumSheetBallValue b mol W (zero_lt_one.trans_le hR) hQ g L z
    z∈continuumSheetBallDomain b mol W (zero_lt_one.trans_le hR) hQ →
    z'∈continuumSheetBallDomain b mol W (zero_lt_one.trans_le hR) hQ →
    l2NormOn (ball 0 R') (fun x=>V z x-V z' x)≤
      l2NormOn (ball 0 R') (fun x=>p.solution mol W (zero_lt_one.trans_le hR') hQ' g (Complex.exp z) x-
        q.solution mol W (zero_lt_one.trans_le hR') hQ' g (Complex.exp z) x) := by
  intro V hz hz'
  have hg' : ∀ᵐ x : R3,R<‖x‖ → g x=0 := by filter_upwards [hg] with x hx hr;exact hx hr.le
  let p₀ := p.lowerRadius hRR
  let q₀ := q.lowerRadius hRR
  have hA := (continuumSheetBallValue_agrees b p₀ mol hLC W Cpot hCpot hW hWkin (zero_lt_one.trans_le hR) hN g hg' L hFlat z hp₀ hp₁ hz).2
  have hB := (continuumSheetBallValue_agrees b q₀ mol hLC W Cpot hCpot hW hWkin (zero_lt_one.trans_le hR) hN g hg' L hFlat z' hq₀ hq₁ hz').2
  have hpEq := p.lowerRadius_solution hRR mol W (zero_lt_one.trans_le hR) hQ hQ' g (Complex.exp z)
  have hqEq := q.lowerRadius_solution hRR mol W (zero_lt_one.trans_le hR) hQ hQ' g (Complex.exp z')
  change p₀.solution mol W (zero_lt_one.trans_le hR) hQ g (Complex.exp z)=_ at hpEq
  change q₀.solution mol W (zero_lt_one.trans_le hR) hQ g (Complex.exp z')=_ at hqEq
  rw [hpEq] at hA
  rw [hqEq,←hE] at hB
  have hOut₁ := continuumSheetBallValue_outside b mol W (zero_lt_one.trans_le hR) hQ g L z hz
  have hOut₂ := continuumSheetBallValue_outside b mol W (zero_lt_one.trans_le hR) hQ g L z' hz'
  unfold l2NormOn
  apply ENNReal.toReal_mono (((Lp.memLp _).sub (Lp.memLp _)).restrict (ball (0:R3) R')).eLpNorm_ne_top
  apply eLpNorm_mono_ae (((Lp.memLp (V z)).sub (Lp.memLp (V z'))).restrict (ball (0:R3) R')).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hA,ae_restrict_of_ae hB,ae_restrict_of_ae hOut₁,ae_restrict_of_ae hOut₂,
    ae_restrict_mem measurableSet_ball] with x hx hy ho ho' hxR
  have hr : ‖x‖<R' := by simpa [mem_ball,dist_zero_right] using hxR
  by_cases hL : ‖x‖<L
  · change ‖V z x-V z' x‖≤_
    rw [hx hL (p.left _ hr.le),hy hL (q.left _ hr.le)]
    exact le_rfl
  · change ‖V z x-V z' x‖≤_
    rw [ho (le_of_not_gt hL),ho' (le_of_not_gt hL),sub_self,norm_zero]
    exact norm_nonneg _

end MolecularGround
