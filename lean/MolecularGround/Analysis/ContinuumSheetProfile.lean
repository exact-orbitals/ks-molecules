module
public import MolecularGround.Analysis.ContinuumContourProfileCompare
public import MolecularGround.Analysis.ContinuumContourEnergyFamily
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

structure ContinuumSheetProfile (R : ℝ) where
  θ : ℝ→ℝ
  A : ℝ
  a : ℝ
  B : ℝ
  T : ℝ
  hRA : R ≤ A
  ha : 0 ≤ a
  haπ : a < Real.pi
  hB : 0≤B
  hT : 0≤T
  smooth : ContDiff ℝ ∞ θ
  range : ∀ r,0≤θ r ∧ θ r≤a
  angle_bound : ∀ r,|θ r|≤B
  slope_bound : ∀ r,|r*deriv θ r|≤T
  left : ∀ r ≤ R,θ r=0
  right : ∀ r ≥ A,θ r=a

theorem continuumSheetProfile_fixed (R L a : ℝ) (hR : 0 < R) (hRL : R≤L)
    (ha : 0 ≤ a) (haπ : a < Real.pi) :
    ∃ p : ContinuumSheetProfile R,p.a=a ∧ (∀ r ≤ L,p.θ r=0) := by
  obtain ⟨M,hM,hMd⟩ := smoothTransition_deriv_bound
  have hLp : 0 < L := hR.trans_le hRL
  let θ := continuumFixedRamp L (2*L) a
  have hθ := continuumFixedRamp_smooth L (2*L) a
  have hRange := continuumFixedRamp_range_pos (a:=L) (b:=2*L) ha
  have hτ (r : ℝ) : |r*deriv θ r|≤2*a*M := by
    by_cases hl : r ≤ L
    · rw [show deriv θ r=0 from continuumFixedRamp_deriv_left (by linarith) hl,mul_zero,abs_zero]
      positivity
    by_cases hr : 2*L ≤ r
    · rw [show deriv θ r=0 from continuumFixedRamp_deriv_right (by linarith) hr,mul_zero,abs_zero]
      positivity
    have hrp := hLp.trans (lt_of_not_ge hl)
    have hD := continuumFixedRamp_deriv_bound (a:=L) (b:=2*L) (c:=a) (by linarith) hMd r
    rw [abs_of_nonneg ha,show 2*L-L=L by ring] at hD
    rw [abs_mul,abs_of_nonneg hrp.le]
    calc
      _ ≤ 2*L*(a*M/L) := mul_le_mul (le_of_not_ge hr) hD (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  let p : ContinuumSheetProfile R :=
    ⟨θ,2*L,a,a,2*a*M,by linarith,ha,haπ,ha,by positivity,hθ,hRange,
      fun r=>by rw [abs_of_nonneg (hRange r).1];exact (hRange r).2,
      hτ,fun r hr=>continuumFixedRamp_left (by linarith) (hr.trans hRL),
      fun r hr=>continuumFixedRamp_right (by linarith) hr⟩
  exact ⟨p,rfl,fun r hr=>continuumFixedRamp_left (by linarith) hr⟩

def ContinuumSheetProfile.operator {R : ℝ} (p : ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (E : ℂ) : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1 :=
  mol.continuumContourOperator W p.θ p.smooth E R p.T hR p.hT hQ p.slope_bound

def ContinuumSheetProfile.solution {R : ℝ} (p : ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (g : ContinuumL2) (E : ℂ) : ContinuumL2 :=
  continuumL2FormSolution (p.operator mol W hR hQ E) g

theorem ContinuumSheetProfile.operator_analytic {R : ℝ} (p : ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (E : ℂ) :
    AnalyticAt ℂ (p.operator mol W hR hQ) E :=
  continuumPhysicalTotalForm_analyticAt continuumPhysicalH1Jet W mol p.θ (fun r=>r*deriv p.θ r)
      p.smooth.continuous.measurable (measurable_id.mul ((p.smooth.continuous_deriv (by simp)).measurable))
      R p.T hR p.hT hQ p.slope_bound E

theorem ContinuumSheetProfile.solution_analytic {R : ℝ} (p : ContinuumSheetProfile R)
    (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (hR : 0 < R)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (g : ContinuumL2) (E : ℂ)
    (hU : IsUnit (p.operator mol W hR hQ E)) :
    AnalyticAt ℂ (p.solution mol W hR hQ g) E := by
  let U := {z : ℂ | IsUnit (p.operator mol W hR hQ z)}
  have hCont : Continuous (p.operator mol W hR hQ) := continuous_iff_continuousAt.mpr (fun z=>(p.operator_analytic mol W hR hQ z).continuousAt)
  have hOpen : IsOpen U := Units.isOpen.preimage hCont
  have hD : DifferentiableOn ℂ (p.solution mol W hR hQ g) U := by
    intro z hz
    have hinv := (differentiableAt_inverse (show IsUnit (p.operator mol W hR hQ z) from hz)).comp z (p.operator_analytic mol W hR hQ z).differentiableAt
    have hsol := hinv.clm_apply (differentiableAt_const (c:=((continuumPhysicalH1Jet none).adjoint g)))
    exact ((continuumPhysicalH1Jet none).differentiableAt.comp z hsol).differentiableWithinAt
  exact hD.analyticOnNhd hOpen E hU

theorem ContinuumSheetProfile.compare {R : ℝ} (p q : ContinuumSheetProfile R)
    (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hR : 0 < R) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (e γ : ℝ) (he : 0 < e)
    (hp : 0 < 2*p.a+γ) (hp' : 2*p.a+γ < Real.pi)
    (hq : 0 < 2*q.a+γ) (hq' : 2*q.a+γ < Real.pi)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R < ‖x‖ → g x=0) :
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    let hQ : ∀ i,4*‖mol.position i‖+1≤R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    IsUnit (p.operator mol W hR hQ E) →
    IsUnit (q.operator mol W hR hQ E) ∧
    ∀ᵐ x : R3,p.θ ‖x‖=q.θ ‖x‖ → p.solution mol W hR hQ g E x=q.solution mol W hR hQ g E x := by
  intro E hQ hU
  have hangle (r : ℝ) (_ : R≤r) : |p.θ r-q.θ r| < 2*Real.pi := by
    obtain ⟨hp₀,hp₁⟩ := p.range r
    obtain ⟨hq₀,hq₁⟩ := q.range r
    exact abs_lt.2 ⟨by linarith [p.haπ,q.haπ,Real.pi_pos],by linarith [p.haπ,q.haπ,Real.pi_pos]⟩
  have hg' : ∀ᵐ x : R3, continuumMomentRay p.θ ‖x‖≠continuumMomentRay q.θ ‖x‖ → g x=0 := by
    filter_upwards [hg] with x hx hne
    apply hx
    by_contra h
    apply hne
    unfold continuumMomentRay
    rw [p.left _ (le_of_not_gt h),q.left _ (le_of_not_gt h)]
  obtain ⟨hU',hEq⟩ := mol.continuumContour_profile_compare hLC W Cpot hCpot hW hWkin p.θ q.θ p.smooth q.smooth
    R p.A q.A p.B q.B p.T q.T p.a q.a e γ hR p.hRA q.hRA p.hB q.hB p.hT q.hT
    p.angle_bound q.angle_bound p.slope_bound q.slope_bound p.left q.left p.right q.right hN he hp hp' hq hq' hangle g hg' hU
  refine ⟨hU',?_⟩
  rw [continuumSlopeWeightedSource_eq_inner p.θ p.smooth R p.T p.hT p.slope_bound p.left g hg,
      continuumSlopeWeightedSource_eq_inner q.θ q.smooth R q.T q.hT q.slope_bound q.left g hg] at hEq
  filter_upwards [hEq] with x hx hθ
  exact hx (by unfold continuumMomentRay;rw [hθ])

end MolecularGround
