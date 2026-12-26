module
public import MolecularGround.Analysis.ContinuumFredholmIntegral
public import MolecularGround.Analysis.ContinuumPhysicalH1
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalH1_norm_identity (v : ContinuumPhysicalH1) :
    ‖v‖^2=‖continuumPhysicalH1Jet none v‖^2+∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2 := by
  unfold continuumPhysicalH1Jet ContinuumPhysicalH1
  exact continuumH1_normSq v

/-- Nonzero-energy coercivity with the compact interior mass loss and the
bounded phase test. The energy uses one fixed lifted argument. -/
theorem Molecule.continuumFredholmForm_bound (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A θend α ρ Smax : ℝ) (hSmax : 0≤Smax) (hR : 0<R) (hRA : R≤A) (hρ : 0<ρ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hτ : ∀ r, |r*deriv θ r|≤Smax)
    (hα : 0<2*θend+α) (hα' : 2*θend+α<Real.pi) :
    ∃ β : ℝ→ℝ,∃ L a C M : ℝ,
      ContDiff ℝ ∞ β ∧ R≤L ∧ 0<a ∧ 0≤C ∧ 0≤M ∧
      (∀ r≤R,β r=0) ∧ (∀ r,|deriv θ r-deriv β r|≤M) ∧
      ∀ v : ContinuumPhysicalH1, ∃ u : ContinuumPhysicalH1,
        (∀ᵐ x ∂volume,star (continuumPhysicalH1Jet none u x)=
          Complex.exp (((θ ‖x‖-β ‖x‖:ℝ):ℂ)*Complex.I)*star (continuumPhysicalH1Jet none v x)) ∧
        a*‖v‖^2≤(inner ℂ u (continuumTotalContourForm continuumPhysicalH1Jet W ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))
          (mol.continuumPhysicalContourCoefficients θ (fun r=>r*deriv θ r) hθ.continuous.measurable
            (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))
            R Smax hR hSmax hQ hτ) v)).re + C*‖continuumBallMultiplier L (continuumPhysicalH1Jet none v)‖^2 := by
  obtain ⟨β,L,a,C,M,hβ,hRL,hL,ha,hC,hM,hbflat,hMd,hP⟩ :=
    continuumFredholmPointwise_exists continuumPhysicalH1Jet mol θ hθ R A θend α ρ Smax hSmax hR hRA hρ hQ hleft hright hτ hα hα'
  refine ⟨β,L,a/2,C+Cpot/(2*a),M,hβ,hRL,by positivity,by positivity,hM,hbflat,hMd,?_⟩
  intro v
  let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
  let τ := fun r=>r*deriv θ r
  have hτm : Measurable τ := measurable_id.mul (hθ.continuous_deriv (by simp)).measurable
  obtain ⟨u,hI,hEq,hTest⟩ := continuumWeightedForm_exact_integral_and_test
    continuumPhysicalH1Jet W mol hW continuumPhysicalH1Gradient continuumPhysicalH1Representative
    θ τ (fun _=>0) β hθ hβ contDiff_const hτm E R Smax hR hSmax hQ hτ
    R 0 0 M hR le_rfl hM (by simp)
    (fun r hr=>by rw [hleft r hr.le,hbflat r hr.le,hleft 0 hR.le,hbflat 0 hR.le])
    (by simp) (by simp) hMd v
  have hB := continuumFredholmIntegral_bound continuumPhysicalH1Jet W mol continuumPhysicalH1Gradient hW Cpot hCpot hWkin
    θ τ β E R L a C hRL ha hC v hI (hP v)
  rw [←continuumPhysicalH1_norm_identity,←hEq] at hB
  exact ⟨u,by simpa using hTest,hB⟩

end MolecularGround
