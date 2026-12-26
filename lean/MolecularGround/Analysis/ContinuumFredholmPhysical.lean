module
public import MolecularGround.Analysis.ContinuumFredholmPhaseMap
public import MolecularGround.Analysis.ContinuumFredholmCoercive
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPhysicalH1Jet_injective : Function.Injective (continuumPhysicalH1Jet none) := by
  unfold continuumPhysicalH1Jet ContinuumPhysicalH1
  exact sobolevEmbedding_injective

theorem continuumPhysicalLocalEmbedding_compact (hLC : LocalCompactness) (L : ℝ) :
    IsCompactOperator (continuumBallMultiplier L ∘L continuumPhysicalH1Jet none) := by
  unfold continuumPhysicalH1Jet ContinuumPhysicalH1
  exact continuumLocalEmbedding_compact hLC L

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The nonzero-energy contour operator is an invertible
preconditioner times a coercive operator minus a compact correction. -/
theorem Molecule.continuumFredholmPhysical_decomposition (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A θend α ρ Smax : ℝ) (hSmax : 0≤Smax) (hR : 0<R) (hRA : R≤A) (hρ : 0<ρ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hτ : ∀ r, |r*deriv θ r|≤Smax)
    (hα : 0<2*θend+α) (hα' : 2*θend+α<Real.pi) :
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    let T := continuumTotalContourForm continuumPhysicalH1Jet W E
      (mol.continuumPhysicalContourCoefficients θ (fun r=>r*deriv θ r) hθ.continuous.measurable
        (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) E R Smax hR hSmax hQ hτ)
    ∃ Q K : ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1,
      IsUnit Q ∧ IsCompactOperator K ∧ IsUnit (Q*T+K) := by
  intro E T
  obtain ⟨β,L,a,C,M,hβ,hRL,ha,hC,hM,hbflat,hMd,hB⟩ :=
    mol.continuumFredholmForm_bound W Cpot hCpot hW hWkin θ hθ R A θend α ρ Smax hSmax hR hRA hρ hQ hleft hright hτ hα hα'
  let φ := fun r=>θ r-β r
  have hφ : ContDiff ℝ ∞ φ := hθ.sub hβ
  have hφd (r : ℝ) : deriv φ r=deriv θ r-deriv β r :=
    ((hθ.differentiable (by simp) r).hasDerivAt.sub (hβ.differentiable (by simp) r).hasDerivAt).deriv
  obtain ⟨P,hP,hPeq⟩ := continuumPhysicalH1PhaseUnit_exists φ hφ R M hR hM
    (fun r hr=>by unfold φ; rw [hleft r hr.le,hbflat r hr.le,hleft 0 hR.le,hbflat 0 hR.le])
    (fun r=>by rw [hφd];exact hMd r)
  let J := continuumBallMultiplier L ∘L continuumPhysicalH1Jet none
  let K := ((C:ℂ) • J.adjoint) ∘L J
  have hK : IsCompactOperator K := (continuumPhysicalLocalEmbedding_compact hLC L).clm_comp ((C:ℂ) • J.adjoint)
  have hPAdj : IsUnit P.adjoint := by
    change IsUnit (star P)
    exact hP.star
  refine ⟨P.adjoint,K,hPAdj,hK,?_⟩
  apply continuum_coercive_isUnit _ a ha
  intro v
  obtain ⟨u,hu,hineq⟩ := hB v
  have he : P v=u := by
    apply continuumPhysicalH1Jet_injective
    apply Lp.ext
    filter_upwards [hPeq v,hu] with x hx hy
    apply star_injective
    exact hx.trans hy.symm
  have hk : (inner ℂ v (K v)).re=C*‖J v‖^2 := by
    change (inner ℂ v ((C:ℂ) • J.adjoint (J v))).re=_
    rw [inner_smul_right,J.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re,←Complex.ofReal_pow]
  have hp : inner ℂ v (P.adjoint (T v))=inner ℂ u (T v) := (P.adjoint_inner_right v (T v)).trans (by rw [he])
  change a*‖v‖^2≤(inner ℂ v (P.adjoint (T v)+K v)).re
  have hh : inner ℂ v (P.adjoint (T v)+K v)=inner ℂ v (P.adjoint (T v))+inner ℂ v (K v) := inner_add_right _ _ _
  rw [hh,Complex.add_re,hp,hk]
  exact hineq

end MolecularGround
