module
public import MolecularGround.Analysis.ContinuumContourCommonSource
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_compare_common_source (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ₀ θ₁ : ℝ→ℝ) (hθ₀ : ContDiff ℝ ∞ θ₀) (hθ₁ : ContDiff ℝ ∞ θ₁)
    (R A₀ A₁ d B θend₀ θend₁ α₀ α ρ Smax : ℝ) (hSmax : 0≤Smax) (hR : 0<R) (hRA₀ : R≤A₀) (hRA₁ : R≤A₁)
    (hd : 0<d) (hB : Smax≤B) (hdB : d*B≤1/4) (hρ : 0<ρ)
    (hN : ∀ a, Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft₀ : ∀ r≤R,θ₀ r=0) (hleft₁ : ∀ r≤R,θ₁ r=0)
    (hright₀ : ∀ r≥A₀,θ₀ r=θend₀) (hright₁ : ∀ r≥A₁,θ₁ r=θend₁)
    (hθB₀ : ∀ r,|θ₀ r|≤B) (hθB₁ : ∀ r,|θ₁ r|≤B)
    (hτ₀ : ∀ r, |r*deriv θ₀ r|≤Smax) (hτ₁ : ∀ r, |r*deriv θ₁ r|≤Smax)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi)
    (hα₁ : 0<2*θend₀+α) (hα₁' : 2*θend₀+α<Real.pi)
    (hα₂ : 0<2*θend₁+α) (hα₂' : 2*θend₁+α<Real.pi)
    (hangle : ∀ r≥R,|θ₀ r-θ₁ r|<2*Real.pi)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3 ∂volume, continuumMomentRay θ₀ ‖x‖ ≠ continuumMomentRay θ₁ ‖x‖ → g x=0) :
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R Smax hR hSmax hQ hτ₀
    let T₁ := mol.continuumContourOperator W θ₁ hθ₁ E R Smax hR hSmax hQ hτ₁
    IsUnit T₀ → IsUnit T₁ ∧
      ∀ᵐ x : R3,continuumMomentRay θ₀ ‖x‖=continuumMomentRay θ₁ ‖x‖ →
        continuumL2FormSolution T₀ (continuumSlopeWeightedSource θ₀ hθ₀ Smax hSmax hτ₀ g) x=
        continuumL2FormSolution T₁ (continuumSlopeWeightedSource θ₁ hθ₁ Smax hSmax hτ₁ g) x := by
  intro E hQ T₀ T₁ hUnit
  obtain ⟨hUnit₁,hMatrix⟩ := mol.continuumContour_matrix_compare hLC W Cpot hCpot hW hWkin θ₀ θ₁ hθ₀ hθ₁
    R A₀ A₁ d B θend₀ θend₁ α₀ α ρ Smax hSmax hR hRA₀ hRA₁ hd hB hdB hρ hN hleft₀ hleft₁ hright₀ hright₁
    hθB₀ hθB₁ hτ₀ hτ₁ hα₀ hα₀' hα₁ hα₁' hα₂ hα₂' hUnit
  exact ⟨hUnit₁,mol.continuumContour_common_source W hW θ₀ θ₁ hθ₀ hθ₁ B R Smax hR (by linarith) hSmax
    hθB₀ hθB₁ hτ₀ hτ₁ hleft₀ hleft₁ hangle E hQ g hg hUnit hUnit₁ hMatrix⟩

end MolecularGround
