module
public import MolecularGround.Analysis.ContinuumMatrixEndpoint
public import MolecularGround.Analysis.ContinuumFredholmPathMeromorphic
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def Molecule.continuumContourOperator (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ) (R Smax : ℝ) (hR : 0<R) (hSmax : 0≤Smax)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|r*deriv θ r|≤Smax) :
    ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1 :=
  continuumTotalContourForm continuumPhysicalH1Jet W E
    (mol.continuumPhysicalContourCoefficients θ (fun r=>r*deriv θ r) hθ.continuous.measurable
      (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) E R Smax hR hSmax hQ hτ)

theorem Molecule.continuumTPath_endpoint_eq (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ→ℂ)
    (R d Smax : ℝ) (hR : 0<R) (hd : 0<d) (hSmax : 0≤Smax)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|r*deriv θ r|≤Smax)
    (P : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hPa : ∀ z (A : ContinuumBoundedCoefficients),
        (∀ i j x,A.value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) (E z) R d z i j x) →
        P z=continuumTotalContourForm continuumPhysicalH1Jet W (E z) A) :
    P 1=mol.continuumContourOperator W θ hθ (E 1) R Smax hR hSmax hQ hτ := by
  unfold Molecule.continuumContourOperator
  apply hPa
  intro i j x
  rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,mol.continuumTEntry_real _ _ _ _ _ R d 1 hd (by simp)]
  unfold Molecule.continuumPhysicalContourCoefficients
  simp

theorem continuumLiftedEnergyPath_zero_nonreal (ρ α₀ α : ℝ) (hρ : 0<ρ)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi) :
    (continuumLiftedEnergyPath ρ α₀ α 0).im≠0 := by
  unfold continuumLiftedEnergyPath
  simp [Complex.mul_im,Complex.exp_im,Complex.mul_re,(Real.sin_pos_of_pos_of_lt_pi hα₀ hα₀').ne',hρ.ne']

theorem continuumLiftedEnergyPath_one (ρ α₀ α : ℝ) :
    continuumLiftedEnergyPath ρ α₀ α 1=(ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I) := by
  unfold continuumLiftedEnergyPath
  simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_matrix_compare (mol : Molecule) (hLC : LocalCompactness)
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
    (hα₂ : 0<2*θend₁+α) (hα₂' : 2*θend₁+α<Real.pi) :
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T₀ := mol.continuumContourOperator W θ₀ hθ₀ E R Smax hR hSmax hQ hτ₀
    let T₁ := mol.continuumContourOperator W θ₁ hθ₁ E R Smax hR hSmax hQ hτ₁
    let s₀ := continuumTestSource θ₀ hθ₀ B Smax R hR (by linarith) hSmax hθB₀ hτ₀ hleft₀
    let s₁ := continuumTestSource θ₁ hθ₁ B Smax R hR (by linarith) hSmax hθB₁ hτ₁ hleft₁
    IsUnit T₀ → IsUnit T₁ ∧
      ∀ i j,continuumMatrixResolvent T₀ ((s₀ i).distorted 1) ((s₀ j).distorted 1)=
        continuumMatrixResolvent T₁ ((s₁ i).distorted 1) ((s₁ j).distorted 1) := by
  intro E hQ T₀ T₁ s₀ s₁ hEnd
  let e := continuumLiftedEnergyPath ρ α₀ α
  have he : AnalyticOnNhd ℂ e (continuumTDomain d) :=
    (continuumLiftedEnergyPath_analytic ρ α₀ α).mono (subset_univ _)
  have he0 := continuumLiftedEnergyPath_zero_nonreal ρ α₀ α hρ hα₀ hα₀'
  have hB₀ : 0≤B := by linarith
  obtain ⟨P₀,hP₀,hPa₀,hlocal₀⟩ := mol.continuumMatrixPath_localIdentity W hW θ₀ hθ₀ e R d B Smax hR hd hB₀
    hSmax hdB hθB₀ (fun r=>(hτ₀ r).trans hB) hτ₀ hleft₀ hN he he0
  obtain ⟨P₁,hP₁,hPa₁,hlocal₁⟩ := mol.continuumMatrixPath_localIdentity W hW θ₁ hθ₁ e R d B Smax hR hd hB₀
    hSmax hdB hθB₁ (fun r=>(hτ₁ r).trans hB) hτ₁ hleft₁ hN he he0
  obtain ⟨Ω₀,hΩD₀,hΩ₀,_,hseg₀,hM₀⟩ := mol.continuumFredholmPath_meromorphic hLC W Cpot hCpot hW hWkin θ₀ hθ₀
    R A₀ d θend₀ α₀ α ρ Smax hSmax hR hRA₀ hd hρ hQ hleft₀ hright₀ hτ₀ hα₀ hα₀' hα₁ hα₁' P₀ hP₀ hPa₀
  obtain ⟨Ω₁,hΩD₁,hΩ₁,_,hseg₁,hM₁⟩ := mol.continuumFredholmPath_meromorphic hLC W Cpot hCpot hW hWkin θ₁ hθ₁
    R A₁ d θend₁ α₀ α ρ Smax hSmax hR hRA₁ hd hρ hQ hleft₁ hright₁ hτ₁ hα₀ hα₀' hα₂ hα₂' P₁ hP₁ hPa₁
  have hT₀ : P₀ 1=T₀ := by
    have hh := mol.continuumTPath_endpoint_eq W θ₀ hθ₀ e R d Smax hR hd hSmax hQ hτ₀ P₀ hPa₀
    rw [show e 1=E from continuumLiftedEnergyPath_one ρ α₀ α] at hh
    exact hh
  have hT₁ : P₁ 1=T₁ := by
    have hh := mol.continuumTPath_endpoint_eq W θ₁ hθ₁ e R d Smax hR hd hSmax hQ hτ₁ P₁ hPa₁
    rw [show e 1=E from continuumLiftedEnergyPath_one ρ α₀ α] at hh
    exact hh
  have hlocal (i j : ContinuumTestIndex R) : ∀ᶠ z in 𝓝 (0:ℂ),
      continuumMatrixResolvent (P₀ z) ((s₀ i).distorted z) ((s₀ j).distorted z)=
      continuumMatrixResolvent (P₁ z) ((s₁ i).distorted z) ((s₁ j).distorted z) := by
    filter_upwards [hlocal₀ (s₀ i) (s₀ j),hlocal₁ (s₁ i) (s₁ j)] with z h0 h1
    rw [h0,h1]
    have hi : (s₀ i).physical=(s₁ i).physical :=
      (continuumTestSource_physical θ₀ hθ₀ B Smax R hR hB₀ hSmax hθB₀ hτ₀ hleft₀ i).trans
      (continuumTestSource_physical θ₁ hθ₁ B Smax R hR hB₀ hSmax hθB₁ hτ₁ hleft₁ i).symm
    have hj : (s₀ j).physical=(s₁ j).physical :=
      (continuumTestSource_physical θ₀ hθ₀ B Smax R hR hB₀ hSmax hθB₀ hτ₀ hleft₀ j).trans
      (continuumTestSource_physical θ₁ hθ₁ B Smax R hR hB₀ hSmax hθB₁ hτ₁ hleft₁ j).symm
    rw [hi,hj]
  have hDense (u : ContinuumL2) (hu : ∀ j,continuumMatrixBilinear ((s₁ j).distorted 1) u=0) : u=0 :=
    continuumAnalyticSource_density θ₁ hθ₁ B Smax R hR hB₀ hSmax hθB₁ hτ₁ hleft₁ 1 u (by simpa using hu)
  have h := continuumMatrixPath_endpoint (fun i=>(s₀ i).distorted) (fun i=>(s₁ i).distorted) P₀ P₁ Ω₀ Ω₁ hΩ₀ hΩ₁
    hseg₀ hseg₁ (hP₀.mono hΩD₀) (hP₁.mono hΩD₁) (fun z hz=>(hM₀ z hz).2) hM₁
    (fun i=>(s₀ i).analytic) (fun i=>(s₁ i).analytic) hlocal hDense (hT₀.symm ▸ hEnd)
  rwa [hT₀,hT₁] at h

end MolecularGround
