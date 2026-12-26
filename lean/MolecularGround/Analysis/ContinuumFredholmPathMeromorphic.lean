module
public import MolecularGround.Analysis.ContinuumFredholmPathPhysical
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumFredholmPath_meromorphic (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A d θend α₀ α ρ Smax : ℝ) (hSmax : 0≤Smax) (hR : 0<R) (hRA : R≤A) (hd : 0<d) (hρ : 0<ρ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hτ : ∀ r, |r*deriv θ r|≤Smax)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi)
    (hα : 0<2*θend+α) (hα' : 2*θend+α<Real.pi)
    (P : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hP : AnalyticOnNhd ℂ P (continuumTDomain d))
    (hPa : ∀ z (C : ContinuumBoundedCoefficients),
        (∀ i j x,C.value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r)
          (continuumLiftedEnergyPath ρ α₀ α z) R d z i j x) →
        P z=continuumTotalContourForm continuumPhysicalH1Jet W (continuumLiftedEnergyPath ρ α₀ α z) C) :
    ∃ Ω⊆continuumTDomain d, IsOpen Ω ∧ IsPreconnected Ω ∧
      (∀ t∈Icc (0:ℝ) 1,(t:ℂ)∈Ω) ∧
      ∀ z∈Ω, (∀ᶠ w in 𝓝[≠] z,IsUnit (P w)) ∧ MeromorphicAt (fun w=>Ring.inverse (P w)) z := by
  let E := continuumLiftedEnergyPath ρ α₀ α
  have hStart : IsUnit (P 0) := by
    have hzero : P 0=continuumRealCoulombForm continuumPhysicalH1Jet W (E 0) := by
      let C := mol.continuumPhysicalContourCoefficients (fun _=>0) (fun _=>0) measurable_const measurable_const
        (E 0) R Smax hR hSmax hQ (by simpa using hSmax)
      have hC : ∀ i j x,C.value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) (E 0) R d 0 i j x := by
        intro i j x
        rw [show (0:ℂ)=((0:ℝ):ℂ) by norm_num,mol.continuumTEntry_real _ _ _ _ _ R d 0 hd (by simp)]
        unfold C Molecule.continuumPhysicalContourCoefficients
        simp
      rw [hPa 0 C hC]
      exact continuumTotalContourForm_zero _ _ mol (E 0) R Smax hR hSmax hQ
    rw [hzero]
    apply continuumRealCoulombForm_nonreal_isUnit mol _ W hW continuumPhysicalH1Gradient continuumPhysicalH1Representative continuumPhysicalH1_norm_identity
    unfold E continuumLiftedEnergyPath
    simp [Complex.mul_im,Complex.exp_im,Complex.mul_re,(Real.sin_pos_of_pos_of_lt_pi hα₀ hα₀').ne',hρ.ne']
  apply continuum_fredholm_segment P (continuumTDomain d) (continuumTDomain_open d) hP
    (continuumTDomain_contains d hd) _ hStart
  intro t ht
  let θt := fun r=>t*θ r
  let αt := (1-t)*α₀+t*α
  have hθt : ContDiff ℝ ∞ θt := contDiff_const.mul hθ
  have hτt := continuumScaledProfile_slope θ hθ Smax hSmax hτ t ht
  have hEq := mol.continuumTPath_physical_real W θ hθ E R d hR hd hQ Smax hSmax hτ P hPa t ht
  have hEt : E (t:ℂ)=(ρ:ℂ)*Complex.exp ((αt:ℂ)*Complex.I) := continuumLiftedEnergyPath_real ρ α₀ α t
  have hphase : 2*(t*θend)+αt=(1-t)*α₀+t*(2*θend+α) := by unfold αt; ring
  have hphase1 : 0<2*(t*θend)+αt := by
    rw [hphase]
    by_cases h : t=1
    · simpa [h] using hα
    · have h1 : 0<1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 h)
      exact add_pos_of_pos_of_nonneg (mul_pos h1 hα₀) (mul_nonneg ht.1 hα.le)
  have hphase2 : 2*(t*θend)+αt<Real.pi := by
    rw [hphase]
    have he : Real.pi-((1-t)*α₀+t*(2*θend+α))=(1-t)*(Real.pi-α₀)+t*(Real.pi-(2*θend+α)) := by ring
    apply sub_pos.mp
    rw [he]
    by_cases h : t=1
    · simpa [h] using sub_pos.mpr hα'
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) (sub_pos.mpr hα₀'))
        (mul_nonneg ht.1 (sub_nonneg.mpr hα'.le))
  have hdec := mol.continuumFredholmPhysical_decomposition hLC W Cpot hCpot hW hWkin θt hθt R A (t*θend) αt ρ Smax hSmax
    hR hRA hρ hQ (fun r hr=>by unfold θt;rw [hleft r hr,mul_zero])
    (fun r hr=>by unfold θt;rw [hright r hr]) hτt hphase1 hphase2
  dsimp only at hEq hdec
  rw [hEt] at hEq
  rw [hEq]
  exact hdec

end MolecularGround
