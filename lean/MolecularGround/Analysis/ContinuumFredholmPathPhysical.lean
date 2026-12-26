module
public import MolecularGround.Analysis.ContinuumFredholmPhysical
public import MolecularGround.Analysis.ContinuumFredholmSegment
public import MolecularGround.Analysis.ContinuumAnalyticPathForm
public import MolecularGround.Analysis.ContinuumRealContour
public import MolecularGround.Analysis.ContinuumPhysicalFormBase
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

def continuumLiftedEnergyPath (ρ α₀ α : ℝ) (z : ℂ) : ℂ :=
  (ρ:ℂ)*Complex.exp (Complex.I*((1-z)*(α₀:ℂ)+z*(α:ℂ)))

theorem continuumLiftedEnergyPath_analytic (ρ α₀ α : ℝ) :
    AnalyticOnNhd ℂ (continuumLiftedEnergyPath ρ α₀ α) univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  unfold continuumLiftedEnergyPath
  fun_prop

theorem continuumLiftedEnergyPath_real (ρ α₀ α t : ℝ) :
    continuumLiftedEnergyPath ρ α₀ α (t:ℂ)=(ρ:ℂ)*Complex.exp ((((1-t)*α₀+t*α:ℝ):ℂ)*Complex.I) := by
  unfold continuumLiftedEnergyPath
  push_cast
  congr 2
  ring

theorem continuumScaledProfile_deriv (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (t r : ℝ) :
    deriv (fun s=>t*θ s) r=t*deriv θ r :=
  ((hθ.differentiable (by simp) r).hasDerivAt.const_mul t).deriv

theorem continuumScaledProfile_slope (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (Smax : ℝ) (hSmax : 0≤Smax) (hτ : ∀ r,|r*deriv θ r|≤Smax) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ∀ r, |r*deriv (fun s=>t*θ s) r|≤Smax := by
  intro r
  rw [continuumScaledProfile_deriv θ hθ,show r*(t*deriv θ r)=t*(r*deriv θ r) by ring,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left (hτ r) ht.1).trans (mul_le_of_le_one_left hSmax ht.2)

theorem Molecule.continuumTPath_physical_real (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (E : ℂ→ℂ)
    (R d : ℝ) (hR : 0<R) (hd : 0<d)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (Smax : ℝ) (hSmax : 0≤Smax) (hτ : ∀ r,|r*deriv θ r|≤Smax)
    (P : ℂ → ContinuumPhysicalH1→L[ℂ] ContinuumPhysicalH1)
    (hPa : ∀ z (A : ContinuumBoundedCoefficients),
        (∀ i j x,A.value i j x=mol.continuumTEntry (fun _=>0) θ (fun _=>0) (fun r=>r*deriv θ r) (E z) R d z i j x) →
        P z=continuumTotalContourForm continuumPhysicalH1Jet W (E z) A)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let θt := fun r=>t*θ r
    let hθt : ContDiff ℝ ∞ θt := contDiff_const.mul hθ
    P (t:ℂ)=continuumTotalContourForm continuumPhysicalH1Jet W (E (t:ℂ))
      (mol.continuumPhysicalContourCoefficients θt (fun r=>r*deriv θt r) hθt.continuous.measurable
        (measurable_id.mul ((hθt.continuous_deriv (by simp)).measurable))
        (E (t:ℂ)) R Smax hR hSmax hQ (continuumScaledProfile_slope θ hθ Smax hSmax hτ t ht)) := by
  intro θt hθt
  apply hPa
  intro i j x
  rw [mol.continuumTEntry_real _ _ _ _ (E (t:ℂ)) R d t hd ht]
  unfold Molecule.continuumPhysicalContourCoefficients
  have hθeq : (fun r : ℝ=>0+t*(θ r-0))=θt := by funext r; simp [θt]
  have hτeq : (fun r : ℝ=>0+t*(r*deriv θ r-0))=fun r=>r*deriv θt r := by
    funext r
    simp only [zero_add,sub_zero,θt,continuumScaledProfile_deriv θ hθ]
    ring
  rw [hθeq,hτeq]

end MolecularGround
