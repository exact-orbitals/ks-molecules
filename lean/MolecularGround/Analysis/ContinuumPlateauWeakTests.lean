module

public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.SobolevSpace

/-! Exact physical weak test identities needed to convert a source-free
constant-angle contour form into the Cartesian distributional Laplacian. -/

open MeasureTheory Filter Set
open scoped Laplacian ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumTest_ofReal_partialDeriv (η : R3→ℝ) (hη : IsTest η) (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => (η y:ℂ)) x=((partialDeriv i η x:ℝ):ℂ) := by
  unfold partialDeriv
  have hp := Complex.ofRealCLM.hasFDerivAt.comp x ((hη.smooth.differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (fun y => (η y:ℂ)) _ x at hp
  rw [hp.fderiv]
  rfl

theorem continuumTest_ofReal (η : R3→ℝ) (hη : IsTest η) :
    IsTest (fun x => (η x:ℂ)) := by
  constructor
  · exact Complex.ofRealCLM.contDiff.comp hη.smooth
  · apply hη.compact.mono
    intro x hx
    contrapose! hx
    exact Function.notMem_support.mpr (by simp [Function.notMem_support.mp hx])

theorem continuumTest_ofReal_hasH1Gradient (η : R3→ℝ) (hη : IsTest η) :
    HasH1Gradient (fun x => (η x:ℂ)) (fun i x => ((partialDeriv i η x:ℝ):ℂ)) := by
  have hh := (continuumTest_ofReal η hη).hasH1Gradient
  have he : (fun i => partialDeriv i (fun x => (η x:ℂ))) =
      fun i x => ((partialDeriv i η x:ℝ):ℂ) := by
    funext i x
    exact continuumTest_ofReal_partialDeriv η hη i x
  rw [he] at hh
  exact hh

theorem continuumTest_partialDeriv_zero {η : R3→ℝ} (hη : IsTest η) (i : Fin 3)
    {x : R3} (hx : x∉tsupport η) : partialDeriv i η x=0 :=
  partialDeriv_eq_zero_of_notMem (isClosed_tsupport _) (fun y hy => image_eq_zero_of_notMem_tsupport hy) i x hx

theorem continuumWeakGradient_laplacianTest {u : R3→ℂ} {g : Fin 3→R3→ℂ}
    (h : HasH1Gradient u g) (η : R3→ℝ) (hη : IsTest η) :
    (∫ x,Δ η x • u x) = -∑ i : Fin 3,∫ x,partialDeriv i η x • g i x := by
  have hi (i : Fin 3) : Integrable (fun x => partialDeriv i (partialDeriv i η) x • u x) :=
    memLp_one_iff_integrable.1 (((hη.partialDeriv i).partialDeriv i).memLp.smul h.memLp)
  simp_rw [laplacian_eq_sum_partialDeriv hη.smooth,Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [h.weak _ (hη.partialDeriv _) _,Finset.sum_neg_distrib]

end MolecularGround
