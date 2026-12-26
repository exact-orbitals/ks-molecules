module

public import MolecularGround.Analysis.StateSpace
public import MolecularGround.Analysis.ContinuumPotentialMultiplier

/-! Smooth bounded complex multipliers on the form domain `H¹`. The product rule is used for the
real part and the imaginary part. The weak test functions are real. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem HasH1Gradient.const_complex_smul {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (h : HasH1Gradient f g) (c : ℂ) :
    HasH1Gradient (fun x => c • f x) (fun i x => c • g i x) := by
  refine ⟨h.memLp.const_smul c,fun i => (h.memLp_gradient i).const_smul c,?_⟩
  intro η hη i
  simp only [smul_comm _ c,integral_smul,h.weak η hη i,smul_neg]

/-- Weak complex product rule for smooth bounded real and imaginary parts. -/
theorem HasH1Gradient.mul_complex_parts {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (h : HasH1Gradient f g) {a b : R3 → ℝ}
    (ha : IsBoundedSmooth a) (hb : IsBoundedSmooth b) :
    HasH1Gradient
      (fun x => ((a x:ℂ)+Complex.I*(b x:ℂ))*f x)
      (fun i x => ((a x:ℂ)+Complex.I*(b x:ℂ))*g i x +
        (((partialDeriv i a x:ℝ):ℂ)+Complex.I*((partialDeriv i b x:ℝ):ℂ))*f x) := by
  have hp := (h.mul ha).add ((h.mul hb).const_complex_smul Complex.I)
  convert hp using 1
  · funext x
    simp [Complex.real_smul,smul_eq_mul]
    ring
  · funext i x
    simp [mulGradient,Complex.real_smul,smul_eq_mul]
    ring

end MolecularGround
