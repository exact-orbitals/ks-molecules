module
public import MolecularGround.Analysis.ContinuumThresholdImaginaryScaled
public import MolecularGround.Analysis.ContinuumThresholdWeightedComparisonLimit
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdComparisonFamily (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A d B θend : ℝ) (hR : 1≤R) (hRA : R≤A) (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4)
    (hθend : 0<θend) (hθend' : θend<Real.pi/4)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hθB : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤1)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0))
    (μ : ℝ→ℝ) (hμ : ContDiff ℝ ∞ μ) (hμp : ∀ r,0≤μ r)
    (L C Cμ : ℝ) (hL : 0≤L) (hC : 0<C) (hCμ : 0≤Cμ)
    (hμGrow : ∀ r≥0,Real.exp (μ r)≤1+r) (hμB : ∀ r≥0,r*Real.exp (-μ r)≤Cμ) :
    let hR0 := zero_lt_one.trans_le hR
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR0 (by norm_num) hQ hτ
    let J := continuumPhysicalH1Jet
    (∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (n : ℕ) (v : ContinuumPhysicalH1) (g : R3→ℂ)
      (hS : MemLp (continuumWeightedSourceRight ν g) 2 volume),
      ContinuumWeakEquation J (T ((t n:ℂ)*Complex.I)) (fun x=>continuumPhysicalSlope θ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J ν v) ∧ Integrable (continuumWeightedMassDensity J ν (t n) v) ∧
      continuumWeightedXNorm J ν (t n) v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)) →
    ∀ j : ContinuumTestIndex R, ContinuumThresholdIndexHigher j →
      ∃ y : ℕ → ContinuumPhysicalH1,
      ∃ hInv : ∀ m,MemLp (continuumInverseRadiusMass (J none (y m))) 2 volume,
      ∃ hRad : ∀ m,MemLp (continuumRadiusMass (J none (y m))) 2 volume,
      Tendsto (fun m=>t m*‖(hRad m).toLp _‖) atTop (𝓝 0) ∧
      ∀ m,ContinuumWeakEquation J (T ((t m:ℂ)*Complex.I)) (fun x=>continuumPhysicalSlope θ ‖x‖) (y m) (continuumThresholdIndexRaw θ j) := by
  intro hR0 hQ T J hEst j hj
  let s := continuumTestSource θ hθ B 1 R hR0 (by linarith) (by norm_num) hθB hτ hleft
  let y := fun n=>Ring.inverse (T ((t n:ℂ)*Complex.I)) ((J none).adjoint ((s j).distorted 1))
  let g := continuumThresholdIndexRaw θ j
  have hRay := mol.continuumContour_imaginary_ray hLC W Cpot hCpot hW hWkin θ hθ R A d B θend hR0 hRA hd hB hdB hθend hθend' hN hleft hright hθB hτ
  have hy (n : ℕ) : ContinuumWeakEquation J (T ((t n:ℂ)*Complex.I)) (fun x=>continuumPhysicalSlope θ ‖x‖) (y n) g :=
    continuumGenerator_weak (T ((t n:ℂ)*Complex.I)) (hRay (t n) (ht n)).1 θ g ((s j).distorted 1)
      (continuumTestSource_endpoint_raw θ hθ B 1 R hR0 (by linarith) (by norm_num) hθB hτ hleft j)
  obtain ⟨hg,hgP⟩ := continuumThresholdIndexRaw_memLp θ hθ.continuous R hR j hj
  obtain ⟨hSμ,hS0⟩ := continuumPolynomialSource_memLp μ hμ.continuous hμGrow g hg hgP
  have h0 (n : ℕ) := hEst (fun _=>0) (Or.inl rfl) n (y n) g hS0 (hy n)
  have hμ' (n : ℕ) := hEst μ (Or.inr rfl) n (y n) g hSμ (hy n)
  have hX := mol.continuumThresholdImaginary_scaled hLC hn W Cpot hCpot hW hWkin θ hθ R A d B θend hR hRA hd hB hdB
    hθend hθend' hN hleft hright hθB hτ j t ht ht0 L C ‖hS0.toLp _‖ hC (norm_nonneg _)
    (fun n=>(h0 n).2.1) (fun n=>(h0 n).2.2)
  obtain ⟨hRad,hLim⟩ := continuumThresholdWeightedComparison_limit J continuumPhysicalH1Gradient y t ht ht0 μ hμ hμp
    L C ‖hSμ.toLp _‖ Cμ hL hC.le (norm_nonneg _) hCμ hμB (fun n=>(h0 n).2.1)
    (fun n=>(hμ' n).1) (fun n=>(hμ' n).2.1) (fun n=>(hμ' n).2.2) hX
  have hInv (n : ℕ) : MemLp (continuumInverseRadiusMass (J none (y n))) 2 volume := by
    have he : continuumWeightedSourceLeft J (fun _=>0) (y n)=continuumInverseRadiusMass (J none (y n)) := by
      funext x
      unfold continuumWeightedSourceLeft continuumInverseRadiusMass
      rw [Real.exp_zero,mul_one]
    rw [←he]
    exact continuumWeightedSourceLeft_memLp J (fun _=>0) (t n) (ht n).le contDiff_const (y n) (h0 n).2.1
  exact ⟨y,hInv,hRad,hLim,hy⟩

end MolecularGround
