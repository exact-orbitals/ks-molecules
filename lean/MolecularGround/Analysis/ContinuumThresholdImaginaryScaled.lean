module
public import MolecularGround.Analysis.ContinuumContourImaginaryRay
public import MolecularGround.Analysis.ContinuumThresholdGeneratorSource
public import MolecularGround.Analysis.ContinuumThresholdScaledCompact
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdImaginary_scaled (mol : Molecule) (hLC : LocalCompactness)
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
    (j : ContinuumTestIndex R)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0))
    (L C K : ℝ) (hC : 0<C) (hK : 0≤K) :
    let hR0 := zero_lt_one.trans_le hR
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR0 (by norm_num) hQ hτ
    let s := continuumTestSource θ hθ B 1 R hR0 (by linarith) (by norm_num) hθB hτ hleft
    let J := continuumPhysicalH1Jet
    let u := fun n=>Ring.inverse (T ((t n:ℂ)*Complex.I)) ((J none).adjoint ((s j).distorted 1))
    let v := fun n=>(t n:ℂ) • u n
    (∀ n,Integrable (continuumWeightedMassDensity J (fun _=>0) (t n) (u n))) →
    (∀ n,continuumWeightedXNorm J (fun _=>0) (t n) (u n)≤C*(K+‖continuumBallMultiplier L (J none (u n))‖)) →
    Tendsto (fun n=>continuumWeightedXNorm J (fun _=>0) (t n) (v n)) atTop (𝓝 0) := by
  intro hR0 hQ T s J u v hMI hBasic
  have hRay := mol.continuumContour_imaginary_ray hLC W Cpot hCpot hW hWkin θ hθ R A d B θend hR0 hRA hd hB hdB hθend hθend' hN hleft hright hθB hτ
  have ht' : Tendsto t atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.2 ⟨ht0,Eventually.of_forall ht⟩
  have hPair (i : ContinuumTestIndex R) :
    Tendsto (fun n=>∫ x,continuumPhysicalSlope θ ‖x‖*J none (v n) x*continuumThresholdIndexRaw θ i x) atTop (𝓝 0) := by
    have hPhys := continuumPhysicalMatrix_positive_scaled mol hn W hW 0 (by norm_num)
      (continuumTestPhysical R hR0 j) (continuumTestPhysical R hR0 i) 1 (by norm_num)
    have hp := hPhys.comp ht'
    have hP : Tendsto (fun n=> (-(Complex.I)) * (((t n:ℂ)*Complex.I)^1*
      continuumMatrixResolvent (continuumRealCoulombForm J W (continuumVerticalEnergy (0:ℂ) (t n)))
        (continuumTestPhysical R hR0 j) (continuumTestPhysical R hR0 i))) atTop (𝓝 0) := by
      simpa using hp.const_mul (-Complex.I)
    apply hP.congr
    intro n
    have he := (hRay (t n) (ht n)).2 j i
    have hEq := continuumGenerator_matrix (T ((t n:ℂ)*Complex.I)) θ (continuumThresholdIndexRaw θ i)
      ((s i).distorted 1) ((s j).distorted 1)
      (continuumTestSource_endpoint_raw θ hθ B 1 R hR0 (by linarith) (by norm_num) hθB hτ hleft i)
    change _=(∫ x,continuumPhysicalSlope θ ‖x‖*J none ((t n:ℂ) • u n) x*continuumThresholdIndexRaw θ i x)
    rw [continuumThresholdScaledPair,←hEq,he]
    simp [continuumVerticalEnergy]
    ring_nf
    simp [J]
  have hScale (n : ℕ) := continuumThresholdBaseNorm_smul J continuumPhysicalH1Gradient (t n) (ht n).le (u n) (t n:ℂ) (hMI n)
  have hVmass (n : ℕ) : Integrable (continuumWeightedMassDensity J (fun _=>0) (t n) (v n)) := (hScale n).1
  have hVbasic (n : ℕ) : continuumWeightedXNorm J (fun _=>0) (t n) (v n)≤C*(t n*K+‖continuumBallMultiplier L (J none (v n))‖) := by
    change continuumWeightedXNorm J (fun _=>0) (t n) ((t n:ℂ) • u n)≤_
    rw [(hScale n).2,Complex.norm_real,Real.norm_of_nonneg (ht n).le]
    have hb := mul_le_mul_of_nonneg_left (hBasic n) (ht n).le
    have hLocal : continuumBallMultiplier L (J none (v n))=(t n:ℂ) • continuumBallMultiplier L (J none (u n)) := by
      change continuumBallMultiplier L (J none ((t n:ℂ) • u n))=_
      rw [map_smul (J none) (t n:ℂ) (u n),map_smul (continuumBallMultiplier L) (t n:ℂ) (J none (u n))]
    rw [hLocal,norm_smul,Complex.norm_real,Real.norm_of_nonneg (ht n).le]
    nlinarith only [hb]
  apply continuumThresholdScaledCompact hLC J continuumPhysicalH1Gradient v t (fun n=>t n*K)
    (fun n=>(ht n).le) hVmass L C hC (fun n=>mul_nonneg (ht n).le hK)
    (by simpa using ht0.mul_const K) hVbasic θ hθ.continuous R hR (continuumPhysicalSlope θ)
    (continuumPhysicalSlope_measurable θ hθ) 2 (by norm_num)
    (by intro s; exact (continuumPhysicalSlope_bound θ 1 hτ s).trans (by norm_num))
    (fun s _=>continuumPhysicalSlope_nonzero θ s) (continuumPhysicalSlope_inner θ hθ R hleft)
  · intro m hm S hS
    exact hPair (.tail m (by omega) S hS)
  · intro g hg hg0
    let f := hg.toLp g
    have hf : ∀ᵐ x ∂volume,R<‖x‖ → f x=0 := by
      filter_upwards [hg.coeFn_toLp] with x hx hr
      exact hx.trans (hg0 x hr)
    apply (hPair (.inner f hf)).congr
    intro n
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change _=continuumPhysicalSlope θ ‖x‖*J none (v n) x*g x
    rw [show continuumThresholdIndexRaw θ (.inner f hf) x=f x from rfl,hx]

end MolecularGround
