module
public import MolecularGround.Analysis.ContinuumRealWarpH1
public import MolecularGround.Analysis.ContinuumRealWarpCoreForm
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumH1FieldJet (u : ContinuumPhysicalH1) (x : R3) (i : ContinuumJetIndex) : ℂ :=
  continuumPhysicalH1Jet i u x

def continuumWarpedH1FieldJet (θ : ℝ→ℝ) (σ : ℝ) (u : ContinuumPhysicalH1) (x : R3) : ContinuumJetIndex→ℂ
  | none => continuumRealWarp θ σ (continuumPhysicalH1Jet none u) x
  | some i => continuumRealWarpGradient θ σ (continuumPhysicalH1Jet none u)
      (fun j=>continuumPhysicalH1Jet (some j) u) i x

theorem continuumRealWarpH1_exists (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u : ContinuumPhysicalH1) :
    ∃ v : ContinuumPhysicalH1,∀ i,continuumPhysicalH1Jet i v=ᵐ[volume]
      fun x=>continuumWarpedH1FieldJet θ σ u x i := by
  let f := continuumPhysicalH1Jet none u
  let g := fun i=>continuumPhysicalH1Jet (some i) u
  have hG := continuumRealWarp_hasH1Gradient θ hθ σ T M R hR hT hM hsmall hB hτ hflat f (fun i=>g i)
    (continuumPhysicalH1Gradient u) (Lp.stronglyMeasurable f).measurable (fun i=>(Lp.stronglyMeasurable (g i)).measurable)
  let v : ContinuumPhysicalH1 := hG.toSobolev
  refine ⟨v,fun i=>?_⟩
  cases i with
  | none =>
    unfold v continuumPhysicalH1Jet
    exact hG.memLp.coeFn_toLp
  | some i =>
    unfold v continuumPhysicalH1Jet
    exact (hG.memLp_gradient i).coeFn_toLp

theorem continuumWarpedH1FieldJet_algebra (θ : ℝ→ℝ) (σ : ℝ) (u : ContinuumPhysicalH1)
    (x : R3) :
    let L := continuumRealWarpScale θ σ x
    let X := continuumRealWarpMap θ σ x
    let dir := continuumDirection x
    let v := continuumH1FieldJet u X
    let K := ((σ*deriv θ ‖x‖*L:ℝ):ℂ)*(v none+(L:ℂ)*(‖x‖:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i)))
    continuumWarpedH1FieldJet θ σ u x=continuumWarpJet (L:ℂ) K dir v := by
  intro L X dir v K
  funext i
  cases i with
  | none => simp [continuumWarpedH1FieldJet,continuumWarpJet,continuumH1FieldJet,continuumRealWarp,Complex.real_smul,v,L,X]
  | some i =>
    simp only [continuumWarpedH1FieldJet,continuumWarpJet,continuumRealWarpGradient,continuumRealWarpGradValueCoeff,continuumRealWarpGradCrossCoeff]
    unfold K v continuumH1FieldJet
    change _=_
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,L,X,dir]
    rw [mul_add,add_mul,←mul_assoc]
    simp_rw [Finset.mul_sum]
    ring_nf
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

end MolecularGround
