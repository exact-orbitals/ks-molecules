module

public import MolecularGround.Analysis.Drift
public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.ScalarFlatEstimate

/-!
# The weighted identity without a potential

The operator `-½Δ + ½D²`, conjugated with an exponential, is the sum of a symmetric and an
antisymmetric part. The file has the formula for their product and a lower bound for the square of
the sum.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The symmetric part `S` of `-½Δ + ½D²`, conjugated with `e^F`. -/
def freeSymmetric (D : ℝ) (F : EuclideanSpace ℝ ι → ℝ) (u lu : EuclideanSpace ℝ ι → H)
    (x : EuclideanSpace ℝ ι) : H :=
  (-(1/2:ℝ)) • lu x + ((D^2 - ∑ i, partialDeriv i F x ^ 2)/2) • u x

/-- The derivative of `½(D² - |∇F|²)` along `∇F`. -/
lemma free_force_formula {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ ∞ F) (D : ℝ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y => (D^2 - ∑ j, partialDeriv j F y ^ 2)/2) x (∇ F x) =
      -∑ i, ∑ j, partialDeriv i (partialDeriv j F) x * partialDeriv i F x * partialDeriv j F x := by
  have hd : ∀ j, DifferentiableAt ℝ (partialDeriv j F) x := fun j =>
    (contDiff_partialDeriv hF j).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => (D^2 - ∑ j, partialDeriv j F y ^ 2)/2)
      (-((1/2:ℝ) • ∑ j, (2*partialDeriv j F x) • fderiv ℝ (partialDeriv j F) x)) x := by
    have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hd j).hasFDerivAt.pow 2)
    have hh := (h2.const_mul (1/2:ℝ)).const_sub (D^2/2)
    convert hh using 1
    · funext y; ring
    · simp
  rw [h1.fderiv,Finset.sum_comm]
  simp only [neg_apply, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum,
    fderiv_apply_eq_sum, gradient_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The mixed term in `‖S + A‖²`, as in the weighted identity without the Coulomb energy. -/
theorem free_commutator {D : ℝ} {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ ∞ F)
    {u lu : EuclideanSpace ℝ ι → H} {du : ι → EuclideanSpace ℝ ι → H}
    (hu : HasH2Laplacian u du lu) (hc : HasCompactSupport u) :
    2 * (∫ x, ⟪freeSymmetric D F u lu x, drift F u du x⟫_ℝ) =
      (∫ x, ∑ i, ∑ j, partialDeriv i (partialDeriv j F) x * ⟪du i x,du j x⟫_ℝ) +
      ∫ x, ((∑ i, ∑ j, partialDeriv i (partialDeriv j F) x * partialDeriv i F x * partialDeriv j F x) -
        (1/4:ℝ)*Δ (Δ F) x) * ‖u x‖^2 := by
  let A := drift F u du
  let φ := fun x => (D^2-∑ j, partialDeriv j F x^2)/2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.sub (ContDiff.sum fun j _ => (contDiff_partialDeriv hF j).pow 2)).div_const 2
  have hforce := HasForce.of_contDiff hc hu.hasH1Gradient hF hφ
  obtain ⟨K,hK,w,_,h0,h1,_⟩ := hu.hasH1Gradient.exists_smoothing_compact hc
  have hA := (h0.drift hK hF h1).memLp_limit
  have hI1 : Integrable (fun x => ⟪lu x,A x⟫_ℝ) := integrable_inner_of_memLp hu.memLp_laplacian hA
  have hI2 : Integrable (fun x => φ x*⟪u x,A x⟫_ℝ) := hforce.integrable
  have hC := hu.integral_inner_drift hF hc
  have hH : ∀ i j, Integrable (fun x => partialDeriv i (partialDeriv j F) x * ⟪du i x,du j x⟫_ℝ) :=
    fun i j => (h1 i).integrable_mul_inner hK (contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous (h1 j).memLp_limit
  have hH' : (∫ x, ∑ i, ∑ j, partialDeriv i (partialDeriv j F) x * ⟪du i x,du j x⟫_ℝ) =
      ∑ i, ∑ j, ∫ x, ⟪partialDeriv i (partialDeriv j F) x • du i x,du j x⟫_ℝ := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hH i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hH i j]
    simp only [real_inner_smul_left]
  have hL : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Continuous f → Integrable (fun x => f x*‖u x‖^2) :=
    fun hf => by simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK hf h0.memLp_limit
  have hL1 : Integrable (fun x => (∑ i,∑ j,partialDeriv i (partialDeriv j F) x * partialDeriv i F x * partialDeriv j F x)*‖u x‖^2) := by
    apply hL
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous.mul (contDiff_partialDeriv hF i).continuous).mul (contDiff_partialDeriv hF j).continuous)
  have hL2 : Integrable (fun x => (1/4:ℝ)*Δ (Δ F) x*‖u x‖^2) := hL (continuous_const.mul (contDiff_laplacian (contDiff_laplacian hF)).continuous)
  have he1 : (∫ x, ⟪freeSymmetric D F u lu x,A x⟫_ℝ) = -(1/2:ℝ)*(∫ x,⟪lu x,A x⟫_ℝ)+∫ x,φ x*⟪u x,A x⟫_ℝ := by
    simp only [freeSymmetric,inner_add_left,real_inner_smul_left]
    change (∫ x, (-(1/2:ℝ))*⟪lu x,A x⟫_ℝ + φ x*⟪u x,A x⟫_ℝ) = _
    rw [integral_add (hI1.const_mul _) hI2,integral_const_mul]
  have he2 : (∫ x, ((∑ i, ∑ j, partialDeriv i (partialDeriv j F) x * partialDeriv i F x * partialDeriv j F x) -
        (1/4:ℝ)*Δ (Δ F) x) * ‖u x‖^2) =
      (∫ x, (∑ i,∑ j,partialDeriv i (partialDeriv j F) x * partialDeriv i F x * partialDeriv j F x)*‖u x‖^2) -
        (1/4:ℝ)*∫ x, ⟪Δ (Δ F) x • u x,u x⟫_ℝ := by
    rw [← integral_const_mul]
    simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,← mul_assoc]
    rw [← integral_sub hL1 hL2]
    simp only [sub_mul]
  have hForce' := hforce.integral_eq
  simp only [φ,free_force_formula hF,neg_mul,integral_neg,neg_neg] at hForce'
  change 2*(∫ x,⟪freeSymmetric D F u lu x,A x⟫_ℝ) = _
  rw [he1,hH',he2]
  linarith
end MolecularGround

namespace MolecularGround
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integration by parts with a weight, for functions in `H²` with compact support. -/
theorem weighted_laplacian_pair {w : EuclideanSpace ℝ ι → ℝ} (hw : ContDiff ℝ ∞ w)
    {u lu : EuclideanSpace ℝ ι → H} {du : ι → EuclideanSpace ℝ ι → H}
    (hu : HasH2Laplacian u du lu) (hc : HasCompactSupport u) :
    (∫ x, w x*⟪lu x,u x⟫_ℝ) = -(∑ i, ∫ x, w x*‖du i x‖^2) +
      (1/2:ℝ)*∫ x, Δ w x*‖u x‖^2 := by
  obtain ⟨K,hK,f,hf,h0,h1,h2⟩ := hu.hasH1Gradient.exists_smoothing_compact hc
  have hTest : ∀ (v : EuclideanSpace ℝ ι → H), IsTest v →
      (∫ x, w x*⟪Δ v x,v x⟫_ℝ) = -(∑ i, ∫ x, w x*‖partialDeriv i v x‖^2) +
        (1/2:ℝ)*∫ x, Δ w x*‖v x‖^2 := by
    intro v hv
    have hWv : IsTest (fun x => w x • v x) := hv.smul hw
    have hI : ∀ {a b : EuclideanSpace ℝ ι → H}, IsTest a → IsTest b → Integrable (fun x => ⟪a x,b x⟫_ℝ) :=
      fun ha hb => integrable_inner_of_memLp ha.memLp
        hb.memLp
    have hId (i : ι) : (∫ x, w x*⟪partialDeriv i (partialDeriv i v) x,v x⟫_ℝ) =
        -(∫ x,w x*‖partialDeriv i v x‖^2) + (1/2:ℝ)*∫ x, partialDeriv i (partialDeriv i w) x*‖v x‖^2 := by
      have hi := hv.partialDeriv i
      have hIBP := integral_inner_partialDeriv (hi.smooth.differentiable (by simp))
        (hWv.smooth.differentiable (by simp)) i (hI (hi.partialDeriv i) hWv)
        (hI hi (hWv.partialDeriv i)) (hI hi hWv)
      have hder : ∀ x, partialDeriv i (fun x => w x • v x) x = w x • partialDeriv i v x + partialDeriv i w x • v x :=
        fun x => partialDeriv_smul (hw.differentiable (by simp) x) (hv.smooth.differentiable (by simp) x) i
      simp only [hder,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hIBP
      have hJ1 : Integrable (fun x => w x*‖partialDeriv i v x‖^2) := by
        simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using hI hi (hi.smul hw)
      have hJ2 : Integrable (fun x => partialDeriv i w x*⟪partialDeriv i v x,v x⟫_ℝ) := by
        simpa only [real_inner_smul_right] using hI hi (hv.smul (contDiff_partialDeriv hw i))
      rw [integral_add hJ1 hJ2] at hIBP
      have hC := hv.hasH1Gradient.integral_partialDeriv_mul_sq_compact hv.compact (contDiff_partialDeriv hw i) i
      linarith
    have hsum1 : (∫ x,w x*⟪Δ v x,v x⟫_ℝ) = ∑ i, ∫ x,w x*⟪partialDeriv i (partialDeriv i v) x,v x⟫_ℝ := by
      simp only [laplacian_eq_sum_partialDeriv hv.smooth,sum_inner,Finset.mul_sum]
      exact integral_finsetSum _ fun i _ => by simpa only [real_inner_smul_right] using hI ((hv.partialDeriv i).partialDeriv i) hWv
    have hsum2 : (∫ x, Δ w x*‖v x‖^2) = ∑ i, ∫ x, partialDeriv i (partialDeriv i w) x*‖v x‖^2 := by
      simp only [laplacian_eq_sum_partialDeriv hw,Finset.sum_mul]
      exact integral_finsetSum _ fun i _ => by simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using hI hv (hv.smul (contDiff_partialDeriv (contDiff_partialDeriv hw i) i))
    rw [hsum1,hsum2,Finset.sum_congr rfl (fun i _ => hId i),Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  have ht1 := ((h2 lu hu).integral_inner (h0.smul_continuous hK hw.continuous))
  simp only [real_inner_smul_right] at ht1
  have ht2 := tendsto_finsetSum Finset.univ fun i _ =>
    ((h1 i).integral_inner ((h1 i).smul_continuous hK hw.continuous))
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq] at ht2
  have ht3 := (h0.integral_inner (h0.smul_continuous hK (contDiff_laplacian hw).continuous)).const_mul (1/2:ℝ)
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq] at ht3
  exact tendsto_nhds_unique ht1 ((ht2.neg.add ht3).congr fun k => (hTest (f k) (hf k)).symm)

end MolecularGround

namespace MolecularGround
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The gradient term in the lower bound, with the Hessian of `F` and a multiplier `w`. -/
def freeGradientTerm (F w : EuclideanSpace ℝ ι → ℝ) (du : ι → EuclideanSpace ℝ ι → H)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i,∑ j,partialDeriv i (partialDeriv j F) x*⟪du i x,du j x⟫_ℝ) - w x * ∑ i, ‖du i x‖^2

def freeScalarTerm (D : ℝ) (F w : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (∑ i,∑ j,partialDeriv i (partialDeriv j F) x*partialDeriv i F x*partialDeriv j F x) -
    (1/4:ℝ)*Δ (Δ F) x + w x*((∑ i, partialDeriv i F x^2)-D^2) + (1/2:ℝ)*Δ w x - w x^2

/-- The lower bound for `‖S + A‖²` for every exponent `F` and every multiplier `w`. -/
theorem freeCarleman_lower {D : ℝ} {F w : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ ∞ F) (hw : ContDiff ℝ ∞ w)
    {u lu : EuclideanSpace ℝ ι → H} {du : ι → EuclideanSpace ℝ ι → H}
    (hu : HasH2Laplacian u du lu) (hc : HasCompactSupport u) :
    (∫ x, ‖drift F u du x‖^2) + (∫ x, freeGradientTerm F w du x) +
      (∫ x, freeScalarTerm D F w x * ‖u x‖^2) ≤
      ∫ x, ‖freeSymmetric D F u lu x + drift F u du x‖^2 := by
  let S := freeSymmetric D F u lu
  let A := drift F u du
  let W := fun x => w x • u x
  let φ := fun x => (D^2 - ∑ j,partialDeriv j F x^2)/2
  obtain ⟨K,hK,f,_,h0,h1,h2⟩ := hu.hasH1Gradient.exists_smoothing_compact hc
  have hφ : Continuous φ := (continuous_const.sub (continuous_finsetSum _ fun j _ => (contDiff_partialDeriv hF j).continuous.pow 2)).div_const 2
  have hSM : MemLp S 2 volume := (hu.memLp_laplacian.const_smul (-(1/2:ℝ))).add (h0.smul_continuous hK hφ).memLp_limit
  have hAM : MemLp A 2 volume := (h0.drift hK hF h1).memLp_limit
  have hWM : MemLp W 2 volume := (h0.smul_continuous hK hw.continuous).memLp_limit
  have hSI := hSM.integrable_norm_pow two_ne_zero
  have hAI := hAM.integrable_norm_pow two_ne_zero
  have hWI := hWM.integrable_norm_pow two_ne_zero
  have hSAI := integrable_inner_of_memLp hSM hAM
  have hSWI := integrable_inner_of_memLp hSM hWM
  have hSum (X : EuclideanSpace ℝ ι → H) (hX : MemLp X 2 volume) :
      (∫ x, ‖S x+X x‖^2) = (∫ x, ‖S x‖^2)+(∫ x, ‖X x‖^2)+2*(∫ x, ⟪S x,X x⟫_ℝ) := by
    have hI := hX.integrable_norm_pow two_ne_zero
    have hXI := integrable_inner_of_memLp hSM hX
    rw [← integral_const_mul,← integral_add hSI hI]
    change _ = (∫ x, ((fun y => ‖S y‖^2)+(fun y => ‖X y‖^2)) x) + ∫ x, 2*⟪S x,X x⟫_ℝ
    rw [← integral_add (hSI.add hI) (hXI.const_mul 2)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [Pi.add_apply,norm_add_sq_real]; ring
  have hSA := hSum A hAM
  have hSW := hSum W hWM
  have hSW0 : 0 ≤ ∫ x, ‖S x+W x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hcomm := free_commutator hF hu hc (D := D)
  have hLap := weighted_laplacian_pair hw hu hc
  have hL : ∀ {f : EuclideanSpace ℝ ι → ℝ}, Continuous f → Integrable (fun x => f x*‖u x‖^2) :=
    fun hf => by simpa only [real_inner_self_eq_norm_sq] using h0.integrable_mul_inner hK hf h0.memLp_limit
  have hG : ∀ i, Integrable (fun x => w x*‖du i x‖^2) := fun i => by
    simpa only [real_inner_self_eq_norm_sq] using (h1 i).integrable_mul_inner hK hw.continuous (h1 i).memLp_limit
  have hSW' : 2*(∫ x,⟪S x,W x⟫_ℝ) =
      (∑ i,∫ x,w x*‖du i x‖^2) - (1/2:ℝ)*(∫ x,Δ w x*‖u x‖^2) +
        (∫ x,w x*(D^2-∑ i,partialDeriv i F x^2)*‖u x‖^2) := by
    have h1I : Integrable (fun x => w x*⟪lu x,u x⟫_ℝ) := by
      simpa only [W,real_inner_smul_right] using integrable_inner_of_memLp hu.memLp_laplacian hWM
    have h2I : Integrable (fun x => (φ x*w x)*‖u x‖^2) := hL (hφ.mul hw.continuous)
    have hEq : (∫ x, ⟪S x,W x⟫_ℝ) = -(1/2:ℝ)*(∫ x,w x*⟪lu x,u x⟫_ℝ) +
        ∫ x,(φ x*w x)*‖u x‖^2 := by
      rw [← integral_const_mul,← integral_add (h1I.const_mul _) h2I]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [S,freeSymmetric,W,φ,inner_add_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]; ring
    have hEq2 : (∫ x,w x*(D^2-∑ i,partialDeriv i F x^2)*‖u x‖^2) =
        2*(∫ x,(φ x*w x)*‖u x‖^2) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by dsimp [φ]; ring
    rw [hEq,hLap,hEq2]
    ring
  have hWI' : (∫ x, ‖W x‖^2) = ∫ x,w x^2*‖u x‖^2 := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [W,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hGradI : Integrable (fun x => ∑ i,∑ j,partialDeriv i (partialDeriv j F) x*⟪du i x,du j x⟫_ℝ) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (h1 i).integrable_mul_inner hK (contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous (h1 j).memLp_limit
  have hGradI2 : Integrable (fun x => w x*∑ i,‖du i x‖^2) := by
    simpa only [Finset.mul_sum] using integrable_finsetSum _ fun i _ => hG i
  have hGrad : (∫ x, freeGradientTerm F w du x) =
      (∫ x,∑ i,∑ j,partialDeriv i (partialDeriv j F) x*⟪du i x,du j x⟫_ℝ) - ∑ i,∫ x,w x*‖du i x‖^2 := by
    unfold freeGradientTerm
    rw [integral_sub hGradI hGradI2]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hG i]
  let q := fun x => (∑ i,∑ j,partialDeriv i (partialDeriv j F) x*partialDeriv i F x*partialDeriv j F x)-(1/4:ℝ)*Δ (Δ F) x
  let z := fun x => w x*(D^2-∑ i,partialDeriv i F x^2)
  have hqC : Continuous q := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((contDiff_partialDeriv (contDiff_partialDeriv hF j) i).continuous.mul (contDiff_partialDeriv hF i).continuous).mul (contDiff_partialDeriv hF j).continuous)).sub
      (continuous_const.mul (contDiff_laplacian (contDiff_laplacian hF)).continuous)
  have hzC : Continuous z := hw.continuous.mul (continuous_const.sub (continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hF i).continuous.pow 2))
  have hqI := hL hqC
  have hzI := hL hzC
  have hwI := hL (hw.continuous.pow 2)
  have hlI := hL (contDiff_laplacian hw).continuous
  have hscalar : (∫ x,freeScalarTerm D F w x*‖u x‖^2) =
      (∫ x,q x*‖u x‖^2) - (∫ x,z x*‖u x‖^2)+(1/2:ℝ)*(∫ x,Δ w x*‖u x‖^2) - (∫ x,w x^2*‖u x‖^2) := by
    rw [← integral_const_mul,← integral_sub hqI hzI]
    change _ = (∫ x, ((fun y => q y*‖u y‖^2)-(fun y => z y*‖u y‖^2)) x)+(∫ x,(1/2:ℝ)*(Δ w x*‖u x‖^2))-(∫ x,w x^2*‖u x‖^2)
    rw [← integral_add (hqI.sub hzI) (hlI.const_mul _)]
    change _ = (∫ x, (((fun y => q y*‖u y‖^2)-(fun y => z y*‖u y‖^2))+(fun y => (1/2:ℝ)*(Δ w y*‖u y‖^2))) x)-(∫ x,(w^2) x*‖u x‖^2)
    rw [← integral_sub ((hqI.sub hzI).add (hlI.const_mul _)) hwI]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,freeScalarTerm,q,z]; ring
  change (∫ x, ‖A x‖^2)+(∫ x,freeGradientTerm F w du x)+(∫ x,freeScalarTerm D F w x*‖u x‖^2) ≤ ∫ x,‖S x+A x‖^2
  rw [hSA,hGrad,hscalar]
  change 2*(∫ x,⟪S x,A x⟫_ℝ) = _ + ∫ x,q x*‖u x‖^2 at hcomm
  change 2*(∫ x,⟪S x,W x⟫_ℝ) = _ - _ + ∫ x,z x*‖u x‖^2 at hSW'
  linarith
end MolecularGround
