module

public import MolecularGround.Analysis.FlatDriftGeometry

/-!
# Functions with compact support

The weak derivatives of a function vanish almost everywhere off a closed set that supports it. For
compact support the operator `-½Δ + ½D²` is conjugated with a smooth exponential.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
 [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- The weak derivatives of a function vanish almost everywhere off a closed set outside of which
the function is zero. -/
lemma flat_ae_derivative_support {v l : E → H} {dv : ι → E → H}
    (hv : HasH2Laplacian v dv l) {s : Set E} (hs : IsClosed s)
    (hvs : ∀ x ∉ s, v x = 0) :
    ∀ᵐ x, x ∉ s → (∀ i, dv i x = 0) ∧ l x = 0 := by
  filter_upwards [ae_all_iff.2 fun i => ae_eq_zero_of_weak_partialDeriv hs
    ((hv.hasH1Gradient.memLp_gradient i).locallyIntegrable (by norm_num))
    (fun η hη => hv.hasH1Gradient.weak η hη i) hvs, ae_eq_zero_of_weak_laplacian hs
    (hv.memLp_laplacian.locallyIntegrable (by norm_num)) hv.weak hvs] with x h1 h2 hx
  exact ⟨fun i => h1 i hx, h2 hx⟩

/-- The conjugation of `-½Δ + ½D²` with a smooth exponential, for functions in `H²` with compact
support. -/
lemma flat_conjugation {D : ℝ} {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (v l : E → H) (dv : ι → E → H) (x : E) :
    let a := fun y => Real.exp (F y)
    let u := fun y => a y • v y
    let du := fun i y => a y • dv i y + partialDeriv i a y • v y
    let lu := fun y => a y • l y + (2:ℝ) • ∑ i,partialDeriv i a y • dv i y + Δ a y • v y
    freeSymmetric D F u lu x + drift F u du x =
      a x • ((-(1/2:ℝ)) • l x + (D^2/2) • v x) := by
  dsimp only
  unfold freeSymmetric drift
  simp only [partialDeriv_exp (hF.differentiable (by simp) _),laplacian_exp hF]
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul]
  have he₁ : (∑ i, (partialDeriv i F x * Real.exp (F x)) • dv i x) = ∑ i, (Real.exp (F x)*partialDeriv i F x) • dv i x := by
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have he₂ : (∑ i,partialDeriv i F x*(Real.exp (F x)*partialDeriv i F x)) = Real.exp (F x)*(∑ i,partialDeriv i F x^2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [he₁,he₂]
  module

end MolecularGround

