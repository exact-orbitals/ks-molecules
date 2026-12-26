module
public import MolecularGround.Analysis.PairConeRebase
public import MolecularGround.Analysis.ConeTests
open Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {m q : ℕ} {C : Set (Config m)} {X : Config m}

/-- The second partial derivative formula only requires smoothness near the
evaluation point. -/
lemma laplacian_eq_sum_partialDeriv_at {f : Config m → ℂ}
    (hf : ContDiffAt ℝ ∞ f X) :
    Δ f X = ∑ i, partialDeriv i (partialDeriv i f) X := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold MolecularGround.partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

/-- On an open cone, finite sums of smooth functions commute with the
Laplacian at every point of the cone. -/
lemma laplacian_sum_on {ι : Type*} {I : Finset ι} {f : ι → Config m → ℂ}
    (hC : IsOpen C) (hX : X∈C) (hf : ∀ j∈I, ContDiffOn ℝ ∞ (f j) C) :
    Δ (fun Y => ∑ j∈I, f j Y) X = ∑ j∈I, Δ (f j) X := by
  have hs : ContDiffOn ℝ ∞ (fun Y => ∑ j∈I, f j Y) C := ContDiffOn.sum hf
  rw [laplacian_eq_sum_partialDeriv_at (hs.contDiffAt (hC.mem_nhds hX))]
  have he (j : ι) (hj : j∈I) : Δ (f j) X =
      ∑ i, partialDeriv i (partialDeriv i (f j)) X :=
    laplacian_eq_sum_partialDeriv_at ((hf j hj).contDiffAt (hC.mem_nhds hX))
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j hj => (he j hj).symm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv i (fun Y => ∑ j∈I, f j Y) =ᶠ[𝓝 X]
      (fun Y => ∑ j∈I, partialDeriv i (f j) Y) := by
    filter_upwards [hC.mem_nhds hX] with Y hY
    exact partialDeriv_sum (fun j hj => ((hf j hj).contDiffAt
      (hC.mem_nhds hY)).differentiableAt (by simp)) i
  rw [partialDeriv,h1.fderiv_eq]
  change partialDeriv i (fun Y => ∑ j∈I, partialDeriv i (f j) Y) X = _
  exact partialDeriv_sum (fun j hj => ((contDiffOn_partialDeriv hC (hf j hj) i).contDiffAt
    (hC.mem_nhds hX)).differentiableAt (by simp)) i

lemma partialDeriv_mul_complex_const {f : Config m → ℂ} (hf : DifferentiableAt ℝ f X)
    (c : ℂ) (i : Fin m × Fin 3) :
    partialDeriv i (fun Y => f Y * c) X = partialDeriv i f X * c := by
  simp only [partialDeriv,fderiv_mul_const hf,smul_apply,smul_eq_mul]
  ring

lemma laplacian_mul_complex_const_on {f : Config m → ℂ}
    (hC : IsOpen C) (hX : X∈C) (hf : ContDiffOn ℝ ∞ f C) (c : ℂ) :
    Δ (fun Y => f Y*c) X = Δ f X*c := by
  rw [laplacian_eq_sum_partialDeriv_at ((hf.mul contDiffOn_const).contDiffAt (hC.mem_nhds hX)),
    laplacian_eq_sum_partialDeriv_at (hf.contDiffAt (hC.mem_nhds hX)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : partialDeriv i (fun Y => f Y*c) =ᶠ[𝓝 X]
      (fun Y => partialDeriv i f Y*c) := by
    filter_upwards [hC.mem_nhds hX] with Y hY
    exact partialDeriv_mul_complex_const ((hf.contDiffAt (hC.mem_nhds hY)).differentiableAt (by simp)) c i
  rw [partialDeriv,he.fderiv_eq]
  change partialDeriv i (fun Y => partialDeriv i f Y*c) X = _
  exact partialDeriv_mul_complex_const (((contDiffOn_partialDeriv hC hf i).contDiffAt
    (hC.mem_nhds hX)).differentiableAt (by simp)) c i

/-- Scalar radial/angular derivative contributions of the outer tag operator;
the multipole is deliberately kept separate because it depends on the pair. -/
def tagDifferential (D : ℝ) (p : ℕ) (f : Config m → ℂ) (X : Config m) : ℂ :=
  (if p=1 then D • (‖X‖⁻¹ • fderiv ℝ f X X +
    ((3*(m:ℝ)-1)/(2*‖X‖)) • f X) else 0) -
  if p=2 then (1/2:ℝ) • Δ f X else 0

lemma tagOperator_eq_differential (mol : Molecule) (D : ℝ) (p : ℕ)
    (y : Fin q → R3) (f : Config m → ℂ) (X : Config m) :
    mol.tagOperator D p y f X =
      mol.tagMultipole (p-1) X y • f X + tagDifferential D p f X := by
  unfold Molecule.tagOperator tagDifferential
  abel

lemma tagDifferential_sum_mul (D : ℝ) (p : ℕ) {ι : Type*} {I : Finset ι}
    {f : ι → Config m → ℂ} (c : ι → ℂ)
    (hC : IsOpen C) (hX : X∈C) (hf : ∀ j∈I, ContDiffOn ℝ ∞ (f j) C) :
    tagDifferential D p (fun Y => ∑ j∈I, f j Y*c j) X =
      ∑ j∈I, tagDifferential D p (f j) X*c j := by
  have hd (j : ι) (hj : j∈I) : DifferentiableAt ℝ (f j) X :=
    ((hf j hj).contDiffAt (hC.mem_nhds hX)).differentiableAt (by simp)
  have hder : fderiv ℝ (fun Y => ∑ j∈I, f j Y*c j) X X =
      ∑ j∈I, fderiv ℝ (f j) X X*c j := by
    rw [fderiv_fun_sum (A:=fun j Y => f j Y*c j) (fun j hj => (hd j hj).mul (differentiableAt_const _))]
    simp only [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [fderiv_mul_const (hd j hj),smul_apply,smul_eq_mul]
      ring
  have hΔ : Δ (fun Y => ∑ j∈I, f j Y*c j) X =
      ∑ j∈I, Δ (f j) X*c j := by
    rw [laplacian_sum_on hC hX (fun j hj => (hf j hj).mul contDiffOn_const)]
    exact Finset.sum_congr rfl fun j hj => laplacian_mul_complex_const_on hC hX (hf j hj) (c j)
  unfold tagDifferential
  rw [hder,hΔ]
  split_ifs with hp1 hp2 <;>
    simp [Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      add_mul,sub_mul,mul_assoc]

end MolecularGround
