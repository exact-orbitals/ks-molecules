module
public import MolecularGround.Analysis.ScalarAngular
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma angularRotation_partial_comm {f : E → H} (hf : ContDiff ℝ ∞ f)
    (i j k : ι) (x : E) :
    partialDeriv k (angularRotation i j f) x =
      angularRotation i j (partialDeriv k f) x +
      (if i=k then (1:ℝ) else 0) • partialDeriv j f x -
      (if j=k then (1:ℝ) else 0) • partialDeriv i f x := by
  rw [angularRotation_partial hf]
  unfold angularRotation
  rw [partialDeriv_comm hf k j,partialDeriv_comm hf k i]

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma angularRotation_sum {κ : Type*} {s : Finset κ} {f : κ → E → H}
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (i j : ι) (x : E) :
    angularRotation i j (fun y => ∑ k ∈ s, f k y) x =
      ∑ k ∈ s, angularRotation i j (f k) x := by
  unfold angularRotation
  rw [partialDeriv_sum (fun k hk => (hf k hk).differentiable (by simp) x),
      partialDeriv_sum (fun k hk => (hf k hk).differentiable (by simp) x)]
  simp only [Finset.smul_sum,Finset.sum_sub_distrib]

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

end MolecularGround

namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

lemma angular_sum_delta (f : ι → H) (j : ι) :
    (∑ k, (if k=j then (1:ℝ) else 0) • f k) = f j := by
  classical
  have he : ∀ k, (if k=j then (1:ℝ) else 0) • f k = if k=j then f k else 0 := by
    intro k; split <;> simp
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end MolecularGround
