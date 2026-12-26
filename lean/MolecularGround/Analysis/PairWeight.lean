module
public import MolecularGround.Analysis.ExteriorWeight
public import MolecularGround.Analysis.MultiExteriorEstimate
public import MolecularGround.Analysis.RelativeRadial
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

def pairWeight (t b s : ℝ) (x : Config 2) : ℝ :=
  weight t s (pos x 0) * weight b s (pos x 1)

lemma pairWeight_pos (t b s : ℝ) (x : Config 2) : 0 < pairWeight t b s x :=
  mul_pos (weight_pos _ _ _) (weight_pos _ _ _)

variable {t b s : ℝ}

lemma partialDeriv_pairWeight (hs : 0 < s) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (i : Fin 2 × Fin 3) (x : Config 2) :
    partialDeriv i (pairWeight t b s) x =
      if i.1 = 0 then partialDeriv i.2 (weight t s) (pos x 0) * weight b s (pos x 1)
      else weight t s (pos x 0) * partialDeriv i.2 (weight b s) (pos x 1) := by
  have h1 := (isBoundedSmooth_weight ht hs).smooth
  have h2 := (isBoundedSmooth_weight hb hs).smooth
  have h1c : ContDiff ℝ ∞ (fun x : Config 2 => weight t s (pos x 0)) := h1.comp (posL 0).contDiff
  have h2c : ContDiff ℝ ∞ (fun x : Config 2 => weight b s (pos x 1)) := h2.comp (posL 1).contDiff
  unfold pairWeight
  rw [partialDeriv_mul (h1c.differentiable (by simp) x) (h2c.differentiable (by simp) x)]
  rw [partialDeriv_comp_pos h1,partialDeriv_comp_pos h2]
  rcases i with ⟨j,k⟩
  fin_cases j <;> simp

lemma isBoundedSmooth_pairWeight (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 < s) :
    IsBoundedSmooth (pairWeight t b s) := by
  have h1 := isBoundedSmooth_weight ht hs
  have h2 := isBoundedSmooth_weight hb hs
  obtain ⟨A,hA⟩ := h1.bounded
  obtain ⟨B,hB⟩ := h2.bounded
  obtain ⟨C,hC⟩ := h1.bounded_deriv
  obtain ⟨D,hD⟩ := h2.bounded_deriv
  have hA0 := (abs_nonneg (weight t s (0:R3))).trans (hA 0)
  have hB0 := (abs_nonneg (weight b s (0:R3))).trans (hB 0)
  have hC0 := (abs_nonneg (partialDeriv (0:Fin 3) (weight t s) 0)).trans (hC 0 0)
  have hD0 := (abs_nonneg (partialDeriv (0:Fin 3) (weight b s) 0)).trans (hD 0 0)
  refine ⟨(h1.smooth.comp (posL 0).contDiff).mul (h2.smooth.comp (posL 1).contDiff),
    ⟨A*B,fun x => ?_⟩,⟨C*B+A*D,fun i x => ?_⟩⟩
  · rw [pairWeight,abs_mul]
    exact mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0
  · rw [partialDeriv_pairWeight hs ht hb]
    split_ifs
    · rw [abs_mul]
      exact (mul_le_mul (hC _ _) (hB _) (abs_nonneg _) hC0).trans (by nlinarith)
    · rw [abs_mul]
      exact (mul_le_mul (hA _) (hD _ _) (abs_nonneg _) hA0).trans (by nlinarith)

lemma sum_sq_partialDeriv_pairWeight_le (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 < s)
    (x : Config 2) :
    ∑ i, partialDeriv i (pairWeight t b s) x ^ 2 ≤
      (t^2+b^2)*pairWeight t b s x^2 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [partialDeriv_pairWeight hs ht hb, one_ne_zero,
    ite_true, ite_false, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_right (sum_sq_partialDeriv_weight_le (t:=t) hs.le (pos x 0))
    (sq_nonneg (weight b s (pos x 1)))
  have h2 := mul_le_mul_of_nonneg_left (sum_sq_partialDeriv_weight_le (t:=b) hs.le (pos x 1))
    (sq_nonneg (weight t s (pos x 0)))
  rw [pairWeight,mul_pow]
  nlinarith

end ExteriorWeight
end MolecularGround
