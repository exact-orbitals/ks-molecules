module
public import MolecularGround.Analysis.PairQuotientLogMultiplier
open Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

abbrev PairQuotientIndex (K : ℕ) := Fin (K+1) × Fin (K+1) × Fin (K+1)

def pairQuotientIndexNat {K : ℕ} (v : PairQuotientIndex K) : ℕ×ℕ×ℕ := (v.1,v.2.1,v.2.2)

lemma pairQuotientGrid_sum (K : ℕ) (l w q : ℂ) (G : ℕ→ℕ→ℂ) :
    (∑ v : PairQuotientIndex K,
      l^(v.2.2:ℕ)*(q*(v.1.val.choose v.2.2.val:ℂ)*w^(v.1.val-v.2.2.val+v.2.1.val)*G v.1 v.2.1)) =
    q * (∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),(w+l)^a*w^b*G a b) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  rw [←Fin.sum_univ_eq_sum_range (fun a : ℕ=>q*(∑ b∈Finset.range (K+1),(w+l)^a*w^b*G a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  rw [←Fin.sum_univ_eq_sum_range (fun b : ℕ=>q*((w+l)^(a:ℕ)*w^b*G a b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [add_comm w l,pairQuotient_binomial K a (by omega),←Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

end MolecularGround
