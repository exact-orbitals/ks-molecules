module
public import MolecularGround.Analysis.PairDerivativeForcingGeometric
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

def PairGeometric (c : ℕ → PairLogPolynomial) : Prop :=
  ∃ A>0, ∃ B>0, ∀ n, pairLogNorm (c n) ≤ A*B^n

def ScalarGeometric (c : ℕ → ℂ) : Prop :=
  ∃ A>0, ∃ B>0, ∀ n, ‖c n‖ ≤ A*B^n

lemma PairGeometric.add {c g : ℕ → PairLogPolynomial} (hc : PairGeometric c)
    (hg : PairGeometric g) : PairGeometric (fun n => c n + g n) := by
  obtain ⟨A,hA,B,hB,hc⟩ := hc
  obtain ⟨C,hC,D,hD,hg⟩ := hg
  refine ⟨A+C,by positivity,max B D,hB.trans_le (le_max_left _ _),fun n=>?_⟩
  refine (pairLogNorm_add_le _ _).trans ?_
  have h1 := (hc n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hB.le (le_max_left B D) n) hA.le)
  have h2 := (hg n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hD.le (le_max_right B D) n) hC.le)
  rw [add_mul]
  exact add_le_add h1 h2

lemma PairGeometric.zero : PairGeometric (fun _ => 0) := by
  refine ⟨1,by norm_num,1,by norm_num,fun n=>?_⟩
  simp [pairLogNorm]

lemma PairGeometric.neg {c : ℕ → PairLogPolynomial} (hc : PairGeometric c) :
    PairGeometric (fun n => -c n) := by
  obtain ⟨A,hA,B,hB,hc⟩ := hc
  refine ⟨A,hA,B,hB,fun n=>?_⟩
  have h := pairLogNorm_smul_le (-1:ℂ) (c n)
  simp only [neg_one_smul,norm_neg,norm_one,one_mul] at h
  exact h.trans (hc n)

lemma PairGeometric.sub {c g : ℕ → PairLogPolynomial} (hc : PairGeometric c)
    (hg : PairGeometric g) : PairGeometric (fun n => c n - g n) := by
  simpa only [sub_eq_add_neg] using hc.add hg.neg

lemma PairGeometric.shiftedConvolution {c : ℕ → PairLogPolynomial} {u : ℕ → ℂ}
    (hc : PairGeometric c) (hu : ScalarGeometric u) :
    PairGeometric (fun n => -(∑ k∈Finset.range (n-1),u (n-k-1) • c k)) := by
  obtain ⟨A,hA,B,hB,hc⟩ := hc
  obtain ⟨U,hU,R,hR,hu⟩ := hu
  refine ⟨A*U,by positivity,2*max 1 (max B R),by positivity,?_⟩
  exact pairLogNorm_shiftedConvolution_geometric u c hA.le hB hU.le hR hc hu

lemma pairLogRecurrence_geometric_of_growth (c g : ℕ→PairLogPolynomial) (d D : ℂ)
    (hd : d≠0) (r i : ℕ) (u : ℕ→ℂ) (K : ℕ)
    (hK : ∀ n,(c n).totalDegree≤K) (hg : PairGeometric g) (hu : ScalarGeometric u)
    (hrec : ∀ n > i,
      (d*((n:ℂ)-i)) • c n+d • pderiv 0 (c n) =
      g n+D • (((r+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) -
        ∑ k∈Finset.range (n-1),u (n-k-1) • c k) : PairGeometric c := by
  obtain ⟨A,hA,B,hB,hg⟩ := hg
  obtain ⟨C,hC,E,hE,hu⟩ := hu
  exact pairLogRecurrence_geometric c g d D hd r i u K hK hA.le hC.le
    (hB.le.trans (le_max_left B E))
    (fun n=>(hg n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB.le (le_max_left B E) n) hA.le))
    (fun n=>(hu n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hE.le (le_max_right B E) n) hC.le)) hrec
end MolecularGround

namespace MolecularGround
open MvPolynomial

end MolecularGround

namespace MolecularGround
open MvPolynomial

lemma PairGeometric.finset_sum {ι : Type*} (s : Finset ι)
    (c : ι→ℕ→PairLogPolynomial) (h : ∀ j∈s,PairGeometric (c j)) :
    PairGeometric (fun n=>∑ j∈s,c j n) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using PairGeometric.zero
  | @insert j s hj ih=>
    simpa only [Finset.sum_insert hj] using (h j (Finset.mem_insert_self _ _)).add
      (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))

end MolecularGround
