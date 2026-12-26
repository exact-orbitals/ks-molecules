module
public import MolecularGround.Analysis.PairLogDegree
open MvPolynomial
open scoped NNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Coefficient sup norm on the finite logarithmic polynomial support. -/
def pairLogNorm (p : PairLogPolynomial) : ℝ :=
  ↑(p.support.sup fun m=>‖p.coeff m‖₊)

lemma pairLogNorm_nonneg (p : PairLogPolynomial) : 0≤pairLogNorm p := by
  unfold pairLogNorm
  positivity

lemma pairLogNorm_coeff_le (p : PairLogPolynomial) (m : Fin 2→₀ℕ) :
    ‖p.coeff m‖≤pairLogNorm p := by
  classical
  by_cases h : m∈p.support
  · exact_mod_cast (Finset.le_sup (f:=fun m=>‖p.coeff m‖₊) h)
  · have hz : p.coeff m=0 := by simpa [mem_support_iff] using h
    rw [hz,norm_zero]
    exact pairLogNorm_nonneg p

lemma pairLogNorm_le_of_coeff (p : PairLogPolynomial) {C : ℝ} (hC : 0≤C)
    (h : ∀ m,‖p.coeff m‖≤C) : pairLogNorm p≤C := by
  let C' : NNReal := ⟨C,hC⟩
  have he : p.support.sup (fun m=>‖p.coeff m‖₊)≤C' := Finset.sup_le fun m _=>by exact_mod_cast h m
  exact_mod_cast he

lemma pairLogNorm_add_le (p q : PairLogPolynomial) : pairLogNorm (p+q)≤pairLogNorm p+pairLogNorm q := by
  apply pairLogNorm_le_of_coeff _ (add_nonneg (pairLogNorm_nonneg _) (pairLogNorm_nonneg _))
  intro m
  rw [MvPolynomial.coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (pairLogNorm_coeff_le p m) (pairLogNorm_coeff_le q m))

lemma pairLogNorm_smul_le (a : ℂ) (p : PairLogPolynomial) : pairLogNorm (a • p)≤‖a‖*pairLogNorm p := by
  apply pairLogNorm_le_of_coeff _ (mul_nonneg (norm_nonneg _) (pairLogNorm_nonneg _))
  intro m
  rw [coeff_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (pairLogNorm_coeff_le p m) (norm_nonneg _)

lemma pairLogNorm_sub_le (p q : PairLogPolynomial) : pairLogNorm (p-q)≤pairLogNorm p+pairLogNorm q := by
  apply pairLogNorm_le_of_coeff _ (add_nonneg (pairLogNorm_nonneg _) (pairLogNorm_nonneg _))
  intro m
  rw [MvPolynomial.coeff_sub]
  exact (norm_sub_le _ _).trans (add_le_add (pairLogNorm_coeff_le p m) (pairLogNorm_coeff_le q m))

lemma pairLogNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι→PairLogPolynomial) :
    pairLogNorm (∑ a∈s,f a)≤∑ a∈s,pairLogNorm (f a) := by
  apply pairLogNorm_le_of_coeff _ (Finset.sum_nonneg fun a _=>pairLogNorm_nonneg _)
  intro m
  rw [MvPolynomial.coeff_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _=>pairLogNorm_coeff_le _ _)

lemma pairMonomial_single_le_degree (m : Fin 2→₀ℕ) (k : Fin 2) :
    m k≤m.sum (fun _ e=>e) := by
  classical
  by_cases hk : k∈m.support
  · exact Finset.single_le_sum (fun a _=>Nat.zero_le (m a)) hk
  · rw [Finsupp.notMem_support_iff.1 hk]
    exact Nat.zero_le _

/-- With logarithmic degree K, its derivative has coefficient norm at
most K times the original. -/
lemma pairLogNorm_pderiv_le {K : ℕ} (p : PairLogPolynomial) (k : Fin 2)
    (hK : p.totalDegree≤K) : pairLogNorm (pderiv k p)≤K*pairLogNorm p := by
  apply pairLogNorm_le_of_coeff _ (mul_nonneg (Nat.cast_nonneg _) (pairLogNorm_nonneg _))
  intro m
  rw [coeff_pderiv,norm_mul]
  by_cases hm : p.coeff (m+Finsupp.single k 1)=0
  · rw [hm,norm_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (pairLogNorm_nonneg _)
  · have hd : (m+Finsupp.single k 1).sum (fun _ e=>e)≤K :=
      (le_totalDegree (mem_support_iff.2 hm)).trans hK
    have hs := pairMonomial_single_le_degree (m+Finsupp.single k 1) k
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hs
    have hk : ((m k+1:ℕ):ℝ)≤K := by exact_mod_cast hs.trans hd
    rw [show (↑(m k):ℂ)+1=((m k+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]
    exact (mul_le_mul (pairLogNorm_coeff_le p _) hk (by positivity) (pairLogNorm_nonneg _)).trans_eq (mul_comm _ _)

/-- The large-index nonresonant operator can be inverted with the sharp
scale of its scalar coefficient, independently of all polynomial supports. -/
lemma pairLogNorm_transport_inverse (p : PairLogPolynomial) (k : Fin 2)
    {K : ℕ} (hK : p.totalDegree≤K) (a b : ℂ)
    (ha : 0<‖a‖) (hab : 2*‖b‖*K≤‖a‖) :
    pairLogNorm p ≤ (2/‖a‖)*pairLogNorm (a • p+b • pderiv k p) := by
  classical
  by_cases hp : p.support.Nonempty
  · obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup _ hp (fun m=>‖p.coeff m‖₊)
    have he : pairLogNorm p=‖p.coeff m‖ := by unfold pairLogNorm; exact congrArg NNReal.toReal hmax
    have h1 : ‖a‖*pairLogNorm p≤pairLogNorm (a • p+b • pderiv k p)+‖b‖*(K*pairLogNorm p) := by
      have h := norm_sub_le ((a • p+b • pderiv k p).coeff m) ((b • pderiv k p).coeff m)
      have hd : (a • p+b • pderiv k p).coeff m-(b • pderiv k p).coeff m=a*p.coeff m := by
        simp [MvPolynomial.coeff_add,coeff_smul,smul_eq_mul]
      rw [hd,norm_mul,←he] at h
      exact h.trans (add_le_add (pairLogNorm_coeff_le _ _) ((pairLogNorm_coeff_le _ _).trans
        ((pairLogNorm_smul_le b _).trans (mul_le_mul_of_nonneg_left (pairLogNorm_pderiv_le p k hK) (norm_nonneg _)))))
    have h2 := mul_le_mul_of_nonneg_right hab (pairLogNorm_nonneg p)
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith
  · have hz : p.support=∅ := Finset.not_nonempty_iff_eq_empty.1 hp
    have he : pairLogNorm p=0 := by simp [pairLogNorm,hz]
    rw [he]
    exact mul_nonneg (div_nonneg (by norm_num) ha.le) (pairLogNorm_nonneg _)

end MolecularGround
