module
public import MolecularGround.Analysis.PairLeadingConvergence
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

def pairLogMonomial (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

lemma pairLogMonomial_apply_zero (a b : ℕ) : pairLogMonomial a b 0=a := by
  simp [pairLogMonomial]
lemma pairLogMonomial_apply_one (a b : ℕ) : pairLogMonomial a b 1=b := by
  simp [pairLogMonomial]
lemma pairLogMonomial_eta (m : Fin 2→₀ℕ) : pairLogMonomial (m 0) (m 1)=m := by
  ext i
  fin_cases i <;> simp [pairLogMonomial]
lemma pairLogMonomial_coeff_zero {K a b : ℕ} (p : PairLogPolynomial) (hp : p.totalDegree≤K)
    (h : K<a ∨ K<b) : p.coeff (pairLogMonomial a b)=0 := by
  by_contra hz
  have hdeg := (le_totalDegree (mem_support_iff.2 hz)).trans hp
  rcases h with h|h
  · have hh := pairMonomial_single_le_degree (pairLogMonomial a b) 0
    rw [pairLogMonomial_apply_zero] at hh
    omega
  · have hh := pairMonomial_single_le_degree (pairLogMonomial a b) 1
    rw [pairLogMonomial_apply_one] at hh
    omega

/-- The fixed rectangular logarithmic grid, independent of the power
index. This permits all subsequent convergence estimates in a finite
coordinate family without assuming one common polynomial support. -/
lemma pairLogPoly_grid {K : ℕ} (p : PairLogPolynomial) (hp : p.totalDegree≤K) :
    p=∑ a∈Finset.range (K+1), ∑ b∈Finset.range (K+1),
      monomial (pairLogMonomial a b) (p.coeff (pairLogMonomial a b)) := by
  classical
  ext m
  simp only [MvPolynomial.coeff_sum,coeff_monomial]
  by_cases ha : m 0∈Finset.range (K+1)
  · by_cases hb : m 1∈Finset.range (K+1)
    · rw [Finset.sum_eq_single (m 0)]
      · rw [Finset.sum_eq_single (m 1)]
        · simp [pairLogMonomial_eta]
        · intro b hbm hbn
          have hh : pairLogMonomial (m 0) b≠m := by
            intro h; apply hbn; simpa only [pairLogMonomial_apply_zero,pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 1) h
          simp [hh]
        · exact fun h=>False.elim (h hb)
      · intro a ham han
        apply Finset.sum_eq_zero
        intro b hbm
        have hh : pairLogMonomial a b≠m := by
          intro h; apply han; simpa only [pairLogMonomial_apply_zero,pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 0) h
        simp [hh]
      · exact fun h=>False.elim (h ha)
    · have hz : p.coeff m=0 := by
        rw [←pairLogMonomial_eta m]
        exact pairLogMonomial_coeff_zero p hp (Or.inr (by simp at hb; omega))
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro a ham
      apply Finset.sum_eq_zero
      intro b hbm
      have hh : pairLogMonomial a b≠m := by
        intro h; apply hb
        have he : b=m 1 := by simpa only [pairLogMonomial_apply_zero,pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 1) h
        rw [←he]; exact hbm
      simp [hh]
  · have hz : p.coeff m=0 := by
      rw [←pairLogMonomial_eta m]
      exact pairLogMonomial_coeff_zero p hp (Or.inl (by simp at ha; omega))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro a ham
    apply Finset.sum_eq_zero
    intro b hbm
    have hh : pairLogMonomial a b≠m := by
      intro h; apply ha
      have he : a=m 0 := by simpa only [pairLogMonomial_apply_zero,pairLogMonomial_apply_one] using congrArg (fun q : Fin 2→₀ℕ=>q 0) h
      rw [←he]; exact ham
    simp [hh]

lemma pairLogEval_monomial (a b : ℕ) (c : ℂ) (l₀ l : ℝ) :
    pairLogEval l₀ l (monomial (pairLogMonomial a b) c) =
      c*(l₀:ℂ)^a*(l:ℂ)^b := by
  unfold pairLogEval pairLogMonomial
  rw [show (monomial (Finsupp.single (0:Fin 2) a + Finsupp.single 1 b) c) = monomial (Finsupp.single 0 a) c * monomial (Finsupp.single 1 b) 1 by rw [monomial_mul_monomial,mul_one]]
  simp [MvPolynomial.eval_monomial,mul_assoc]

lemma pairLogEval_grid {K : ℕ} (p : PairLogPolynomial) (hp : p.totalDegree≤K) (l₀ l : ℝ) :
    pairLogEval l₀ l p=∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
      p.coeff (pairLogMonomial a b)*(l₀:ℂ)^a*(l:ℂ)^b := by
  conv_lhs => rw [pairLogPoly_grid p hp]
  simp only [pairLogEval,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  exact pairLogEval_monomial a b _ l₀ l
end MolecularGround
