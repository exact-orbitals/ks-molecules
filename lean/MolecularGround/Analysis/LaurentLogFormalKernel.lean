module
public import MolecularGround.Analysis.LaurentLogDerivative
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homogeneous coefficient equation for an integer power with a
finite logarithmic polynomial has no nonresonant solution. At resonance
the only freedom is its constant logarithmic coefficient. Unlike the
analytic uniqueness argument this works even for divergent formal data. -/
theorem formalLogKernel (a : ℤ) (K : ℕ) (c : ℕ→E)
    (hz : ∀ k,K<k → c k=0)
    (he : ∀ k,(a:ℝ) • c k + (k+1:ℝ) • c (k+1)=0) :
    ∀ k,a≠0 ∨ 0<k → c k=0 := by
  intro k hk
  by_cases ha : a=0
  · subst a
    have hpos : 0<k := hk.resolve_left (not_ne_iff.2 rfl)
    have h := he (k-1)
    have hk' : k-1+1=k := by omega
    have heq : ((k-1:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast hk'
    rw [hk',heq,Int.cast_zero,zero_smul,zero_add] at h
    exact (smul_eq_zero.1 h).resolve_left (by exact_mod_cast (Nat.ne_of_gt hpos))
  · have han : (a:ℝ)≠0 := by exact_mod_cast ha
    by_cases hkK : K<k
    · exact hz k hkK
    have go (j : ℕ) : ∀ k, K+1-k ≤ j → c k=0 := by
      induction j with
      | zero =>
        intro k hk
        exact hz k (by omega)
      | succ j ih =>
        intro k hk
        by_cases h : K<k
        · exact hz k h
        have hnext := ih (k+1) (by omega)
        have h := he k
        rw [hnext,smul_zero,add_zero] at h
        exact (smul_eq_zero.1 h).resolve_left han
    exact go (K+1) k (Nat.sub_le _ _)

namespace LaurentLogSeries
/-- A Laurent-log series that is formally constant has no other coefficient. So the constant that is
added to a termwise primitive is unique. -/
theorem coeff_zero_of_derivativeCoeff_zero (F : LaurentLogSeries E)
    (h : ∀ n k,F.derivativeCoeff n k=0) (n k : ℕ)
    (hk : F.lower+(n:ℤ)≠0 ∨ 0<k) :
    F.coeff n k=0 :=
  formalLogKernel (F.lower+n) F.logDegree (F.coeff n)
    (F.log_zero n) (h n) k hk

end LaurentLogSeries
end MolecularGround
