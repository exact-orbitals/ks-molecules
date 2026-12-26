module
public import MolecularGround.Analysis.PairTauGrid
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
open Polynomial

/-- Free-log dependence of the characteristic series has bounded
degree on one true radial interval independent of that log. -/
theorem exists_characteristicTauPolynomial (D d : ℝ) (c : ℕ→PairLogPolynomial)
    (K : ℕ) (hK : ∀ n,(c n).totalDegree≤K) (hG : PairGeometric c) :
    ∃ R>0,∀ t,0<t → t<R → ∃ p : Polynomial ℂ,p.natDegree≤2*K ∧
      ∀ τ : ℝ,pairCharacteristicSum D d τ c t=p.eval (τ:ℂ) := by
  obtain ⟨A,hA,B,hB,hc⟩ := hG
  refine ⟨1/(2*B),by positivity,fun t ht htR=>?_⟩
  have hBt : B*t<1 := by
    have h := (lt_div_iff₀ (by positivity : 0<2*B)).1 htR
    nlinarith [mul_pos hB ht]
  let s : Polynomial ℂ := Polynomial.X-Polynomial.C (Real.log (1-D*t/d):ℂ)
  let r : Polynomial ℂ := Polynomial.X+Polynomial.C ((Real.log t-Real.log (1-D*t/d):ℝ):ℂ)
  have hs : s.natDegree≤1 := by
    dsimp [s]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hr : r.natDegree≤1 := by
    dsimp [r]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  let p : Polynomial ℂ := ∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
    Polynomial.C (pairGermCoeff c a b t)*r^a*s^b
  refine ⟨p,?_,fun τ=>?_⟩
  · dsimp [p]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro b hb
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have h1 : (r^a).natDegree≤a := by
      have hh : (r^a).natDegree≤a*r.natDegree := Polynomial.natDegree_pow_le
      exact hh.trans (by simpa using Nat.mul_le_mul_left a hr)
    have h2 : (s^b).natDegree≤b := by
      have hh : (s^b).natDegree≤b*s.natDegree := Polynomial.natDegree_pow_le
      exact hh.trans (by simpa using Nat.mul_le_mul_left b hs)
    have hh := Polynomial.natDegree_mul_le (p:=Polynomial.C (pairGermCoeff c a b t)*r^a) (q:=s^b)
    have hc' := Polynomial.natDegree_C_mul_le (pairGermCoeff c a b t) (r^a)
    omega
  · have h := pairGerm_hasSum c hK hA.le hB hc ht.le hBt
      (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t)
    have hsum : pairCharacteristicSum D d τ c t =
        ∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
        ((pairCharacteristicInnerLog D d τ t)^a*(pairCharacteristicOuterLog D d τ t)^b) • pairGermCoeff c a b t := by
      simpa only [pairCharacteristicSum,pairCharacteristicTerm,Complex.real_smul,Complex.ofReal_pow] using h.tsum_eq
    rw [hsum]
    change _ = (Polynomial.evalRingHom (τ:ℂ)) p
    dsimp only [p]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    change _ = Polynomial.eval (τ:ℂ) _
    simp [r,s,pairCharacteristicInnerLog,pairCharacteristicOuterLog,Complex.ofReal_add,Complex.ofReal_sub]
    ring

/-- Dividing by the physical factor, which is independent of τ, leaves
the same degree bound. -/
theorem exists_quotientTauPolynomial {m : ℕ} (D d : ℝ) (j i : ℕ)
    (a : Config m×Config 1) (c : ℕ→PairLogPolynomial)
    (K : ℕ) (hK : ∀ n,(c n).totalDegree≤K) (hG : PairGeometric c) :
    ∃ R>0,∀ t,0<t → t<R → ∃ p : Polynomial ℂ,p.natDegree≤2*K ∧
      ∀ τ : ℝ,pairCharacteristicSum D d τ c t/(pairPhysicalFactor D d j i a t:ℂ)=p.eval (τ:ℂ) := by
  obtain ⟨R,hR,h⟩ := exists_characteristicTauPolynomial D d c K hK hG
  refine ⟨R,hR,fun t ht htR=>?_⟩
  obtain ⟨p,hp,he⟩ := h t ht htR
  refine ⟨Polynomial.C (↑(pairPhysicalFactor D d j i a t):ℂ)⁻¹*p,
    (Polynomial.natDegree_C_mul_le _ _).trans hp,fun τ=>?_⟩
  rw [he]
  simp [div_eq_mul_inv,mul_comm]

end MolecularGround
