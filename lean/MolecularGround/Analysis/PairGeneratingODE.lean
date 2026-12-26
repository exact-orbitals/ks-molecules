module
public import MolecularGround.Analysis.PairGeneratingRelation
public import MolecularGround.Analysis.PairCharacteristicConvergence
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Algebraic combination of the exact summed recurrence and the
characteristic derivative. The two log derivatives cancel, leaving
the first-order transport equation at fixed characteristic τ. -/
theorem pairGeneratingODE (D d τ : ℝ) (c g : ℕ→PairLogPolynomial) (u : ℕ→ℂ)
    (i j₀ : ℕ) {t : ℝ}
    (hD : 0<D) (hd : 0<d) (ht : 0<t) (ht' : t<d/D)
    (hrec : ∀ n : ℕ,
      (d:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n)) =
        g n+(if 0<n then (D:ℂ) • (((j₀+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2) • c k)
    (hder : HasDerivAt (pairCharacteristicSum D d τ c)
      (((d-D*t)*t)⁻¹ • ∑' n,pairCharacteristicTermNumerator D d τ c n t) t)
    (hc : Summable fun n=>‖pairCharacteristicTerm D d τ c n t‖)
    (hn : Summable (pairPowerTerm (fun n : ℕ=>(n:ℂ)*pairLogEval
      (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) (c n)) t))
    (hv : Summable (pairCharacteristicTerm D d τ (fun n=>pderiv 0 (c n)) · t))
    (hw : Summable (pairCharacteristicTerm D d τ (fun n=>pderiv 1 (c n)) · t))
    (hg : Summable (pairCharacteristicTerm D d τ g · t))
    (hu : Summable fun n=>‖pairPowerTerm u t n‖)
    (hconv : Summable (pairPowerTerm (pairCrossConvolution u (fun n=>pairLogEval
      (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) (c n))) t)) :
    ((d-D*t)*t) • deriv (pairCharacteristicSum D d τ c) t+
      (((t:ℂ)^2*pairPowerSum u t)-(D*t*(j₀:ℕ):ℝ)-(d*(i:ℕ):ℝ))*
        pairCharacteristicSum D d τ c t=
      pairCharacteristicSum D d τ g t := by
  let a := pairCharacteristicInnerLog D d τ t
  let b := pairCharacteristicOuterLog D d τ t
  let C := fun n=>pairLogEval a b (c n)
  let V := fun n=>pairLogEval a b (pderiv 0 (c n))
  let W := fun n=>pairLogEval a b (pderiv 1 (c n))
  let G := fun n=>pairLogEval a b (g n)
  have hrec' (n : ℕ) :
      (d:ℂ)*(((n:ℂ)-i)*C n+V n)=G n+
        (if 0<n then (D:ℂ)*(((j₀+n-1:ℕ):ℂ)*C (n-1)-W (n-1)) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2)*C k := by
    have h := congrArg (pairLogEval a b) (hrec n)
    unfold C V W G at *
    simp only [pairLogEval,map_add,map_sub,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,eval_C] at *
    by_cases hn' : 0<n
    · simpa [hn',smul_eq_mul,map_mul,pairLogEval] using h
    · simpa [hn',smul_eq_mul,map_mul,pairLogEval] using h
  have hc' : Summable (pairPowerTerm C t) := hc.of_norm
  have hgen := pairGeneratingRelation C V W G u t d D i j₀ hc hn hv hw hg hu hconv hrec'
  have hnum (n : ℕ) : pairCharacteristicTermNumerator D d τ c n t=
      ((d-D*t:ℝ):ℂ)*pairPowerTerm (fun n=>(n:ℂ)*C n) t n+
        (d:ℂ)*pairPowerTerm V t n+((D*t:ℝ):ℂ)*pairPowerTerm W t n := by
    unfold pairCharacteristicTermNumerator pairPowerTerm C V W
    dsimp only
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  have hsum := (((hn.hasSum.mul_left ((d-D*t:ℝ):ℂ)).add (hv.hasSum.mul_left (d:ℂ))).add
      (hw.hasSum.mul_left ((D*t:ℝ):ℂ))).congr_fun hnum
  have hnumeq : ∑' n,pairCharacteristicTermNumerator D d τ c n t=
      ((d-D*t:ℝ):ℂ)*pairPowerSum (fun n=>(n:ℂ)*C n) t+
        (d:ℂ)*pairPowerSum V t+((D*t:ℝ):ℂ)*pairPowerSum W t := hsum.tsum_eq
  have hgap : 0<d-D*t := by
    have hh := (lt_div_iff₀ hD).1 ht'
    linarith
  rw [hder.deriv,smul_smul, mul_inv_cancel₀ (mul_pos hgap ht).ne',one_smul,hnumeq]
  change _+(_)*pairPowerSum C t=pairPowerSum G t
  push_cast
  linear_combination hgen
end MolecularGround
