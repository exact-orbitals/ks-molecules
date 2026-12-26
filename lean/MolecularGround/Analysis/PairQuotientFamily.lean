module
public import MolecularGround.Analysis.PairQuotientGrid
public import MolecularGround.Analysis.PairCharacteristicConvergence
open Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- The quotient of a germ by its integrating factor has Laurent-log coefficients that are smooth in
the angles. The coefficients are finite convolutions, and the radius depends on the point. -/
theorem exists_pairQuotientFamily {m : ℕ} {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (j i : ℕ) (τ : ℝ) {V : Set (Config m×Config 1)} (hV : IsOpen V)
    (hnp : V⊆pairNonparallel m) (c : ℕ → Config m×Config 1→PairLogPolynomial)
    (K : ℕ) (hcS : ∀ n,PairLogSmooth V (c n))
    (hcK : ∀ n a,a∈V → (c n a).totalDegree≤K)
    (hcG : ∀ a∈V,PairGeometric (fun n=>c n a)) :
    ∃ F : (Config m×Config 1)→LaurentLogSeries ℂ,
      (∀ a,(F a).lower=-(i:ℤ) ∧ (F a).logDegree=K) ∧
      (∀ n k,ContDiffOn ℝ ∞ (fun a=>(F a).coeff n k) V) ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R →
        (F a).eval t = pairCharacteristicSum D d τ (fun n=>c n a) t/
          (pairPhysicalFactor D d j i a t:ℂ) := by
  classical
  let I := PairQuotientIndex K
  let b : I → ℕ → Config m×Config 1→ℂ := fun v n a=>(c n a).coeff (pairLogMonomial v.1 v.2.1)
  let h : I→(Config m×Config 1)×ℝ→ℂ := fun v=>pairQuotientLogMultiplier D d j i τ (pairQuotientIndexNat v)
  let l : I→ℕ := fun v=>v.2.2
  have hK (v : I) : l v≤K := by exact Nat.le_of_lt_succ v.2.2.isLt
  have hb (a : Config m×Config 1) (ha : a∈V) (v : I) : ScalarGeometric (fun n=>b v n a) :=
    (hcG a ha).coeff _
  have hh (a : Config m×Config 1) (ha : a∈V) (v : I) : AnalyticAt ℝ (h v) (a,0) :=
    pairQuotientLogMultiplier_analyticAt hD hd j i τ _ (hnp ha)
  let F : (Config m×Config 1)→LaurentLogSeries ℂ := fun a=>
    if ha : a∈V then pairFiniteLaurentSeries b h l (-(i:ℤ)) K hK a (hb a ha) (hh a ha)
    else ⟨-(i:ℤ),K,fun _ _=>0,fun _ _ _=>rfl,0,le_rfl,1,zero_lt_one,by simp⟩
  refine ⟨F,fun a=>?_,fun n k a ha=>?_,fun a ha=>?_⟩
  · by_cases ha : a∈V <;> simp [F,ha,pairFiniteLaurentSeries]
  · apply ContDiffAt.contDiffWithinAt
    have he : (fun a=>(F a).coeff n k)=ᶠ[𝓝 a] pairFiniteLaurentCoeff b h l n k := by
      filter_upwards [hV.mem_nhds ha] with x hx
      simp [F,hx,pairFiniteLaurentSeries]
    exact (pairFiniteLaurentCoeff_smooth b h l
      (fun v n=>(hcS n (pairLogMonomial v.1 v.2.1) a ha).contDiffAt (hV.mem_nhds ha))
      (hh a ha) n k).congr_of_eventuallyEq he
  · obtain ⟨R,hR,he⟩ := pairFiniteLaurentSeries_eval b h l (-(i:ℤ)) K hK a (hb a ha) (hh a ha)
    obtain ⟨A,hA,B,hB,hG⟩ := hcG a ha
    let S := min R (min (1/(2*B)) (d/D))
    refine ⟨S,lt_min hR (lt_min (by positivity) (div_pos hd hD)),fun t ht htS=>?_⟩
    have htR := htS.trans_le (min_le_left _ _)
    have htD := htS.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hBt : B*t<1 := by
      have htB := htS.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h := (lt_div_iff₀ (by positivity : 0<2*B)).1 htB
      nlinarith [mul_pos hB ht]
    have hs := pairGerm_hasSum (fun n=>c n a) (fun n=>hcK n a ha) hA.le hB hG ht.le hBt
      (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t)
    have hsum : pairCharacteristicSum D d τ (fun n=>c n a) t =
      ∑ x∈Finset.range (K+1),∑ y∈Finset.range (K+1),
        ((pairCharacteristicInnerLog D d τ t)^x*(pairCharacteristicOuterLog D d τ t)^y) •
          pairGermCoeff (fun n=>c n a) x y t := by
      simpa only [pairCharacteristicSum,pairCharacteristicTerm,Complex.real_smul,Complex.ofReal_pow] using hs.tsum_eq
    have hb' (v : I) : pairPowerSum (fun n=>b v n a) t =
        pairGermCoeff (fun n=>c n a) v.1 v.2.1 t := by
      simp only [pairPowerSum,pairGermCoeff,Complex.real_smul,Complex.ofReal_pow,b]
    rw [show F a=pairFiniteLaurentSeries b h l (-(i:ℤ)) K hK a (hb a ha) (hh a ha) by simp [F,ha]]
    unfold LaurentLogSeries.eval
    rw [he t ht htR, pairQuotientUnit_mul hD hd j i a ht htD,hsum]
    simp only [hb',h,l,pairQuotientLogMultiplier,pairQuotientIndexNat,Complex.real_smul,Complex.ofReal_pow]
    congr 1
    convert pairQuotientGrid_sum K (Real.log t:ℂ) ((τ-Real.log (1-D*t/d):ℝ):ℂ)
      (pairQuotientUnit D d j i (a,t):ℂ) (fun x y=>pairGermCoeff (fun n=>c n a) x y t) using 1
    simp [pairCharacteristicInnerLog,pairCharacteristicOuterLog,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_sub]
end MolecularGround
