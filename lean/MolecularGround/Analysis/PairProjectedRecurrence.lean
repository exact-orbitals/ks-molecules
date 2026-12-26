module
public import MolecularGround.Analysis.PairLeadingTransport
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

def SecondExpansion.shiftedLogPoly (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (i n : ℕ) (X : Config m) (U : Config 1) : PairLogPolynomial :=
  E.projectedLogPoly φ (slow.index+n) (slow.index+i) X U

lemma SecondExpansion.doubleCoeff_memLp (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U : Config 1) :
    MemLp (fun y=>E.doubleCoeff i n l₀ l X U (oneConfig y)) 2 volume := by
  unfold doubleCoeff
  apply memLp_finsetSum
  intro a ha
  simp_rw [LogCoefficient.value_eq]
  apply MemLp.const_mul
  exact memLp_finsetSum _ fun b _=>((E.space_memLp _ _ b).comp_measurePreserving oneConfig.measurePreserving).const_mul _

lemma SecondExpansion.shiftedInnerDeriv_memLp (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U : Config 1) :
    MemLp (fun y=>E.shiftedInnerDeriv i n l₀ l X U (oneConfig y)) 2 volume := by
  unfold shiftedInnerDeriv innerLogDeriv LogCoefficient.derivValue
  apply memLp_finsetSum
  intro a ha
  apply MemLp.const_mul
  exact memLp_finsetSum _ fun b _=>((E.space_memLp _ _ b).comp_measurePreserving oneConfig.measurePreserving).const_mul _

lemma SecondExpansion.shiftedOuterDeriv_memLp (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U : Config 1) :
    MemLp (fun y=>E.shiftedOuterDeriv i n l₀ l X U (oneConfig y)) 2 volume := by
  unfold shiftedOuterDeriv outerLogDeriv
  apply memLp_finsetSum
  intro a ha
  simp_rw [LogCoefficient.value_eq]
  apply MemLp.const_mul
  exact memLp_finsetSum _ fun b _=>((E.space_memLp _ _ b).comp_measurePreserving oneConfig.measurePreserving).const_mul _

lemma integral_inner_add {φ f g : R3→ℂ} (hφ : MemLp φ 2 volume)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ y,inner ℂ (φ y) (f y+g y)) =
      (∫ y,inner ℂ (φ y) (f y))+(∫ y,inner ℂ (φ y) (g y)) := by
  simp_rw [inner_add_right]
  exact integral_add (integrable_complex_inner_memLp hφ hf) (integrable_complex_inner_memLp hφ hg)

lemma integral_inner_real_smul (φ f : R3→ℂ) (a : ℝ) :
    (∫ y,inner ℂ (φ y) (a • f y))=a • (∫ y,inner ℂ (φ y) (f y)) := by
  change (∫ y, ((a:ℂ)*f y)*star (φ y))=(a:ℂ)*(∫ y,f y*star (φ y))
  simp only [mul_assoc,integral_const_mul]

def SecondExpansion.shiftedTransportPoly (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (i n : ℕ) (X : Config m) (U : Config 1) : PairLogPolynomial :=
  let c := fun k=>E.shiftedLogPoly φ i k X U
  (slow.rate:ℂ) • (((n:ℂ)-i) • c n+pderiv 0 (c n))+
    (if 0<n then (D:ℂ) • (-((slow.index+n-1:ℕ):ℂ) • c (n-1)+pderiv 1 (c (n-1))) else 0)+
    ∑ k∈Finset.range (n-1),(pairCrossCoeff X U (n-k-1):ℂ) • c k

lemma SecondExpansion.shiftedTransportPoly_eval (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) (U : Config 1) :
    pairLogEval l₀ l (E.shiftedTransportPoly φ i n X U) =
      ∫ y,inner ℂ (φ y) (E.shiftedTransport i n l₀ l X U (oneConfig y)) := by
  let f (k : ℕ) (y : R3) := E.doubleCoeff i k l₀ l X U (oneConfig y)
  let g (k : ℕ) (y : R3) := E.shiftedInnerDeriv i k l₀ l X U (oneConfig y)
  let h (k : ℕ) (y : R3) := E.shiftedOuterDeriv i k l₀ l X U (oneConfig y)
  have hf : ∀ k,MemLp (f k) 2 volume := fun k=>E.doubleCoeff_memLp i k l₀ l X U
  have hg : ∀ k,MemLp (g k) 2 volume := fun k=>E.shiftedInnerDeriv_memLp i k l₀ l X U
  have hh : ∀ k,MemLp (h k) 2 volume := fun k=>E.shiftedOuterDeriv_memLp i k l₀ l X U
  let p (y : R3) := slow.rate • ((n-(i:ℝ)) • f n y+g n y)
  let q : R3→ℂ := if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • f (n-1)+h (n-1)) else 0
  let r (y : R3) := ∑ k∈Finset.range (n-1), (pairCrossCoeff X U (n-k-1):ℝ) • f k y
  have hp : MemLp p 2 volume := ((hf n).const_smul ((n:ℝ)-i) |>.add (hg n)).const_smul slow.rate
  have hq : MemLp q 2 volume := by
    by_cases hn : 0<n
    ·  simpa only [q,if_pos hn,Pi.smul_apply,Pi.add_apply] using (((hf (n-1)).const_smul (-((slow.index+n-1:ℕ):ℝ))).add (hh (n-1))).const_smul D
    · simp [q,hn]
  have hr : MemLp r 2 volume := memLp_finsetSum _ fun k _=>(hf k).const_smul (pairCrossCoeff X U (n-k-1))
  have hqpoint (y : R3) : q y = (if 0<n then D • ((-((slow.index+n-1:ℕ):ℝ)) • f (n-1) y+h (n-1) y) else 0) := by by_cases hn : 0<n <;> simp [q,hn]
  have hrhs : (∫ y,inner ℂ (φ y) (E.shiftedTransport i n l₀ l X U (oneConfig y))) = ∫ y,inner ℂ (φ y) ((p+q) y+r y) := by
    apply integral_congr_ae
    filter_upwards with y
    unfold shiftedTransport
    rw [Pi.add_apply,hqpoint]
    rfl
  rw [hrhs]
  rw [integral_inner_add hφ (hp.add hq) hr]
  simp only [Pi.add_apply]
  rw [integral_inner_add hφ hp hq]
  have hef (k : ℕ) : pairLogEval l₀ l (E.shiftedLogPoly φ i k X U)=∫ y,inner ℂ (φ y) (f k y) :=
    E.projectedLogPoly_eval φ hφ _ _ l₀ l X U
  have heg (k : ℕ) : pairLogEval l₀ l (pderiv 0 (E.shiftedLogPoly φ i k X U))=∫ y,inner ℂ (φ y) (g k y) :=
    E.projectedLogPoly_innerDeriv φ hφ _ _ l₀ l X U
  have heh (k : ℕ) : pairLogEval l₀ l (pderiv 1 (E.shiftedLogPoly φ i k X U))=∫ y,inner ℂ (φ y) (h k y) :=
    E.projectedLogPoly_outerDeriv φ hφ _ _ l₀ l X U
  unfold shiftedTransportPoly
  simp only [pairLogEval, map_add,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
  simp only [pairLogEval] at hef heg heh
  simp only [hef,heg,heh]
  have hp' : (∫ y,inner ℂ (φ y) (p y))=(slow.rate:ℂ)*(((n:ℂ)-i)*(∫ y,inner ℂ (φ y) (f n y))+(∫ y,inner ℂ (φ y) (g n y))) := by
    unfold p
    rw [integral_inner_real_smul]
    have ha := integral_inner_add hφ ((hf n).const_smul ((n:ℝ)-i)) (hg n)
    simp only [Pi.smul_apply] at ha
    rw [ha,integral_inner_real_smul]
    simp [Complex.real_smul] <;> ring
  have hr' : (∫ y,inner ℂ (φ y) (r y))=∑ k∈Finset.range (n-1),(pairCrossCoeff X U (n-k-1):ℂ)*(∫ y,inner ℂ (φ y) (f k y)) := by
    unfold r
    simpa only [Complex.real_smul] using integral_complex_inner_sum (Finset.range (n-1)) φ hφ f (fun k _=>hf k) (fun k=>(pairCrossCoeff X U (n-k-1):ℂ))
  rw [hp',hr']
  by_cases hn : 0<n
  · simp only [q,if_pos hn, map_mul,MvPolynomial.eval_C,map_add,hef,heh]
    simp only [Pi.smul_apply,Pi.add_apply]
    rw [integral_inner_real_smul]
    have ha := integral_inner_add hφ ((hf (n-1)).const_smul (-((slow.index+n-1:ℕ):ℝ))) (hh (n-1))
    simp only [Pi.smul_apply] at ha
    rw [ha,integral_inner_real_smul]
    simp [Complex.real_smul] <;> ring
  · simp [q,hn]

end PairConeInitial
end MolecularGround
