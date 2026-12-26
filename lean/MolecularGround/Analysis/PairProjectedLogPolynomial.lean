module
public import MolecularGround.Analysis.PairPhasePole
public import MolecularGround.Analysis.PairLogDegree
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

def pairLogEval (l₀ l₁ : ℝ) (p : PairLogPolynomial) : ℂ :=
  MvPolynomial.eval ![(l₀:ℂ),(l₁:ℂ)] p

/-- The logarithmic polynomial carrying one scalar coefficient. -/
def LogCoefficient.logPoly {m q : ℕ} (F : LogCoefficient m q)
    (k : Fin 2) (X : Config m) (a : Fin F.size) : PairLogPolynomial :=
  ∑ p : Fin (F.logDegree+1), MvPolynomial.C (F.coeff a p X) * MvPolynomial.X k^(p:ℕ)

lemma LogCoefficient.eval_logPoly {m q : ℕ} (F : LogCoefficient m q)
    (k : Fin 2) (l₀ l₁ : ℝ) (X : Config m) (a : Fin F.size) :
    pairLogEval l₀ l₁ (F.logPoly k X a)=F.factor (if k=0 then l₀ else l₁) X a := by
  fin_cases k <;> simp [pairLogEval,LogCoefficient.logPoly,LogCoefficient.factor,Complex.real_smul,mul_comm]

lemma integrable_complex_inner_memLp {f g : R3→ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun y=>inner ℂ (f y) (g y) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with y hy hz
  rw [hy,hz]

lemma integral_complex_inner_sum {ι : Type*} (s : Finset ι) (φ : R3→ℂ)
    (hφ : MemLp φ 2 volume) (f : ι→R3→ℂ) (hf : ∀ a∈s,MemLp (f a) 2 volume)
    (c : ι→ℂ) :
    ∫ y,inner ℂ (φ y) (∑ a∈s,c a*f a y) =
      ∑ a∈s,c a*(∫ y,inner ℂ (φ y) (f a y)) := by
  change (∫ y, (∑ a∈s,c a*f a y)*star (φ y))=∑ a∈s,c a*(∫ y, f a y*star (φ y))
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [show (fun y=>c a*f a y*star (φ y))=fun y=>c a*(f a y*star (φ y)) from funext fun y=>by ring,
      integral_const_mul]
  · intro a ha
    have h := integrable_complex_inner_memLp hφ ((hf a ha).const_mul (c a))
    exact h

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Projection on a bound state, in two independent logarithmic
variables. The coefficients are finite space-vector projections. -/
def SecondExpansion.projectedLogPoly (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (j J : ℕ) (X : Config m) (U : Config 1) : PairLogPolynomial :=
  ∑ a : Fin (A.F j).size, (A.F j).logPoly 1 X a *
    ∑ b : Fin (E.F ⟨j,a⟩ J).size, (E.F ⟨j,a⟩ J).logPoly 0 U b *
      MvPolynomial.C (∫ y,inner ℂ (φ y) ((E.F ⟨j,a⟩ J).space b (oneConfig y)))

lemma SecondExpansion.projectedLogPoly_eval (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (j J : ℕ) (l₀ l : ℝ)
    (X : Config m) (U : Config 1) :
    pairLogEval l₀ l (E.projectedLogPoly φ j J X U) =
      ∫ y,inner ℂ (φ y) (E.rawCoeff j J l l₀ X U (oneConfig y)) := by
  unfold projectedLogPoly rawCoeff
  simp only [pairLogEval,map_sum,map_mul,MvPolynomial.eval_C]
  simp_rw [show ∀ a : Fin (A.F j).size, MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] ((A.F j).logPoly 1 X a)=(A.F j).factor l X a from
    fun a=>by simpa [pairLogEval] using (A.F j).eval_logPoly 1 l₀ l X a]
  simp_rw [show ∀ a : Fin (A.F j).size,∀ b : Fin (E.F ⟨j,a⟩ J).size, MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] ((E.F ⟨j,a⟩ J).logPoly 0 U b)=(E.F ⟨j,a⟩ J).factor l₀ U b from
    fun a b=>by simpa [pairLogEval] using (E.F ⟨j,a⟩ J).eval_logPoly 0 l₀ l U b]
  have hinner (a : Fin (A.F j).size) : MemLp (fun y=>(E.F ⟨j,a⟩ J).value l₀ U (oneConfig y)) 2 volume := by
    simp_rw [LogCoefficient.value_eq]
    exact memLp_finsetSum _ fun b _=>((E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving
      oneConfig.measurePreserving).const_mul _
  rw [integral_complex_inner_sum Finset.univ φ hφ _ (fun a _=>hinner a)]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  simp_rw [LogCoefficient.value_eq]
  symm
  exact integral_complex_inner_sum Finset.univ φ hφ _
    (fun b _=>(E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving oneConfig.measurePreserving) _

end PairConeInitial
end MolecularGround
