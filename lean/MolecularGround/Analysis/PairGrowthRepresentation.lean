module
public import MolecularGround.Analysis.PairFamilyLogTranslate
public import MolecularGround.Analysis.PairCoordinateInverse
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-log Laurent-index function has a fixed finite weighted
spectator representation with scalar polynomial growth. -/
def GrowthRepresentation (S : Set E) (t : ℝ)
    (f : ℕ→ℝ→ℝ→E→R3→ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι→R3→ℂ)
    (c : ι→ℕ→E→PairLogPolynomial),
    (∀ a,HasWeight t (v a)) ∧ (∀ a,PairFamilyGrowth S (c a)) ∧
    ∀ n l₀ l x,x∈S → f n l₀ l x=ᵐ[volume]
      fun y=>∑ a,pairLogEval l₀ l (c a n x)*v a y

lemma GrowthRepresentation.zero (S : Set E) (t : ℝ) :
    GrowthRepresentation S t (fun _ _ _ _ _=>0) := by
  refine ⟨Fin 0,inferInstance,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,
    fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
  intro n l₀ l x hx
  exact ae_of_all _ fun y=>by simp

lemma GrowthRepresentation.add {S : Set E} {t : ℝ}
    {f g : ℕ→ℝ→ℝ→E→R3→ℂ} (hf : GrowthRepresentation S t f)
    (hg : GrowthRepresentation S t g) :
    GrowthRepresentation S t (fun n l₀ l x y=>f n l₀ l x y+g n l₀ l x y) := by
  obtain ⟨ι,hι,v,c,hv,hc,he⟩ := hf
  obtain ⟨κ,hκ,w,d,hw,hd,he'⟩ := hg
  refine ⟨ι⊕κ,inferInstance,Sum.elim v w,Sum.elim c d,?_,?_,?_⟩
  · intro a; cases a with
    | inl a=>exact hv a
    | inr a=>exact hw a
  · intro a; cases a with
    | inl a=>exact hc a
    | inr a=>exact hd a
  · intro n l₀ l x hx
    filter_upwards [he n l₀ l x hx,he' n l₀ l x hx] with y hy hy'
    rw [hy,hy']
    simp [Fintype.sum_sum_type]

lemma GrowthRepresentation.finset_sum {S : Set E} {t : ℝ}
    {κ : Type*} (s : Finset κ) (f : κ→ℕ→ℝ→ℝ→E→R3→ℂ)
    (hf : ∀ a∈s,GrowthRepresentation S t (f a)) :
    GrowthRepresentation S t (fun n l₀ l x y=>∑ a∈s,f a n l₀ l x y) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using GrowthRepresentation.zero S t
  | insert a s ha ih=>
    simpa only [Finset.sum_insert ha] using (hf a (by simp)).add
      (ih (fun b hb=>hf b (by simp [hb])))

lemma GrowthRepresentation.shiftGuard {S : Set E} (hS : IsOpen S) {t : ℝ}
    {f : ℕ→ℝ→ℝ→E→R3→ℂ} (hf : GrowthRepresentation S t f) (s : ℕ) :
    GrowthRepresentation S t (fun n l₀ l x y=>if s≤n then f (n-s) l₀ l x y else 0) := by
  obtain ⟨ι,hι,v,c,hv,hc,he⟩ := hf
  refine ⟨ι,hι,v,fun a n x=>if s≤n then c a (n-s) x else 0,hv,
    fun a=>(hc a).shiftGuard hS s,?_⟩
  intro n l₀ l x hx
  by_cases hn : s≤n
  · simpa only [ite_eq_left hn] using he (n-s) l₀ l x hx
  · exact ae_of_all _ fun y=>by simp [hn,pairLogEval]

/-- The scalar projection of a represented source is the
evaluation of a polynomial family with all-word geometric bounds. -/
theorem GrowthRepresentation.project {S : Set E} (hS : IsOpen S) {t : ℝ} (ht : 0≤t)
    {f : ℕ→ℝ→ℝ→E→R3→ℂ} (hf : GrowthRepresentation S t f)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) :
    ∃ p : ℕ→E→PairLogPolynomial,PairFamilyGrowth S p ∧
      ∀ n l₀ l x,x∈S → pairLogEval l₀ l (p n x)=∫ y,inner ℂ (φ y) (f n l₀ l x y) := by
  obtain ⟨ι,hι,v,c,hv,hc,he⟩ := hf
  let p := fun n x=>∑ a : ι,MvPolynomial.C (∫ y,inner ℂ (φ y) (v a y))*c a n x
  have hp : PairFamilyGrowth S p := PairFamilyGrowth.finset_sum hS Finset.univ _
    (fun a _=>(PairFamilyGrowth.constPoly hS _).mul hS (hc a))
  refine ⟨p,hp,fun n l₀ l x hx=>?_⟩
  have heq : (∫ y,inner ℂ (φ y) (f n l₀ l x y)) =
      ∫ y,inner ℂ (φ y) (∑ a,pairLogEval l₀ l (c a n x)*v a y) := by
    apply integral_congr_ae
    filter_upwards [he n l₀ l x hx] with y hy
    rw [hy]
  rw [heq,integral_complex_inner_sum Finset.univ φ hφ v (fun a _=>(hv a).memLp ht)]
  simp only [p,pairLogEval,map_sum,map_mul,MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun a _=>mul_comm _ _

end MolecularGround
