module
public import MolecularGround.Analysis.PairWordJets
open Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A directly usable coefficient-wise version of the all-word bounds:
each derivative is the ordinary scalar derivative of the
logarithmic monomial coefficient. -/
lemma pairLogWord_coeff {U : Set E} (hU : IsOpen U) (K : ℕ) (w : List E)
    (p : E → PairLogPolynomial) (hp : ∀ x∈U,(p x).totalDegree ≤ K)
    (m : Fin 2→₀ℕ) :
    Set.EqOn (fun x=>(pairLogWord K w p x).coeff m)
      (scalarComplexWord w (fun x=>(p x).coeff m)) U := by
  induction w with
  | nil=>intro x hx; rfl
  | cons v w ih=>
    intro x hx
    change (pairLogDirectional K v (pairLogWord K w p) x).coeff m=_
    rw [pairLogDirectional_coeff hU K v _ (pairLogWord_degree hU K w p hp) hx]
    have he : (fun y=>(pairLogWord K w p y).coeff m)=ᶠ[𝓝 x]
      scalarComplexWord w (fun y=>(p y).coeff m) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    unfold pairLogDirectionalCoeff
    rw [he.fderiv_eq]
    rfl

lemma PairGeometric.coeff {c : ℕ → PairLogPolynomial} (h : PairGeometric c)
    (m : Fin 2→₀ℕ) : ScalarGeometric (fun n=>(c n).coeff m) := by
  obtain ⟨A,hA,B,hB,h⟩ := h
  exact ⟨A,hA,B,hB,fun n=>(pairLogNorm_coeff_le _ _).trans (h n)⟩

lemma ScalarGeometric.const (z : ℂ) : ScalarGeometric (fun _=>z) :=
  ⟨‖z‖+1,by positivity,1,by norm_num,fun n=>by simp⟩

lemma ScalarGeometric.mul {f g : ℕ → ℂ} (hf : ScalarGeometric f)
    (hg : ScalarGeometric g) : ScalarGeometric (fun n=>f n*g n) := by
  obtain ⟨A,hA,B,hB,hf⟩ := hf
  obtain ⟨C,hC,D,hD,hg⟩ := hg
  refine ⟨A*C,by positivity,B*D,by positivity,fun n=>?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hf n) (hg n) (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)

lemma ScalarGeometric.add {f g : ℕ → ℂ} (hf : ScalarGeometric f)
    (hg : ScalarGeometric g) : ScalarGeometric (fun n=>f n+g n) := by
  obtain ⟨A,hA,B,hB,hf⟩ := hf
  obtain ⟨C,hC,D,hD,hg⟩ := hg
  refine ⟨A+C,by positivity,max B D,by positivity,fun n=>?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((hf n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hB.le (le_max_left B D) n) hA.le))
    ((hg n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hD.le (le_max_right B D) n) hC.le))

lemma ScalarGeometric.finset_sum {ι : Type*} (s : Finset ι) (f : ι→ℕ→ℂ)
    (hf : ∀ a∈s,ScalarGeometric (f a)) :
    ScalarGeometric (fun n=>∑ a∈s,f a n) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using ScalarGeometric.const 0
  | insert a s ha ih=>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun b hb=>hf b (by simp [hb])))

lemma PairGeometric.of_coefficients (c : ℕ → PairLogPolynomial) (K : ℕ)
    (hc : ∀ n,(c n).totalDegree ≤ K)
    (h : ∀ a b : ℕ,ScalarGeometric (fun n=>(c n).coeff (pairLogMonomial a b))) :
    PairGeometric c := by
  classical
  have hb (a b : ℕ) : PairGeometric (fun n=>monomial (pairLogMonomial a b) ((c n).coeff (pairLogMonomial a b))) := by
    obtain ⟨A,hA,B,hB,h⟩ := h a b
    refine ⟨A,hA,B,hB,fun n=>?_⟩
    apply pairLogNorm_le_of_coeff _ (by positivity)
    intro m
    rw [coeff_monomial]
    split_ifs
    · exact h n
    · simp only [norm_zero]
      positivity
  have hg := PairGeometric.finset_sum (Finset.range (K+1))
    (fun a n=>∑ b∈Finset.range (K+1),monomial (pairLogMonomial a b) ((c n).coeff (pairLogMonomial a b)))
    (fun a _=>PairGeometric.finset_sum (Finset.range (K+1)) _ (fun b _=>hb a b))
  convert hg using 1
  funext n
  exact pairLogPoly_grid _ (hc n)

/-- Family growth can be checked via scalar monomial derivatives instead
of differentiating a polynomial-valued map in an infinite type. -/
def PairFamilyGrowth (U : Set E) (c : ℕ → E → PairLogPolynomial) : Prop :=
  ∃ K : ℕ, (∀ n,PairLogSmooth U (c n)) ∧
    (∀ n x,x∈U → (c n x).totalDegree ≤ K) ∧
    ∀ x∈U,∀ w : List E, PairGeometric (fun n=>pairLogWord K w (c n) x)

theorem pairFamilyGrowth_iff_coefficients {U : Set E} (hU : IsOpen U)
    (c : ℕ → E → PairLogPolynomial) :
    PairFamilyGrowth U c ↔ ∃ K : ℕ, (∀ n,PairLogSmooth U (c n)) ∧
      (∀ n x,x∈U → (c n x).totalDegree ≤ K) ∧
      ∀ x∈U,∀ w : List E,∀ m : Fin 2→₀ℕ,
        ScalarGeometric (fun n=>scalarComplexWord w (fun y=>(c n y).coeff m) x) := by
  constructor
  · rintro ⟨K,hs,hK,hg⟩
    refine ⟨K,hs,hK,fun x hx w m=>?_⟩
    convert (hg x hx w).coeff m using 1
    funext n
    exact (pairLogWord_coeff hU K w (c n) (hK n) m hx).symm
  · rintro ⟨K,hs,hK,hg⟩
    refine ⟨K,hs,hK,fun x hx w=>?_⟩
    apply PairGeometric.of_coefficients _ K (fun n=>pairLogWord_degree hU K w _ (hK n) x hx)
    intro a b
    convert hg x hx w (pairLogMonomial a b) using 1
    funext n
    exact pairLogWord_coeff hU K w (c n) (hK n) _ hx

end MolecularGround
