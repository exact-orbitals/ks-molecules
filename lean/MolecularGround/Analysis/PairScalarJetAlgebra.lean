module
public import MolecularGround.Analysis.PairFamilyJets
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ScalarFamilyGrowth (U : Set E) (f : ℕ → E → ℂ) : Prop :=
  (∀ n,ContDiffOn ℝ ∞ (f n) U) ∧
    ∀ x∈U,∀ w : List E,ScalarGeometric (fun n=>scalarComplexWord w (f n) x)

lemma scalarComplexWord_append (w u : List E) (f : E → ℂ) :
    scalarComplexWord (w++u) f = scalarComplexWord w (scalarComplexWord u f) := by
  induction w with
  | nil=>rfl
  | cons v w ih=>rw [List.cons_append,scalarComplexWord,scalarComplexWord,ih]

lemma scalarComplexWord_congrOn {U : Set E} (hU : IsOpen U) (w : List E)
    {f g : E → ℂ} (h : Set.EqOn f g U) :
    Set.EqOn (scalarComplexWord w f) (scalarComplexWord w g) U := by
  induction w with
  | nil=>exact h
  | cons v w ih=>
    intro x hx
    have he : scalarComplexWord w f=ᶠ[𝓝 x] scalarComplexWord w g := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih hy
    simp only [scalarComplexWord,he.fderiv_eq]

lemma scalarComplexWord_finset_sum {U : Set E} (hU : IsOpen U) (w : List E)
    {ι : Type*} (s : Finset ι) (f : ι→E→ℂ)
    (hf : ∀ a∈s,ContDiffOn ℝ ∞ (f a) U) (x : E) (hx : x∈U) :
    scalarComplexWord w (fun y=>∑ a∈s,f a y) x=∑ a∈s,scalarComplexWord w (f a) x := by
  induction w generalizing x with
  | nil=>rfl
  | cons v w ih=>
    have he : scalarComplexWord w (fun y=>∑ a∈s,f a y)=ᶠ[𝓝 x] fun y=>∑ a∈s,scalarComplexWord w (f a) y := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    simp only [scalarComplexWord,he.fderiv_eq]
    rw [fderiv_fun_sum (fun a ha=>((scalarComplexWord_smooth hU w _ (hf a ha)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)),sum_apply]

/-- Ordered Leibniz splits including the assignment with no derivatives
on the first factor. -/
def allWordSplits : List E → List (List E×List E)
  | [] => [([],[])]
  | v::w => (allWordSplits w).flatMap fun ab=>[(v::ab.1,ab.2),(ab.1,v::ab.2)]

def scalarWordProducts (xs : List (List E×List E)) (f g : E→ℂ) (x : E) : ℂ :=
  (xs.map (fun ab=>scalarComplexWord ab.1 f x*scalarComplexWord ab.2 g x)).sum

lemma scalarWordProducts_smooth {U : Set E} (hU : IsOpen U)
    (xs : List (List E×List E)) {f g : E→ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (scalarWordProducts xs f g) U := by
  induction xs with
  | nil=>exact contDiffOn_const
  | cons a xs ih=>
    exact ((scalarComplexWord_smooth hU a.1 _ hf).mul (scalarComplexWord_smooth hU a.2 _ hg)).add ih

lemma scalarWordProducts_deriv {U : Set E} (hU : IsOpen U)
    (xs : List (List E×List E)) {f g : E→ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (v x : E) (hx : x∈U) :
    fderiv ℝ (scalarWordProducts xs f g) x v =
      scalarWordProducts (xs.flatMap fun ab=>[(v::ab.1,ab.2),(ab.1,v::ab.2)]) f g x := by
  induction xs with
  | nil=>
    change (fderiv ℝ (fun _ : E=>(0:ℂ)) x) v=0
    simp
  | cons a xs ih=>
    change fderiv ℝ (fun y=>(scalarComplexWord a.1 f * scalarComplexWord a.2 g) y+
      scalarWordProducts xs f g y) x v=_
    have h1 := ((scalarComplexWord_smooth hU a.1 _ hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h2 := ((scalarComplexWord_smooth hU a.2 _ hg).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_add (h1.mul h2) (((scalarWordProducts_smooth hU xs hf hg).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)),ContinuousLinearMap.add_apply,fderiv_mul h1 h2]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ih]
    simp [scalarWordProducts,scalarComplexWord,add_assoc,mul_comm] <;> ring

lemma scalarComplexWord_mul {U : Set E} (hU : IsOpen U) (w : List E)
    {f g : E→ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (x : E) (hx : x∈U) :
    scalarComplexWord w (fun y=>f y*g y) x = scalarWordProducts (allWordSplits w) f g x := by
  induction w generalizing x with
  | nil=>simp [scalarComplexWord,scalarWordProducts,allWordSplits]
  | cons v w ih=>
    have he : scalarComplexWord w (fun y=>f y*g y)=ᶠ[𝓝 x] scalarWordProducts (allWordSplits w) f g := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    simp only [scalarComplexWord,he.fderiv_eq,allWordSplits]
    exact scalarWordProducts_deriv hU _ hf hg v x hx

lemma ScalarFamilyGrowth.congr {U : Set E} (hU : IsOpen U) {f g : ℕ→E→ℂ}
    (hf : ScalarFamilyGrowth U f) (he : ∀ n,Set.EqOn (g n) (f n) U) : ScalarFamilyGrowth U g := by
  refine ⟨fun n=>(hf.1 n).congr (he n),fun x hx w=>?_⟩
  convert hf.2 x hx w using 1
  funext n
  exact scalarComplexWord_congrOn hU w (he n) hx

lemma ScalarFamilyGrowth.fixed {U : Set E} (hU : IsOpen U) {f : E→ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ScalarFamilyGrowth U (fun _=>f) :=
  ⟨fun _=>hf,fun x hx w=>ScalarGeometric.const _⟩

lemma ScalarFamilyGrowth.finset_sum {U : Set E} (hU : IsOpen U)
    {ι : Type*} (s : Finset ι) (f : ι→ℕ→E→ℂ)
    (hf : ∀ a∈s,ScalarFamilyGrowth U (f a)) :
    ScalarFamilyGrowth U (fun n y=>∑ a∈s,f a n y) := by
  refine ⟨fun n=>ContDiffOn.sum fun a ha=>(hf a ha).1 n,fun x hx w=>?_⟩
  convert ScalarGeometric.finset_sum s (fun a n=>scalarComplexWord w (f a n) x)
    (fun a ha=>(hf a ha).2 x hx w) using 1
  funext n
  exact scalarComplexWord_finset_sum hU w _ _ (fun a ha=>(hf a ha).1 n) x hx

lemma ScalarFamilyGrowth.mul {U : Set E} (hU : IsOpen U) {f g : ℕ→E→ℂ}
    (hf : ScalarFamilyGrowth U f) (hg : ScalarFamilyGrowth U g) :
    ScalarFamilyGrowth U (fun n x=>f n x*g n x) := by
  refine ⟨fun n=>(hf.1 n).mul (hg.1 n),fun x hx w=>?_⟩
  have hs (xs : List (List E×List E)) : ScalarGeometric (fun n=>scalarWordProducts xs (f n) (g n) x) := by
    induction xs with
    | nil=>exact ScalarGeometric.const 0
    | cons a xs ih=>exact ((hf.2 x hx a.1).mul (hg.2 x hx a.2)).add ih
  convert hs (allWordSplits w) using 1
  funext n
  exact scalarComplexWord_mul hU w (hf.1 n) (hg.1 n) x hx

lemma ScalarFamilyGrowth.directional {U : Set E} (hU : IsOpen U) {f : ℕ→E→ℂ}
    (hf : ScalarFamilyGrowth U f) (v : E) :
    ScalarFamilyGrowth U (fun n x=>fderiv ℝ (f n) x v) := by
  refine ⟨fun n=>(scalarComplexWord_smooth hU [v] _ (hf.1 n)),fun x hx w=>?_⟩
  convert hf.2 x hx (w++[v]) using 1
  funext n
  rw [scalarComplexWord_append]
  rfl

end MolecularGround
