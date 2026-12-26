module
public import MolecularGround.Analysis.PairFamilyAlgebra
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma allWordSplits_right_le (w : List E) (ab : List E×List E)
    (hab : ab∈allWordSplits w) : ab.2.length≤w.length := by
  induction w generalizing ab with
  | nil=>
    simp [allWordSplits] at hab
    subst ab
    simp
  | cons v w ih=>
    simp only [allWordSplits,List.mem_flatMap] at hab
    obtain ⟨ab',h',h⟩ := hab
    have hlen := ih ab' h'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp <;> omega

/-- Smooth reparameterization of any fixed finite-dimensional angular
space preserves geometric bounds on every fixed word. The coefficients
of the chain rule are derivatives of the one fixed map, not of n. -/
theorem ScalarFamilyGrowth.comp_frame {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {ι : Type*} [Fintype ι]
    (b : ι→F) (L : ι→F→L[ℝ]ℝ)
    (hframe : ∀ y : F,y=∑ a,L a y • b a)
    {g : E→F} (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    {f : ℕ→F→ℂ} (hf : ScalarFamilyGrowth V f) :
    ScalarFamilyGrowth U (fun n x=>f n (g x)) := by
  refine ⟨fun n=>(hf.1 n).comp hg hmap,fun x hx w=>?_⟩
  induction hlen : w.length using Nat.strong_induction_on generalizing w f with
  | ind len ih=>
    cases hw : w.reverse with
    | nil=>
      have he : w=[] := by simpa using congrArg List.reverse hw
      subst w
      exact hf.2 (g x) (hmap hx) []
    | cons v us=>
      have he : w=us.reverse++[v] := by
        rw [←List.reverse_reverse w,hw,List.reverse_cons]
      rw [he] at hlen ⊢
      let α (a : ι) (y : E) : ℂ := (L a (fderiv ℝ g y v):ℂ)
      let f' (a : ι) (n : ℕ) (z : F) : ℂ := fderiv ℝ (f n) z (b a)
      have hα (a : ι) : ContDiffOn ℝ ∞ (α a) U := by
        have hd : ContDiffOn ℝ ∞ (fun y=>fderiv ℝ g y v) U :=
          (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((L a).contDiff.comp_contDiffOn hd)
      have hf' (a : ι) : ScalarFamilyGrowth V (f' a) := hf.directional hV _
      have hcomp (a : ι) (n : ℕ) : ContDiffOn ℝ ∞ (fun y=>f' a n (g y)) U :=
        ((hf' a).1 n).comp hg hmap
      have hder (n : ℕ) : Set.EqOn
          (scalarComplexWord [v] (fun y=>f n (g y)))
          (fun y=>∑ a,α a y*f' a n (g y)) U := by
        intro y hy
        change fderiv ℝ (f n ∘ g) y v=_
        have hg' := (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
        have hf' := ((hf.1 n).contDiffAt (hV.mem_nhds (hmap hy))).differentiableAt (by simp)
        rw [fderiv_comp y hf' hg',ContinuousLinearMap.comp_apply]
        conv_lhs => rw [hframe (fderiv ℝ g y v)]
        simp only [map_sum,map_smul,α,f',Complex.real_smul]
      have hsmall (a : ι) (u : List E) (hu : u.length≤us.reverse.length) :
          ScalarGeometric (fun n=>scalarComplexWord u (fun y=>f' a n (g y)) x) := by
        apply ih u.length ?_ (hf' a) u rfl
        simp only [List.length_append,List.length_singleton] at hlen
        omega
      have hprod (a : ι) : ScalarGeometric
          (fun n=>scalarComplexWord us.reverse (fun y=>α a y*f' a n (g y)) x) := by
        have hsum (xs : List (List E×List E))
            (hxs : ∀ ab∈xs,ab.2.length≤us.reverse.length) :
            ScalarGeometric (fun n=>scalarWordProducts xs (α a) (fun y=>f' a n (g y)) x) := by
          induction xs with
          | nil=>exact ScalarGeometric.const 0
          | cons ab xs ih' =>
            exact ((ScalarGeometric.const _).mul
              (hsmall a ab.2 (hxs ab (by simp)))).add
              (ih' (fun ab hab=>hxs ab (by simp [hab])))
        convert hsum (allWordSplits us.reverse) (fun ab hab=>allWordSplits_right_le _ _ hab) using 1
        funext n
        exact scalarComplexWord_mul hU _ (hα a) (hcomp a n) x hx
      have hsum := ScalarGeometric.finset_sum Finset.univ
        (fun a n=>scalarComplexWord us.reverse (fun y=>α a y*f' a n (g y)) x)
        (fun a _=>hprod a)
      convert hsum using 1
      funext n
      rw [scalarComplexWord_append]
      rw [scalarComplexWord_congrOn hU _ (hder n) hx]
      exact scalarComplexWord_finset_sum hU _ _ _ (fun a _=>(hα a).mul (hcomp a n)) x hx

theorem PairFamilyGrowth.comp_frame {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {ι : Type*} [Fintype ι]
    (b : ι→F) (L : ι→F→L[ℝ]ℝ)
    (hframe : ∀ y : F,y=∑ a,L a y • b a)
    {g : E→F} (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    {f : ℕ→F→PairLogPolynomial} (hf : PairFamilyGrowth V f) :
    PairFamilyGrowth U (fun n x=>f n (g x)) := by
  have hf' := hf
  obtain ⟨K,_,hK,_⟩ := hf'
  exact PairFamilyGrowth.of_scalar hU _ K (fun n x hx=>hK n _ (hmap hx))
    (fun m=>ScalarFamilyGrowth.comp_frame hU hV b L hframe hg hmap (hf.coeff hV m))

end MolecularGround
