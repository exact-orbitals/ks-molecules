module

public import MolecularGround.Analysis.SobolevSmoothRepresentative

/-!
# Cartesian derivative words and the Leibniz rule

All terms of the product differentiation are indexed by distributing each derivative
between the two factors. Repeated indices are counted with their correct multiplicity.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every distribution of the letters of a derivative word between two factors. -/
def splitWord : List ι → List (List ι × List ι)
  | [] => [([],[])]
  | i::w =>
    (splitWord w).map (fun p => (i::p.1,p.2)) ++
      (splitWord w).map (fun p => (p.1,i::p.2))

lemma splitWord_length_add {w : List ι} {p : List ι × List ι} (hp : p ∈ splitWord w) :
    p.1.length+p.2.length = w.length := by
  induction w generalizing p with
  | nil => simp [splitWord] at hp; subst p; simp
  | cons i w ih =>
    simp only [splitWord,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;> simp only [List.length_cons] <;>
      have h := ih hp <;> omega

/-- Classical product rule for complex functions of real Cartesian coordinates. -/
lemma partialDeriv_mul_complex {f g : EuclideanSpace ℝ ι → ℂ}
    {x : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : ι) :
    partialDeriv i (fun y => f y*g y) x =
      f x * partialDeriv i g x + partialDeriv i f x * g x := by
  change partialDeriv i (f*g) x = _
  rw [partialDeriv, fderiv_mul hf hg]
  simp [partialDeriv,smul_eq_mul,mul_comm]

lemma contDiff_partialWord {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∀ w : List ι, ContDiff ℝ ∞ (partialWord w f)
  | [] => hf
  | i::w => contDiff_partialDeriv (contDiff_partialWord hf w) i

private lemma contDiff_list_sum (v : List (EuclideanSpace ℝ ι → ℂ))
    (h : ∀ f ∈ v, ContDiff ℝ ∞ f) : ContDiff ℝ ∞ v.sum := by
  induction v with
  | nil => exact contDiff_const
  | cons f v ih =>
    simp only [List.sum_cons]
    exact (h f (List.mem_cons_self)).add (ih fun g hg => h g (List.mem_cons_of_mem f hg))

private lemma partialDeriv_list_sum (v : List (EuclideanSpace ℝ ι → ℂ))
    (h : ∀ f ∈ v, ContDiff ℝ ∞ f) (i : ι) :
    partialDeriv i v.sum = (v.map (partialDeriv i)).sum := by
  induction v with
  | nil => funext x; simp [partialDeriv]
  | cons f v ih =>
    simp only [List.sum_cons,List.map_cons]
    have hf := h f List.mem_cons_self
    have hv := contDiff_list_sum v (fun g hg => h g (List.mem_cons_of_mem f hg))
    funext x
    have he := partialDeriv_add ((hf.differentiable (by simp)) x)
      ((hv.differentiable (by simp)) x) i
    rw [show partialDeriv i (f+v.sum) x = partialDeriv i f x+partialDeriv i v.sum x from he]
    rw [ih (fun g hg => h g (List.mem_cons_of_mem f hg))]
    rfl

/-- The exact product derivative expansion. -/
theorem partialWord_mul {f g : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List ι) :
    partialWord w (fun x => f x*g x) =
      ((splitWord w).map (fun p x => partialWord p.1 f x * partialWord p.2 g x)).sum := by
  induction w with
  | nil => simp [splitWord,partialWord]
  | cons i w ih =>
    rw [partialWord,ih,partialDeriv_list_sum _ (fun q hq => ?_) i]
    · simp only [splitWord,List.map_append,List.map_map,List.sum_append,Function.comp_def,partialWord]
      have hpoint (p : List ι × List ι) :
          partialDeriv i (fun x => partialWord p.1 f x * partialWord p.2 g x) =
            (fun x => partialDeriv i (partialWord p.1 f) x * partialWord p.2 g x) +
              (fun x => partialWord p.1 f x * partialDeriv i (partialWord p.2 g) x) := by
        funext x
        rw [partialDeriv_mul_complex ((contDiff_partialWord hf p.1).differentiable (by simp) x)
          ((contDiff_partialWord hg p.2).differentiable (by simp) x)]
        simp [add_comm]
      simp only [hpoint]
      generalize splitWord w = l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        abel
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
      exact (contDiff_partialWord hf p.1).mul (contDiff_partialWord hg p.2)

end MolecularGround
