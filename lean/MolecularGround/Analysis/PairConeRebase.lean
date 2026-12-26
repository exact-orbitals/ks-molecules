module
public import MolecularGround.Analysis.PairConeInitial
public import MolecularGround.Analysis.RebaseConeCoefficient
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {m q : ℕ}

/-- The weak formal equation only uses the germ of each tag term on the
open cone, so re-expressing it there preserves the exact equation. -/
lemma tagOperator_congr_nhds (mol : Molecule) {D : ℝ} {p : ℕ}
    {y : Fin q → R3} {f g : Config m → ℂ} {X : Config m} (h : f =ᶠ[𝓝 X] g) :
    mol.tagOperator D p y f X = mol.tagOperator D p y g X := by
  rw [Molecule.tagOperator,Molecule.tagOperator,h.fderiv_eq,
    (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,h.eq_of_nhds]

namespace PairConeInitial
variable {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

lemma value_vanishes_sum {q : ℕ} {κ : Type*} (s : Finset κ) (u : κ → Config q → ℂ)
      (k : Fin q) (hzero : ∀ i∈s, VanishesWhen k 0 (u i))
      (hmem : ∀ i∈s, MemLp (u i) 2 volume) :
      VanishesWhen k 0 (fun y => ∑ i∈s, u i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold VanishesWhen
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hzero_i := hzero i (Finset.mem_insert_self i s)
    have hmem_i := hmem i (Finset.mem_insert_self i s)
    have hz_s := ih (fun a ha => hzero a (Finset.mem_insert_of_mem ha))
      (fun a ha => hmem a (Finset.mem_insert_of_mem ha))
    have hm_s := memLp_finsetSum s fun a ha => hmem a (Finset.mem_insert_of_mem ha)
    exact hzero_i.add hz_s hmem_i hm_s

lemma value_vanishes (A : PairConeInitial mol D L C) (j : ℕ) (l : ℝ)
    (X : Config m) (k : Fin 2) : VanishesWhen k 0 ((A.F j).value l X) := by
  obtain ⟨w,hw,hH⟩ := (A.regular j).weight
  let u (i : Fin (A.F j).size) (y : Config 2) := (A.F j).factor l X i * (A.F j).space i y
  have hzero (i : Fin (A.F j).size) : VanishesWhen k 0 (u i) :=
    (A.zero j k i).const_mul ((A.F j).factor l X i)
  have hm (i : Fin (A.F j).size) : MemLp (u i) 2 volume := by
    obtain ⟨_,g,l',h2,_⟩ := hH i
    exact h2.hasH1Gradient.memLp.const_mul _
  have h_eq : (A.F j).value l X = fun y => ∑ i,u i y := funext ((A.F j).value_eq l X)
  rw [h_eq]
  exact value_vanishes_sum Finset.univ u k (fun i _ => hzero i) (fun i _ => hm i)

/-- Rebase a selected pair expansion so every supplied spanning function is
an evaluation of that order, with all formal equations, zeros and
exchange properties unchanged. -/
theorem exists_rebase (A : PairConeInitial mol D L C) (hC : IsDirectionCone C) :
    ∃ B : PairConeInitial mol D L C,
      (∀ j i, ∃ l X, X ∈ C ∧ (B.F j).space i = (A.F j).value l X ∧
        (B.F j).factor l X = Pi.single i 1) ∧
      ∀ j l X, X ∈ C  →  (B.F j).value l X = (A.F j).value l X := by
  choose G hG hval heq using fun j => (A.regular j).exists_value_rebase
  refine ⟨⟨G,A.phase,A.phase_norm,hG,?_,?_,?_,?_,?_,?_⟩,hval,heq⟩
  · intro i J l η hη X hX
    have h := A.equation i J l η hη X hX
    dsimp only at h ⊢
    simp only [Finset.sum_empty,sub_zero,Int.ofNat_zero,zero_sub] at h ⊢
    rw [← h]
    apply integral_congr_ae
    filter_upwards with y
    have hterm (j : ℕ) :
        seriesTerm (tagExponent mol 2 D) (-j) (fun l X => (G j).value l X y) l
          =ᶠ[𝓝 X] seriesTerm (tagExponent mol 2 D) (-j)
            (fun l X => (A.F j).value l X y) l := by
      filter_upwards [hC.isOpen.mem_nhds hX] with Y hY
      simp only [seriesTerm,heq j _ Y hY]
    rw [(hterm J).eq_of_nhds]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    exact tagOperator_congr_nhds mol (hterm j)
  · intro j k i
    obtain ⟨l,X,hX,he,-⟩ := hval j i
    rw [he]
    exact A.value_vanishes j l X k
  · intro j i
    obtain ⟨l,X,hX,he,-⟩ := hval j i
    rw [he]
    exact A.value_exchange j l X
  · intro X hX
    rw [heq 0 0 X hX]
    exact A.first_localized X hX
  · intro X hX l
    rw [heq 0 l X hX,heq 0 0 X hX,A.first_logfree X hX l]
  · obtain ⟨X,hX,hn⟩ := A.first_nonzero
    exact ⟨X,hX,by rw [heq 0 0 X hX];exact hn⟩

end PairConeInitial
end MolecularGround
