module
public import MolecularGround.Analysis.LocalWordEquation
public import MolecularGround.Analysis.FactorialArithmetic
public import MolecularGround.Analysis.LocalL2Arithmetic
open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma IsTest.complex_mul_left {f W : EuclideanSpace ℝ ι → ℂ}
    (hf : IsTest f) (hW : ContDiff ℝ ∞ W) : IsTest (fun x => W x*f x) := by
  exact ⟨hW.mul hf.smooth,hf.compact.mul_left⟩

lemma l2NormOn_word_source_le
    {z : EuclideanSpace ℝ ι} {R : ℝ}
    {f W : EuclideanSpace ℝ ι → ℂ} (hf : IsTest f) (hW : ContDiff ℝ ∞ W)
    (heq : Set.EqOn (Δ f) (fun x => W x*f x) (ball z R))
    (w : List ι) {M C U P : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hCP : (w.length:ℝ)*C ≤ P/2)
    (hcoeff : ∀ v : List ι, v.length ≤ w.length → ∀ x ∈ ball z R,
      ‖partialWord v W x‖ ≤ M*C^v.length*(v.length.factorial:ℝ))
    (hsol : ∀ v : List ι, v.length ≤ w.length →
      l2NormOn (ball z R) (partialWord v f) ≤ U*P^v.length) :
    l2NormOn (ball z R) (Δ (partialWord w f)) ≤ 2*M*U*P^w.length := by
  let F := fun p : List ι × List ι => fun x => partialWord p.1 W x * partialWord p.2 f x
  have htest (p : List ι × List ι) : IsTest (F p) :=
    (hf.partialWord p.2).complex_mul_left (contDiff_partialWord hW p.1)
  have hmem : ∀ g ∈ (splitWord w).map F, MemLp g 2 (volume.restrict (ball z R)) := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hg
    exact (htest p).memLp.restrict _
  have he := partialWord_equation isOpen_ball hf.smooth hW heq w
  have h1 := l2NormOn_eqOn measurableSet_ball he
  rw [h1]
  apply (l2NormOn_list_sum_le _ hmem).trans
  rw [List.map_map]
  have ht : ∀ p ∈ splitWord w, l2NormOn (ball z R) (F p) ≤
      M*U*(C^p.1.length*(p.1.length.factorial:ℝ)*P^(w.length-p.1.length)) := by
    intro p hp
    have hlen := splitWord_length_add hp
    have hp1 : p.1.length ≤ w.length := by omega
    have hp2 : p.2.length ≤ w.length := by omega
    have hbound := l2NormOn_mul_le measurableSet_ball
      (show 0 ≤ M*C^p.1.length*(p.1.length.factorial:ℝ) by positivity)
      (hcoeff p.1 hp1) ((htest p).memLp.restrict _)
      ((hf.partialWord p.2).memLp.restrict _)
    calc
      _ ≤ _ := hbound
      _ ≤ (M*C^p.1.length*(p.1.length.factorial:ℝ))*(U*P^p.2.length) :=
        mul_le_mul_of_nonneg_left (hsol p.2 hp2) (by positivity)
      _ = _ := by rw [show w.length-p.1.length=p.2.length by omega]; ring
  have hh : ((splitWord w).map (fun p => l2NormOn (ball z R) (F p))).sum ≤
      ((splitWord w).map (fun p => M*U*(C^p.1.length*(p.1.length.factorial:ℝ)*P^(w.length-p.1.length)))).sum := by
    have aux (ps : List (List ι × List ι))
        (hs : ∀ p ∈ ps, p ∈ splitWord w) :
        ((ps).map (fun p => l2NormOn (ball z R) (F p))).sum ≤
          ((ps).map (fun p => M*U*(C^p.1.length*(p.1.length.factorial:ℝ)*P^(w.length-p.1.length)))).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (ht p (hs p List.mem_cons_self))
          (ih fun q hq => hs q (List.mem_cons_of_mem p hq))
    exact aux _ (fun _ h => h)
  apply hh.trans
  rw [splitWord_sum_length w (fun j => M*U*(C^j*(j.factorial:ℝ)*P^(w.length-j)))]
  calc
    _ = M*U*(∑ j ∈ Finset.range (w.length+1), (w.length.choose j:ℝ)*
      (C^j*(j.factorial:ℝ)*P^(w.length-j))) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
    _ ≤ M*U*(2*P^w.length) := mul_le_mul_of_nonneg_left (weighted_binomial_sum_le w.length hC hP hCP) (mul_nonneg hM hU)
    _ = _ := by ring

end MolecularGround
