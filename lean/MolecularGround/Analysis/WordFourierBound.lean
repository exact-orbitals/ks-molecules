module
public import MolecularGround.Analysis.LocalL2Arithmetic
public import MolecularGround.Analysis.LocalWordEquation
public import MolecularGround.Analysis.SchwartzSobolevLimit
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma l2NormOn_finset_sum_le {κ : Type*} (v : κ → EuclideanSpace ℝ ι → ℂ) (s : Finset κ)
    (hv : ∀ i ∈ s, MemLp (v i) 2 volume) :
    l2NormOn Set.univ (∑ i ∈ s, v i) ≤ ∑ i ∈ s, l2NormOn Set.univ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2NormOn]
  | insert i s his ih =>
    rw [Finset.sum_insert his,Finset.sum_insert his]
    have hs : ∀ j ∈ s, MemLp (v j) 2 volume := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have hin := hv i (Finset.mem_insert_self _ _)
    have hmem (t : Finset κ) (ht : ∀ j ∈ t, MemLp (v j) 2 volume) : MemLp (∑ i ∈ t, v i) 2 volume := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        rw [Finset.sum_insert hj]
        exact (ht j (Finset.mem_insert_self _ _)).add (ih fun k hk => ht k (Finset.mem_insert_of_mem hk))
    have hm := hmem s hs
    exact (l2NormOn_add_le (hin.restrict _) (hm.restrict _)).trans
      (add_le_add (le_refl _) (ih hs))

lemma partialWord_append (w v : List ι) (f : EuclideanSpace ℝ ι → ℂ) :
    partialWord (w++v) f = partialWord w (partialWord v f) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append,partialWord,ih]

lemma lapPower_isTest {f : EuclideanSpace ℝ ι → ℂ} (hf : IsTest f) (m : ℕ) :
    IsTest (lapPower m f) := by
  induction m generalizing f with
  | zero => exact hf
  | succ m ih => exact ih hf.laplacian

lemma lapPower_comm_partialWord {f : EuclideanSpace ℝ ι → ℂ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (w : List ι) :
    lapPower m (partialWord w f) = partialWord w (lapPower m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [lapPower]
    rw [← partialWord_laplacian hf, ih (contDiff_laplacian hf)]

lemma lapPower_sum_words_bound {f : EuclideanSpace ℝ ι → ℂ} (hf : IsTest f) (m : ℕ)
    {D : ℝ} (hD : 0 ≤ D)
    (hder : ∀ v : List ι, v.length=2*m → l2NormOn Set.univ (partialWord v f) ≤ D) :
    l2NormOn Set.univ (lapPower m f) ≤ (Fintype.card ι : ℝ)^m*D := by
  induction m generalizing f with
  | zero => simpa [lapPower,partialWord] using hder [] (by simp)
  | succ m ih =>
    rw [lapPower_succ_outer]
    let G := lapPower m f
    have hG := lapPower_isTest hf m
    have he : Δ G = ∑ i : ι, partialDeriv i (partialDeriv i G) := by
      funext x
      rw [laplacian_eq_sum_partialDeriv hG.smooth,Finset.sum_apply]
    rw [show lapPower m f = G from rfl,he]
    apply (l2NormOn_finset_sum_le _ _
      (fun i hi => ((hG.partialDeriv i).partialDeriv i).memLp)).trans
    have hs (i : ι) (hi : i ∈ Finset.univ) :
        l2NormOn Set.univ (partialDeriv i (partialDeriv i G)) ≤ (Fintype.card ι : ℝ)^m*D := by
      change l2NormOn Set.univ (partialWord [i,i] G) ≤ _
      rw [← lapPower_comm_partialWord hf.smooth]
      exact ih (hf.partialWord [i,i]) (fun v hv => by
        rw [← partialWord_append]
        exact hder (v++[i,i]) (by simp [hv]; omega))
    calc
      _ ≤ ∑ i : ι, (Fintype.card ι : ℝ)^m*D := Finset.sum_le_sum hs
      _ = _ := by simp [pow_succ]; ring

/-- Uniform Fourier graph norm bound expressed solely with finite Cartesian derivative words. -/
theorem exists_test_word_evaluation_bound :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ ι → ℂ), IsTest f →
      ∀ D : ℝ, 0 ≤ D →
      (∀ w : List ι, w.length ≤ 2*m → l2NormOn Set.univ (partialWord w f) ≤ D) →
      ∀ x, ‖f x‖ ≤ C*D := by
  let m := Module.finrank ℝ (EuclideanSpace ℝ ι)+1
  have hm : (Module.finrank ℝ (EuclideanSpace ℝ ι):ℝ) < 4*m := by
    change (Module.finrank ℝ (EuclideanSpace ℝ ι):ℝ) < 4*((Module.finrank ℝ (EuclideanSpace ℝ ι):ℕ)+1:ℕ)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℝ (EuclideanSpace ℝ ι))]
  obtain ⟨A,hA,hest⟩ := exists_evaluation_bound m hm
  refine ⟨m,A*(1+(Fintype.card ι : ℝ)^m),by positivity,fun f hf D hD hword x => ?_⟩
  have he := hest f hf x
  have h0 := hword [] (by simp)
  change l2NormOn Set.univ f ≤ D at h0
  have h1 := lapPower_sum_words_bound hf m hD (fun v hv => hword v (le_of_eq hv))
  simp only [l2NormOn,Measure.restrict_univ] at h0 h1
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add h0 h1) hA).trans_eq (by ring))

end MolecularGround
