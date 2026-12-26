module
public import MolecularGround.Analysis.PairFamilyComposition
public import MolecularGround.Analysis.PairUnitRecurrence
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- The physical angular domain has an explicit finite coordinate frame.
Restriction to unit directions is a single smooth map independent of n. -/
theorem PairFamilyGrowth.unit {m : ℕ} {C : Set (Config m)}
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    {c : ℕ → Config m×Config 1 → PairLogPolynomial}
    (hc : PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1))) c) :
    PairFamilyGrowth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun n x=>c n (pairUnit x.1,pairUnit x.2)) := by
  let S := C ×ˢ ({0}ᶜ:Set (Config 1))
  have hS : IsOpen S := hC.isOpen.prod isClosed_singleton.isOpen_compl
  let ι := (Fin m×Fin 3) ⊕ (Fin 1×Fin 3)
  let b : ι → Config m×Config 1 := Sum.elim (fun a=>(EuclideanSpace.single a 1,0))
    (fun a=>(0,EuclideanSpace.single a 1))
  let L : ι → (Config m×Config 1) →L[ℝ]ℝ := Sum.elim
    (fun a=>(EuclideanSpace.proj a).comp (ContinuousLinearMap.fst ℝ (Config m) (Config 1)))
    (fun a=>(EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ (Config m) (Config 1)))
  have hframe (x : Config m×Config 1) : x=∑ a,L a x • b a := by
    rw [Fintype.sum_sum_type]
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (Config m) (Config 1)) x =
        (ContinuousLinearMap.fst ℝ (Config m) (Config 1))
          ((∑ a : Fin m×Fin 3,L (Sum.inl a) x • b (Sum.inl a))+
           ∑ a : Fin 1×Fin 3,L (Sum.inr a) x • b (Sum.inr a))
      rw [map_add,map_sum,map_sum]
      simp [L,b]
      ext a
      simp [Finset.sum_apply,Pi.single_apply]
    · change (ContinuousLinearMap.snd ℝ (Config m) (Config 1)) x =
        (ContinuousLinearMap.snd ℝ (Config m) (Config 1))
          ((∑ a : Fin m×Fin 3,L (Sum.inl a) x • b (Sum.inl a))+
           ∑ a : Fin 1×Fin 3,L (Sum.inr a) x • b (Sum.inr a))
      rw [map_add,map_sum,map_sum]
      simp [L,b]
      ext a
      simp [Finset.sum_apply,Pi.single_apply]
  have hg : ContDiffOn ℝ ∞ (fun x : Config m×Config 1=>(pairUnit x.1,pairUnit x.2)) S := by
    intro x hx
    have hX : x.1≠0 := (hC.isOpenCone hm).ne_zero _ hx.1
    have hU : x.2≠0 := hx.2
    have h1 := (pairUnit_analyticAt x.1 hX).comp ((ContinuousLinearMap.fst ℝ (Config m) (Config 1)).analyticAt x)
    have h2 := (pairUnit_analyticAt x.2 hU).comp ((ContinuousLinearMap.snd ℝ (Config m) (Config 1)).analyticAt x)
    exact (h1.contDiffAt.prodMk h2.contDiffAt).contDiffWithinAt
  have hmap : Set.MapsTo (fun x : Config m×Config 1=>(pairUnit x.1,pairUnit x.2)) S S := by
    intro x hx
    have hX : x.1≠0 := (hC.isOpenCone hm).ne_zero _ hx.1
    have hU : x.2≠0 := hx.2
    refine ⟨hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 hX)) _ hx.1,?_⟩
    intro he
    have hh := pairUnit_norm x.2 hU
    rw [show pairUnit x.2=0 from he,norm_zero] at hh
    norm_num at hh
  exact PairFamilyGrowth.comp_frame hS hS b L hframe hg hmap hc

end MolecularGround
