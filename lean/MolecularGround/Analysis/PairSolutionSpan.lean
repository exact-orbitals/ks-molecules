module
public import MolecularGround.Analysis.PairSourceSpan
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Every L² weak solution whose source is in a fixed finite weighted span
belongs to a fixed finite weighted span, independently of the size or
cardinality of the family of weak solutions. -/
theorem exists_weighted_weakSolution_span (levels : OneElectronLevels) (inverse : ReducedInverse)
    (mol : Molecule) {b t : ℝ} (hb : b<0) (ht : 0≤t) (ht' : t<Real.sqrt (-2*b))
    {N : ℕ} (v : Fin N→R3→ℂ) (hv : ∀ a,HasWeight t (v a)) :
    ∃ K : ℕ,∃ w : Fin K→R3→ℂ,(∀ a,HasWeight t (w a)) ∧
      ∀ u f, HasWeight 0 u → f∈aeSpan (Submodule.span ℂ (Set.range v)) →
        IsWeakSolution mol (b:ℂ) u f → u∈aeSpan (Submodule.span ℂ (Set.range w)) := by
  classical
  obtain ⟨P,R,hPR,hP⟩ := exists_isReducedInverse levels inverse mol hb ht ht'
  obtain ⟨M,p,hp⟩ := exists_weighted_projection_span levels mol hb ht' P hP
  let e := Fintype.equivFin (Fin M ⊕ Fin N)
  let w (j : Fin (Fintype.card (Fin M ⊕ Fin N))) : R3→ℂ :=
    Sum.elim (fun a=>ofWeighted t (p a)) (fun a=>ofWeighted t (R (toWeighted t (v a)))) (e.symm j)
  have hw : ∀ j,HasWeight t (w j) := by
    intro j
    unfold w
    cases e.symm j <;> exact hasWeight_ofWeighted _
  refine ⟨_,w,hw,fun u f hu hf h=>?_⟩
  have hfW := aeSpan_hasWeight hv hf
  have huW := hasWeight_of_oneElectron_source levels inverse mol hb ht ht' hu hfW h
  obtain ⟨g,hg,hfg⟩ := hf
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg
  have hfe : f=ᵐ[volume] fun y=>∑ a,c a • v a y :=
    hfg.trans (ae_of_all _ fun y=>by rw [←hc]; simp)
  have hF : toWeighted t f = ∑ a,c a • toWeighted t (v a) := by
    rw [toWeighted_congr hfe,(HasWeight.sum Finset.univ (fun a _=>(hv a).const_smul (c a))).2]
    exact Finset.sum_congr rfl fun a _=>toWeighted_const_smul (hv a) (c a)
  have hsol := (solves_toWeighted_iff ht huW hfW).2 h
  obtain ⟨a,ha⟩ := hp (toWeighted t u)
  have heq : toWeighted t u = (∑ j,a j • p j)+∑ j,c j • R (toWeighted t (v j)) := by
    rw [hPR.eq_add _ _ hsol,ha,hF,map_sum]
    simp
  let z : R3→ℂ := (∑ j : Fin M,a j • (ofWeighted t (p j)))+
    ∑ j : Fin N,c j • ofWeighted t (R (toWeighted t (v j)))
  have hzm : z∈Submodule.span ℂ (Set.range w) := by
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span ⟨e (Sum.inl j),by dsimp [w]; rw [e.symm_apply_apply]; rfl⟩
    · exact Submodule.subset_span ⟨e (Sum.inr j),by dsimp [w]; rw [e.symm_apply_apply]; rfl⟩
  have hz1 := HasWeight.sum (t:=t) (f:=fun j : Fin M=>fun y=>a j • ofWeighted t (p j) y) Finset.univ
    fun j _=>(hasWeight_ofWeighted (t:=t) (p j)).const_smul (a j)
  have hz2 := HasWeight.sum (t:=t) (f:=fun j : Fin N=>fun y=>c j • ofWeighted t (R (toWeighted t (v j))) y) Finset.univ
    fun j _=>(hasWeight_ofWeighted (t:=t) (R (toWeighted t (v j)))).const_smul (c j)
  have hzEq : z = fun y=>(∑ j,a j • ofWeighted t (p j) y)+∑ j,c j • ofWeighted t (R (toWeighted t (v j))) y := by
    funext y
    simp [z]
  have hzW : HasWeight t z := by rw [hzEq]; exact hz1.1.add hz2.1
  have hzTo : toWeighted t z = toWeighted t u := by
    rw [hzEq,toWeighted_add hz1.1 hz2.1,hz1.2,hz2.2,heq]
    simp_rw [toWeighted_const_smul (hasWeight_ofWeighted (t:=t) _),toWeighted_ofWeighted]
  exact ⟨z,hzm,ae_eq_of_toWeighted_eq huW hzW hzTo.symm⟩

end MolecularGround
