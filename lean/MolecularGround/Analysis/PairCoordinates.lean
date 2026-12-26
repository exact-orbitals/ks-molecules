module
public import MolecularGround.Analysis.PairInverse
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

/-- A finite common weighted function span has a fixed orthonormal
coordinate system in unweighted L², whose coordinate vectors themselves
retain the common positive weight. These coordinates are scalar
integrals, not pointwise samples of arbitrary representatives. -/
theorem exists_weightedCoordinates {N : ℕ} (v : Fin N→R3→ℂ)
    {t : ℝ} (ht : 0≤t) (hv : ∀ a,HasWeight t (v a)) :
    ∃ K : ℕ,∃ w : Fin K→R3→ℂ,(∀ a,HasWeight t (w a)) ∧
      (∀ a, w a∈aeSpan (Submodule.span ℂ (Set.range v))) ∧
      ∀ u∈aeSpan (Submodule.span ℂ (Set.range v)),
        u=ᵐ[volume] fun y=>∑ a,(∫ z,inner ℂ (w a z) (u z)) • w a y := by
  classical
  let V := Submodule.span ℂ (Set.range (fun a=>toWeighted 0 (v a)))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ V
  let w : Fin (Module.finrank ℂ V)→R3→ℂ := fun a=>ofWeighted 0 (b a : 𝓗)
  have hspan (u : R3→ℂ) (hu : u∈aeSpan (Submodule.span ℂ (Set.range v))) :
      toWeighted 0 u∈V := by
    obtain ⟨g,hg,he⟩ := hu
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg
    have hue : u=ᵐ[volume] fun y=>∑ a,c a • v a y :=
      he.trans (ae_of_all _ fun y=>by rw [←hc]; simp)
    rw [toWeighted_congr hue,(HasWeight.sum Finset.univ
      (fun a _=>((hv a).mono ht).const_smul (c a))).2]
    refine V.sum_mem fun a _=>?_
    rw [toWeighted_const_smul ((hv a).mono ht)]
    exact V.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  have hwMem (a : Fin (Module.finrank ℂ V)) :
      w a∈aeSpan (Submodule.span ℂ (Set.range v)) := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (b a).2
    let z : R3→ℂ := ∑ j,c j • v j
    have hz : z∈Submodule.span ℂ (Set.range v) := by
      exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j,rfl⟩)
    have hze : z=fun y=>∑ j,c j • v j y := by funext y; simp [z]
    have hzW : HasWeight 0 z := by
      rw [hze]
      exact (HasWeight.sum Finset.univ (fun j _=>((hv j).mono ht).const_smul (c j))).1
    have he : toWeighted 0 z=(b a : 𝓗) := by
      rw [hze,(HasWeight.sum Finset.univ (fun j _=>((hv j).mono ht).const_smul (c j))).2,←hc]
      exact Finset.sum_congr rfl fun j _=>toWeighted_const_smul ((hv j).mono ht) (c j)
    exact ⟨z,hz,ae_eq_of_toWeighted_eq (hasWeight_ofWeighted _) hzW
      (by dsimp [w]; rw [toWeighted_ofWeighted,he])⟩
  refine ⟨_,w,fun a=>aeSpan_hasWeight hv (hwMem a),hwMem,?_⟩
  intro u hu
  have huW := (aeSpan_hasWeight hv hu).mono ht
  have hwW (a : Fin (Module.finrank ℂ V)) : HasWeight 0 (w a) := hasWeight_ofWeighted _
  let c (a : Fin (Module.finrank ℂ V)) := ∫ z,inner ℂ (w a z) (u z)
  have hc (a : Fin (Module.finrank ℂ V)) : c a=inner ℂ (b a : 𝓗) (toWeighted 0 u) := by
    change (∫ z,inner ℂ (w a z) (u z)) = _
    have hinner := inner_toWeighted (t:=0) (u:=w a) (v:=u)
      (by simpa using hwW a) huW
    simpa [w,toWeighted_ofWeighted] using hinner.symm
  have h := congrArg Subtype.val (b.sum_repr' ⟨toWeighted 0 u,hspan u hu⟩)
  simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_inner] at h
  have hs := HasWeight.sum Finset.univ (fun a _=>(hwW a).const_smul (c a))
  apply ae_eq_of_toWeighted_eq huW hs.1
  rw [hs.2]
  simp_rw [toWeighted_const_smul (hwW _),hc,w,toWeighted_ofWeighted]
  exact h.symm

end MolecularGround
