module
public import MolecularGround.Analysis.WeightedOperator
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

/-- The image of the weighted projection has one finite basis for all sources. -/
theorem exists_weighted_projection_span (levels : OneElectronLevels) (mol : Molecule)
    {b t : ℝ} (hb : b<0) (ht' : t<Real.sqrt (-2*b))
    (P : 𝓗 →L[ℂ] 𝓗)
    (hP : ∀ f, HasWeight t f → ∃ v, IsLevelPart mol b f v ∧ toWeighted t v=P (toWeighted t f)) :
    ∃ N : ℕ, ∃ p : Fin N → 𝓗, ∀ U, ∃ a : Fin N → ℂ, P U=∑ j,a j • p j := by
  obtain ⟨N,v,hv,hnorm,hspan⟩ := exists_level_basis levels mol hb
  have hw (j : Fin N) := (hv j).hasWeight levels hb ht'
  refine ⟨N,fun j=>toWeighted t (v j),fun U => ?_⟩
  obtain ⟨p,hp,hpEq⟩ := hP (ofWeighted t U) (hasWeight_ofWeighted U)
  let a (j : Fin N) := ∫ y, inner ℂ (v j y) (p y)
  have ha : p=fun y=>∑ j,a j • v j y := hspan p hp.1
  refine ⟨a,?_⟩
  rw [←toWeighted_ofWeighted (t:=t) U,←hpEq,ha]
  exact (HasWeight.sum _ fun j _ => (hw j).const_smul (a j)).2.trans
    (Finset.sum_congr rfl fun j _ => toWeighted_const_smul (hw j) (a j))

end MolecularGround
