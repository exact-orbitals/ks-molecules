module
public import MolecularGround.Analysis.PairUniformSourceSpan
public import MolecularGround.Analysis.PairLeadingLevelSpan
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Saturation of a function subspace under almost-everywhere equality. -/
def aeSpan (V : Submodule ℂ (R3→ℂ)) : Submodule ℂ (R3→ℂ) where
  carrier := {u | ∃ v∈V, u=ᵐ[volume] v}
  zero_mem' := ⟨0,V.zero_mem,Filter.EventuallyEq.rfl⟩
  add_mem' := by
    rintro u w ⟨v,hv,hu⟩ ⟨z,hz,hw⟩
    exact ⟨v+z,V.add_mem hv hz,hu.add hw⟩
  smul_mem' := by
    rintro c u ⟨v,hv,hu⟩
    exact ⟨c•v,V.smul_mem c hv,hu.const_smul c⟩

lemma aeSpan_mono {V W : Submodule ℂ (R3→ℂ)} (h : V≤W) : aeSpan V≤aeSpan W := by
  rintro u ⟨v,hv,hu⟩
  exact ⟨v,h hv,hu⟩

lemma aeSpan_hasWeight {N : ℕ} {v : Fin N→R3→ℂ} {t : ℝ}
    (hv : ∀ a,HasWeight t (v a)) {u : R3→ℂ}
    (hu : u∈aeSpan (Submodule.span ℂ (Set.range v))) : HasWeight t u := by
  obtain ⟨w,hw,hu⟩ := hu
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h : HasWeight t (fun y=>∑ a,c a • v a y) :=
    (HasWeight.sum Finset.univ fun a _=>(hv a).const_smul (c a)).1
  exact h.congr (hu.trans (ae_of_all _ fun y=>by rw [←hc]; simp)).symm

lemma IsSplit.exists_weighted_aeMulSpan {m : ℕ} {C : Set (Config m)} {k : ℝ}
    {M : Config m → Config 1 → ℂ} (hM : IsSplit C k M)
    {N : ℕ} (v : Fin N→R3→ℂ) {t ε : ℝ} (hε : 0<ε) (hv : ∀ a,HasWeight (t+ε) (v a)) :
    ∃ R : ℕ, ∃ b : Fin R→R3→ℂ, (∀ a,HasWeight t (b a)) ∧
      ∀ X∈C,∀ u∈aeSpan (Submodule.span ℂ (Set.range v)),
        (fun y=>M X (oneConfig y)*u y)∈aeSpan (Submodule.span ℂ (Set.range b)) := by
  obtain ⟨R,b,hb,h⟩ := hM.exists_weighted_mulSpan v hε hv
  refine ⟨R,b,hb,fun X hX u hu=>?_⟩
  obtain ⟨w,hw,he⟩ := hu
  refine ⟨_,h X hX w hw,?_⟩
  filter_upwards [he] with y hy
  rw [hy]

end MolecularGround
