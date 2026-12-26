module
public import MolecularGround.Analysis.PairSpanOperators
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem exists_weighted_span_union {ι : Type} [Fintype ι] {t : ℝ}
    (N : ι→ℕ) (v : ∀ i,Fin (N i)→R3→ℂ) (hv : ∀ i a,HasWeight t (v i a)) :
    ∃ R : ℕ,∃ b : Fin R→R3→ℂ,(∀ a,HasWeight t (b a)) ∧
      ∀ i,Submodule.span ℂ (Set.range (v i))≤Submodule.span ℂ (Set.range b) := by
  classical
  let e := Fintype.equivFin (Σ i,Fin (N i))
  let b (a : Fin (Fintype.card (Σ i,Fin (N i)))) := v (e.symm a).1 (e.symm a).2
  refine ⟨_,b,fun a=>hv _ _,fun i=>Submodule.span_le.2 ?_⟩
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨e ⟨i,j⟩,by dsimp only [b]; rw [e.symm_apply_apply]⟩

/-- Uniform finite weighted span containing both the original vectors and the
images under all tag multipole orders from zero to a fixed integer. -/
theorem exists_tagMultipole_span {m : ℕ} {C : Set (Config m)} (hC : IsDirectionCone C)
    (mol : Molecule) (P : ℕ) {N : ℕ} (v : Fin N→R3→ℂ) {t ε : ℝ}
    (hε : 0<ε) (hv : ∀ a,HasWeight (t+ε) (v a)) :
    ∃ R : ℕ,∃ b : Fin R→R3→ℂ,(∀ a,HasWeight t (b a)) ∧
      Submodule.span ℂ (Set.range v)≤Submodule.span ℂ (Set.range b) ∧
      ∀ p≤P,∀ X∈C,∀ u∈aeSpan (Submodule.span ℂ (Set.range v)),
        (fun y=> (mol.tagMultipole p X (pos (oneConfig y)):ℂ)*u y)∈aeSpan (Submodule.span ℂ (Set.range b)) := by
  classical
  have hsplit (p : Fin P) := IsSplit.tagMultipole (q:=1) mol hC (h:=p.val+1) (by omega)
  choose R b hb hmul using fun p => (hsplit p).exists_weighted_aeMulSpan v hε hv
  let N' : Option (Fin P) → ℕ := fun p=>p.elim N R
  let v' (p : Option (Fin P)) : Fin (N' p)→R3→ℂ :=
    match p with
    | none=>v
    | some p=>b p
  have hv' (p : Option (Fin P)) : ∀ a,HasWeight t (v' p a) := by
    cases p with
    | none=>exact fun a=>(hv a).mono (by linarith)
    | some p=>exact hb p
  obtain ⟨K,w,hw,hunion⟩ := exists_weighted_span_union N' v' hv'
  have h0 : Submodule.span ℂ (Set.range v)≤Submodule.span ℂ (Set.range w) := hunion none
  refine ⟨K,w,hw,h0,fun p hp X hX u hu=>?_⟩
  by_cases hz : p=0
  · subst p
    have he : (fun y : R3=>(mol.tagMultipole 0 X (pos (oneConfig y)):ℂ)*u y)=
        (mol.tagMultipole 0 X (pos (0:Config 1)):ℂ) • u := by
      funext y
      simp [Molecule.tagMultipole,multipole_zero]
    rw [he]
    exact (aeSpan _).smul_mem _ (aeSpan_mono h0 hu)
  · let p' : Fin P := ⟨p-1,by omega⟩
    have h1 := hmul p' X hX u hu
    have hp' : p'.val+1=p := by dsimp [p']; omega
    rw [hp'] at h1
    exact aeSpan_mono (hunion (some p')) h1

end MolecularGround
