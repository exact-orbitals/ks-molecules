module
public import MolecularGround.Analysis.PairAdmissiblePrimitive
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration acts independently on all characteristic-log
coefficients. The same finite degree suffices on the full interval,
with derivative equal to the true input. -/
theorem pairAdmissiblePolynomial_primitive {V : Set E} (hV : IsOpen V)
    {T : ℝ} (hT : 0<T) (f : E×ℝ→ℝ→ℂ) (pmin : ℤ)
    (hf : IsPairAdmissiblePolynomial V T f pmin) :
    ∃ P : E×ℝ→ℝ→ℂ,IsPairAdmissiblePolynomial V T P (min (pmin+1) 0) ∧
      ∀ a∈V,∀ t∈Set.Ioo 0 T,∀ τ : ℝ,
        HasDerivAt (fun s=>P (a,s) τ) (f (a,t) τ) t ∧ P (a,T/2) τ=0 := by
  obtain ⟨K,g,hg,he⟩ := hf
  let G : Fin (K+1)→E×ℝ→ℂ := fun j p=>∫ s in T/2..p.2,g j (p.1,s)
  have hG (j : Fin (K+1)) := pairAdmissibleRatio_primitive hV hT (g j) pmin (hg j)
  let P : E×ℝ→ℝ→ℂ := fun p τ=>∑ j : Fin (K+1),τ^j.val • G j p
  refine ⟨P,⟨K,G,fun j=>(hG j).1,fun _ _ _ _ _=>rfl⟩,fun a ha t ht τ=>?_⟩
  have hh (j : Fin (K+1)) := ((hG j).2 a ha t ht).const_smul (τ^j.val)
  have h := HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin (K+1)))) (fun j _=>hh j)
  change HasDerivAt (fun s=>P (a,s) τ) (∑ j : Fin (K+1),τ^j.val • g j (a,t)) t at h
  rw [←he a ha t ht τ] at h
  exact ⟨h,by simp [P,G]⟩

end MolecularGround
