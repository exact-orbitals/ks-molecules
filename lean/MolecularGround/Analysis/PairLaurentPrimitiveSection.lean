module
public import MolecularGround.Analysis.PairAdmissibleSection
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The integrated Laurent-log germ is itself a finite Laurent-log
section, with the precise lower integer power increased by one. -/
theorem JointLaurentSection.exists_primitiveSection {a₀ : E}
    (G : JointLaurentSection E F a₀) (pmin : ℤ) (hp : ∀ j,pmin≤G.power j) :
    ∃ H : JointLaurentSection E F a₀,
      (∀ j,pmin+1≤H.power j) ∧
      ∃ R>0,∀ a t,‖a-a₀‖<R → 0<t → t<R →
        HasDerivAt (H.eval a) (G.eval a t) t := by
  classical
  obtain ⟨R,hR,g,hg,hd⟩ := G.exists_primitive
  let J := Σ i : Fin G.size, Fin (G.logPower i+2)
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let H : JointLaurentSection E F a₀ :=
    ⟨Fintype.card J,fun j=>G.angular (e.symm j).1,fun j=>G.angular_smooth _,
      fun j=>g (e.symm j).1 (e.symm j).2.val,fun j=>hg _ _,
      fun j=>G.power (e.symm j).1+1,fun j=>(e.symm j).2.val⟩
  refine ⟨H,fun j=>by change pmin+1≤G.power (e.symm j).1+1; have hh := hp (e.symm j).1; omega,R,hR,fun a t ha ht htR=>?_⟩
  have he : H.eval a=fun s=>∑ i : Fin G.size,G.angular i a •
      (s^(G.power i+1) • ∑ k∈Finset.range (G.logPower i+2),Real.log s^k • g i k (a,s)) := by
    funext s
    unfold JointLaurentSection.eval
    change (∑ j : Fin (Fintype.card J),
      (G.angular (e.symm j).1 a * (s^(G.power (e.symm j).1+1)*Real.log s^(e.symm j).2.val)) •
        g (e.symm j).1 (e.symm j).2.val (a,s))=_
    rw [←Equiv.sum_comp e]
    have hs : (∑ j : J,
        (G.angular (e.symm (e j)).1 a * (s^(G.power (e.symm (e j)).1+1)*Real.log s^(e.symm (e j)).2.val)) •
          g (e.symm (e j)).1 (e.symm (e j)).2.val (a,s)) =
        ∑ j : J,(G.angular j.1 a*(s^(G.power j.1+1)*Real.log s^j.2.val)) • g j.1 j.2.val (a,s) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [e.symm_apply_apply]
    rw [hs,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>(G.angular i a*(s^(G.power i+1)*Real.log s^k)) • g i k (a,s)),
      Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul,smul_smul,mul_assoc]
  rw [he]
  exact hd a t ha ht htR
end MolecularGround
