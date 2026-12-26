module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel

/-!
# Primitives over a field with a derivation

Two vector spaces over a field have a derivation each, and in the second one every element has a
primitive. Then everything that is made in the first space from one constant by primitives and
linear combinations can be made in the second one, with the same linear relations.
-/

@[expose] public section

namespace MolecularGround

variable {K M M' : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']

/-- **Transfer of primitives.** The subspace `W` contains `μ`, and it contains `m` if and only if it
contains the derivative of `m`. On `W` the linear map `φ` respects the derivation. -/
theorem exists_transfer (d : K → K) (D : M →+ M) (D' : M' →+ M')
    (hD : ∀ (k : K) (m : M), D (k • m) = d k • m + k • D m)
    (hD' : ∀ (k : K) (m : M'), D' (k • m) = d k • m + k • D' m) (hs : Function.Surjective D')
    {μ : M} {μ' : M'} (hμ0 : μ ≠ 0) (hμ : D μ = 0) (hμ' : D' μ' = 0) :
    ∃ (W : Submodule K M) (φ : M →ₗ[K] M'), μ ∈ W ∧ φ μ = μ' ∧ (∀ m, m ∈ W ↔ D m ∈ W) ∧
      ∀ m ∈ W, φ (D m) = D' (φ m) := by
  let 𝒮 : Set (Submodule K (M × M')) :=
    {G | (∀ y, ((0 : M), y) ∈ G → y = 0) ∧ ∀ x ∈ G, (D x.1, D' x.2) ∈ G}
  have h0 : K ∙ (μ, μ') ∈ 𝒮 := by
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
      have hk0 : k = 0 := (smul_eq_zero.1 h1).resolve_right hμ0
      exact h2.symm.trans (by rw [hk0, zero_smul, Prod.snd_zero])
    · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
      refine Submodule.mem_span_singleton.2 ⟨d k, ?_⟩
      simp [hD, hD', hμ, hμ']
  obtain ⟨G, hG0, hG⟩ := zorn_le_nonempty₀ 𝒮 (fun c hc hcc y hy => by
    refine ⟨sSup c, ⟨fun z hz => ?_, fun x hx => ?_⟩, fun s hs => le_sSup hs⟩
    · obtain ⟨s, hs, hz⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hcc.directedOn).1 hz
      exact (hc hs).1 z hz
    · obtain ⟨s, hs, hx⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hcc.directedOn).1 hx
      exact (le_sSup hs) ((hc hs).2 x hx)) _ h0
  have hGS : G ∈ 𝒮 := hG.prop
  have hfun : ∀ x ∈ G, x.1 = 0 → x.2 = 0 := fun x hx h => hGS.1 _ (by rwa [← h])
  -- primitives stay inside
  have hprim : ∀ m, D m ∈ G.map (LinearMap.fst K M M') → m ∈ G.map (LinearMap.fst K M M') := by
    rintro m ⟨⟨_, n⟩, hn, rfl⟩
    obtain ⟨m', rfl⟩ := hs n
    by_contra hm
    refine hm ⟨(m, m'), hG.le_of_ge (y := G ⊔ K ∙ (m, m')) ⟨fun y hy => ?_, fun x hx => ?_⟩
      le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), rfl⟩
    · obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 hy
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hz
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxz
      have hk : k = 0 := by
        by_contra hk
        refine hm ⟨-k⁻¹ • x, G.smul_mem _ hx, ?_⟩
        have h3 : x.1 = -(k • m) := eq_neg_of_add_eq_zero_left h1
        simp [h3, smul_smul, inv_mul_cancel₀ hk]
      subst hk
      simp only [zero_smul, add_zero] at h1 h2
      rw [← h2]
      exact hfun x hx h1
    · obtain ⟨x, hxG, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have h1 : (D (x + k • (m, m')).1, D' (x + k • (m, m')).2) =
          ((D x.1, D' x.2) + k • (D m, D' m')) + d k • (m, m') := by
        ext <;> simp [hD, hD'] <;> abel
      rw [h1]
      exact Submodule.add_mem _ (Submodule.mem_sup_left
        (G.add_mem (hGS.2 x hxG) (G.smul_mem k hn)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  obtain ⟨φ, hφ⟩ := G.toLinearPMap.toFun.exists_extend
  have hφ' : ∀ x ∈ G, φ x.1 = x.2 := fun x hx => by
    have h1 : x.1 ∈ G.toLinearPMap.domain := ⟨x, hx, rfl⟩
    have h2 := G.mem_graph_toLinearPMap hfun ⟨x.1, h1⟩
    have h3 := hfun _ (G.sub_mem h2 hx) (sub_self _)
    rw [Prod.snd_sub, sub_eq_zero] at h3
    exact (LinearMap.congr_fun hφ ⟨x.1, h1⟩).trans h3
  have hμG : (μ, μ') ∈ G := hG0 (Submodule.mem_span_singleton_self _)
  refine ⟨G.map (LinearMap.fst K M M'), φ, ⟨_, hμG, rfl⟩, hφ' _ hμG, fun m => ⟨?_, hprim m⟩, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hGS.2 x hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hφ' _ (hGS.2 x hx)).trans (congrArg D' (hφ' x hx).symm)

end MolecularGround
