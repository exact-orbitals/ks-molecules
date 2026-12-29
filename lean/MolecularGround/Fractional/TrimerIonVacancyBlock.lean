module

public import MolecularGround.Fractional.TrimerIonSpectralBlock
public import Mathlib.Data.Fintype.CardEmbedding

/-! The exact low ionic spectral block has at most the six distinct vacancy modes. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.IonProductGap

open LowSpectrum

variable {D : ℝ} (g : EquilateralTrimer D) (G : IonProductGap) (H : IonResolvent g.molecule)

def vacancyOverlap : G.block g H →ₗ[ℂ] ((Fin 2 ↪ Fin 3) → ℂ) where
  toFun x a := G.overlapMap g H x a
  map_add' x y := by ext a : 1; exact congrFun (map_add (G.overlapMap g H) x y) a
  map_smul' c x := by ext a : 1; exact congrFun (map_smul (G.overlapMap g H) c x) a

theorem vacancyOverlap_injective
    (hgap : ∀ {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ},
      HasH1Gradient f df →
      (∀ a : Fin 2 ↪ Fin 3, (∫ x, ⟪G.trial.ionProduct g a x,f x⟫_ℂ) = 0) →
      (-1+G.margin)*(∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df) :
    Function.Injective (G.vacancyOverlap g H) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  by_contra hne
  have hn : (x : IonSpace) ≠ 0 := fun h => hne (Subtype.ext h)
  have hp := polynomial_pos H.B (H.c+(-1+G.margin)) H.positive x.property hn
  rw [polynomial_value _ _ H.positive] at hp
  obtain ⟨du,l,hu,he⟩ := H.solves x
  have hq := H.form_identity (U := H.B x) (F := x) .rfl hu
    (ae_of_all _ fun y => (he y).symm)
  have ho (a : Fin 2 ↪ Fin 3) : (∫ y, ⟪G.trial.ionProduct g a y,H.B x y⟫_ℂ) = 0 := by
    rw [← inner_eq_integral_of_ae (G.trial.ionProduct_mem g a).coeFn_toLp
      (Filter.EventuallyEq.rfl (f := ⇑(H.B x)))]
    exact congrFun hx a
  have hb := hgap hu.hasH1Gradient ho
  have hm : (∫ y, ‖H.B x y‖^2) = ‖H.B x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hm] at hb
  linarith

theorem vacancy_block_finrank_le
    (hgap : ∀ {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ},
      HasH1Gradient f df →
      (∀ a : Fin 2 ↪ Fin 3, (∫ x, ⟪G.trial.ionProduct g a x,f x⟫_ℂ) = 0) →
      (-1+G.margin)*(∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df) :
    Module.finrank ℂ (G.block g H) ≤ 6 := by
  have h := LinearMap.finrank_le_finrank_of_injective (G.vacancyOverlap_injective g H hgap)
  have hc : Fintype.card (Fin 2 ↪ Fin 3) = 6 := by
    rw [Fintype.card_embedding_eq]
    norm_num [Nat.descFactorial]
  simpa [hc, Module.finrank_fintype_fun_eq_card] using h

end MolecularGround.Fractional.Trimer.IonProductGap
