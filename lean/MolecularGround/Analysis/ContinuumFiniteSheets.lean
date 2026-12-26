module

public import MolecularGround.Proofs.SheetJump

/-!
# Finite sums of functions with a sheet

A finite sum of functions with a sheet has a sheet, and a finite sum of functions that continue
across the positive axis continues across it. Both properties depend only on the values in the
upper half-plane.
-/

open Metric Set
open scoped Real

public section

namespace MolecularGround

theorem IsSheet.add {Φ₁ Φ₂ A₁ A₂ : ℂ → ℂ} {δ β x₀ M₁ M₂ c : ℝ} (h₁ : IsSheet Φ₁ A₁ δ β x₀ M₁ c)
    (h₂ : IsSheet Φ₂ A₂ δ β x₀ M₂ c) :
    IsSheet (fun z => Φ₁ z + Φ₂ z) (fun w => A₁ w + A₂ w) δ β x₀ (M₁ + M₂) c where
  differentiableOn := h₁.differentiableOn.add h₂.differentiableOn
  continuousOn := h₁.continuousOn.add h₂.continuousOn
  eq_exp w hx h0 hβ := by rw [h₁.eq_exp w hx h0 hβ, h₂.eq_exp w hx h0 hβ]
  norm_le w hx h0 hβ := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (h₁.norm_le w hx h0 hβ) (h₂.norm_le w hx h0 hβ))
  edge w hx h := by
    rw [add_sub_add_comm, mul_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁.edge w hx h) (h₂.edge w hx h))

theorem exists_isSheet_sum {ι : Type*} (s : Finset ι) (Φ : ι → ℂ → ℂ) (δ β : ℝ)
    (h : ∀ i, ∃ x₀ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∃ A, IsSheet (Φ i) A δ β x₀ M c) :
    ∃ x₀ M c : ℝ, 0 ≤ M ∧ 0 < c ∧ ∃ A, IsSheet (fun z => ∑ i ∈ s, Φ i z) A δ β x₀ M c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, 1, le_rfl, one_pos, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · exact differentiableOn_const (0 : ℂ)
    · exact continuousOn_const
    all_goals simp
  | insert i s hi ih =>
    obtain ⟨x₁, M₁, c₁, hM₁, hc₁, A₁, h₁⟩ := h i
    obtain ⟨x₂, M₂, c₂, hM₂, hc₂, A₂, h₂⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨min x₁ x₂, M₁ + M₂, min c₁ c₂, add_nonneg hM₁ hM₂, lt_min hc₁ hc₂, _,
      (h₁.mono (min_le_left _ _) le_rfl hM₁ (min_le_left _ _)).add
        (h₂.mono (min_le_right _ _) le_rfl hM₂ (min_le_right _ _))⟩

theorem ContinuesAcross.sum {ι : Type*} (s : Finset ι) {Φ : ι → ℂ → ℂ}
    (h : ∀ i, ContinuesAcross (Φ i)) : ContinuesAcross fun z => ∑ i ∈ s, Φ i z := by
  classical
  intro E hE
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ => 0, differentiableOn_const (0 : ℂ), by simp⟩
  | insert i s hi ih =>
    obtain ⟨r₁, hr₁, F₁, hF₁, h₁⟩ := h i E hE
    obtain ⟨r₂, hr₂, F₂, hF₂, h₂⟩ := ih
    have hb₁ := ball_subset_ball (x := (E : ℂ)) (min_le_left r₁ r₂)
    have hb₂ := ball_subset_ball (x := (E : ℂ)) (min_le_right r₁ r₂)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z => F₁ z + F₂ z, (hF₁.mono hb₁).add (hF₂.mono hb₂),
      fun z hz him => ?_⟩
    simp only [Finset.sum_insert hi, h₁ z (hb₁ hz) him, h₂ z (hb₂ hz) him]

theorem IsSheet.congr {Φ Ψ A : ℂ → ℂ} {δ β x₀ M c : ℝ} (h : IsSheet Φ A δ β x₀ M c) (hδ : 0 < δ)
    (hδ' : δ < π) (hβ : β < π) (heq : ∀ z : ℂ, 0 < z.im → Φ z = Ψ z) :
    IsSheet Ψ A δ β x₀ M c where
  differentiableOn := h.differentiableOn
  continuousOn := h.continuousOn
  eq_exp w hw h0 h1 := by
    rw [h.eq_exp w hw h0 h1, heq]
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans hβ))
  norm_le := h.norm_le
  edge w hw hi := by
    rw [← heq]
    · exact h.edge w hw hi
    rw [Complex.exp_im, hi, Real.sin_neg, add_comm, Real.sin_add_pi, neg_neg]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hδ hδ')

theorem ContinuesAcross.congr {Φ Ψ : ℂ → ℂ} (h : ContinuesAcross Φ)
    (heq : ∀ z : ℂ, 0 < z.im → Φ z = Ψ z) : ContinuesAcross Ψ := by
  intro E hE
  obtain ⟨r, hr, F, hF, hEq⟩ := h E hE
  exact ⟨r, hr, F, hF, fun z hz him => (hEq z hz him).trans (heq z him)⟩

end MolecularGround
