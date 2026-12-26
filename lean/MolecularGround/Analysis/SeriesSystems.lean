module

public import MolecularGround.Analysis.JumpPaths
public import MolecularGround.Analysis.PolarParts

/-!
# Systems of equations for series

A family of series `F q` solves the equations
`(∂/∂s + h - b) F_q = -∑ₓ A_x s^{m/2} (∂/∂s - γ)ⁿ F_p`. Every sum is finite, and it contains only
series `F p` of lower rank than `F q`. Then every `F q` has a transform `H q`. The polar parts of
the `H q` solve the same equations at the end of the path.
-/

open MeasureTheory Filter Topology Metric Set
open scoped Nat Real

@[expose] public noncomputable section

namespace MolecularGround

variable {E E' ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E'] {p : JumpPath}

omit [CompleteSpace E] in
theorem seriesDeriv_eq (β γ : ℂ) (F : ℤ → ℕ → E) :
    seriesDeriv (β + γ) F = seriesDeriv β F + (-γ) • F := by
  funext k a
  simp only [seriesDeriv, Pi.add_apply, Pi.smul_apply]
  module

omit [CompleteSpace E] in
theorem orderDeriv_eq (β γ : ℂ) (H : ℂ → E) :
    orderDeriv (β + γ) H = orderDeriv β H + (-γ) • H := by
  funext z
  simp only [orderDeriv, Pi.add_apply, Pi.smul_apply]
  module

namespace HasTransform

omit [CompleteSpace E] in
theorem iterate_deriv {F : ℤ → ℕ → E} {H : ℂ → E} (hF : HasTransform p F H) (γ : ℂ) (n : ℕ) :
    HasTransform p ((seriesDeriv γ)^[n] F) ((orderDeriv (p.endpoint + γ))^[n] H) ∧
      polarPart ((orderDeriv (p.endpoint + γ))^[n] H) =
        (seriesDeriv (p.endpoint + γ))^[n] (polarPart H) := by
  induction n with
  | zero => exact ⟨hF, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨?_, by rw [polarPart_orderDeriv h1.continuousOn, h2]⟩
    rw [orderDeriv_eq, ← zero_add γ, seriesDeriv_eq, zero_add]
    exact h1.deriv.add (h1.const_smul _)

/-- **The transform of a finite sum** of the terms `A s^{m/2} (∂/∂s - γ)ⁿ F`. -/
theorem sum_terms {X : Type*} (s : Finset X) (A : X → E →L[ℂ] E') (n : X → ℕ) (m : X → ℤ)
    {F : X → ℤ → ℕ → E} {H : X → ℂ → E} (hF : ∀ x ∈ s, HasTransform p (F x) (H x)) (γ : ℂ) :
    HasTransform p (fun k a => ∑ x ∈ s, A x ((seriesDeriv γ)^[n x] (F x) (k - m x) a))
      (fun z => ∑ x ∈ s, A x ((orderDeriv (p.endpoint + γ))^[n x] (H x) (z - m x / 2))) ∧
    ∀ k a, polarPart (fun z => ∑ x ∈ s, A x ((orderDeriv (p.endpoint + γ))^[n x] (H x)
      (z - m x / 2))) k a =
        ∑ x ∈ s, A x ((seriesDeriv (p.endpoint + γ))^[n x] (polarPart (H x)) (k - m x) a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨zero, fun k a => ?_⟩
    simp [polarPart, polarIntegral, circleIntegral]
  | insert x s hx ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hF y (Finset.mem_insert_of_mem hy)
    obtain ⟨h3, h4⟩ := (hF x (Finset.mem_insert_self x s)).iterate_deriv γ (n x)
    have h5 := (h3.shift (m x)).map (A x)
    simp only [Finset.sum_insert hx]
    refine ⟨h5.add h1, fun k a => ?_⟩
    refine (congrFun₂ (polarPart_add h5.continuousOn h1.continuousOn) k a).trans ?_
    rw [Pi.add_apply, Pi.add_apply, h2,
      polarPart_map (h3.shift (m x)).continuousOn (A x), polarPart_shift, h4]

/-- The equation passes to the transforms and to their polar parts. -/
theorem solves {F S : ℤ → ℕ → E} {H HS : ℂ → E} {ξ χ : ι → E →L[ℂ] ℂ} {b : ℂ}
    (hF : HasTransform p F H) (hS : HasTransform p S HS)
    (h : ∀ k a, Solves ξ χ b (F k a) (-seriesDeriv 0 F k a - S k a)) :
    (∀ z ∈ offPoles, Solves ξ χ (b + p.endpoint) (H z) (-(z • H (z + 1)) - HS z)) ∧
      ∀ k a, Solves ξ χ (b + p.endpoint) (polarPart H k a)
        (-seriesDeriv 0 (polarPart H) k a - polarPart HS k a) := by
  have h1 := fun i => hF.relation hS (ξ i - b • χ i) (χ i) fun k a => by
    simp only [sub_apply, smul_apply, h k a i, map_add, map_sub, map_neg, map_smul]
    module
  refine ⟨fun z hz i => ?_, fun k a i => ?_⟩
  · have h2 := (h1 i).1 z hz
    simp only [sub_apply, smul_apply, orderDeriv, map_add, map_sub, map_smul, smul_eq_mul] at h2
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
    linear_combination h2
  · have h2 := (h1 i).2 k a
    rw [← zero_add p.endpoint, seriesDeriv_eq] at h2
    simp only [sub_apply, smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
    linear_combination h2

/-- A linear condition on the right side of the equation passes to the polar parts. -/
theorem condition {F S : ℤ → ℕ → E} {H HS : ℂ → E} {b c : ℂ} (hF : HasTransform p F H)
    (hS : HasTransform p S HS) (e : E →L[ℂ] ℂ)
    (h : ∀ k a, e (-seriesDeriv 0 F k a - S k a + (b + c) • F k a) = 0) (k : ℤ) (a : ℕ) :
    e (-seriesDeriv 0 (polarPart H) k a - polarPart HS k a +
      (b + p.endpoint + c) • polarPart H k a) = 0 := by
  have h1 := (hF.relation hS ((b + c) • e) (-e) fun k a => by
    refine Eq.trans ?_ (h k a)
    simp only [smul_apply, neg_apply, map_add, map_sub, map_neg, map_smul]
    module).2 k a
  rw [← zero_add p.endpoint, seriesDeriv_eq] at h1
  simp only [neg_apply, smul_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at h1
  simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul]
  linear_combination h1

theorem eqOn {F : ℤ → ℕ → E} {H H' : ℂ → E} (hF : HasTransform p F H) (hF' : HasTransform p F H') :
    ∀ z ∈ offPoles, H z = H' z := fun z hz => by
  have h1 := hF.add (hF'.const_smul (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h1
  exact add_neg_eq_zero.1 (h1.eq_zero hz)

end HasTransform

omit [CompleteSpace E] in
theorem polarPart_const (hp : p.IsFlat) (v : E) :
    polarPart (fun z => powerKernel p.endpoint 0 z • v) = 0 := by
  have hβ : p.endpoint ≠ 0 := norm_pos_iff.1
    (by linarith [hp.start_le, norm_pos_iff.2 p.start_ne])
  exact funext₂ fun k a => polarPart_of_differentiableOn a
    ((differentiable_powerKernel hβ 0).smul_const v).differentiableOn

/-- **The first new series.** If the right side of the equation does not depend on `s`, the new
series does not depend on `s` either, and it is in the kernel of `h - b - β`. -/
theorem polarPart_eq_of_const {X : Type*} (hp : p.IsFlat) (T : Finset X) (A : X → E →L[ℂ] E)
    (m : X → ℤ) (v : X → E) {F : ℤ → ℕ → E} {H : ℂ → E} {ξ χ : ι → E →L[ℂ] ℂ} {b : ℂ}
    {P R : E →L[ℂ] E} (hF : HasTransform p F H) (h : ∀ k a, Solves ξ χ b (F k a)
      (-seriesDeriv 0 F k a - ∑ x ∈ T, A x (constSeries (v x) (k - m x) a)))
    (hR : IsReducedInverse ξ χ (b + p.endpoint) P R) :
    polarPart H 0 0 = -P (∑ x ∈ T, A x (powerKernel p.endpoint 0 (0 - m x / 2) • v x)) ∧
      ∀ k a, k ≠ 0 ∨ a ≠ 0 → polarPart H k a = 0 := by
  have hβ : p.endpoint ≠ 0 := norm_pos_iff.1
    (by linarith [hp.start_le, norm_pos_iff.2 p.start_ne])
  obtain ⟨hS, hS'⟩ := HasTransform.sum_terms T A (fun _ => 0) m
    (fun x _ => hasTransform_const hp (v x)) 0
  simp only [Function.iterate_zero_apply] at hS hS'
  obtain ⟨h1, h2⟩ := hF.solves hS h
  obtain ⟨n, hn⟩ := hF.exists_polarPart_eq_zero
  obtain ⟨h3, h4⟩ := eq_zero_of_solves hR hn fun k a => by
    have h5 := h2 k a
    rwa [hS', Finset.sum_eq_zero fun x _ => by simp [polarPart_const hp], sub_zero] at h5
  refine ⟨?_, h4⟩
  have h6 := polarPart_zero_zero
    (H := fun z => P (∑ x ∈ T, A x (powerKernel p.endpoint 0 (z - m x / 2) • v x)))
    (H' := fun z => P (H z)) (by have := differentiable_powerKernel hβ 0; fun_prop) fun z hz => by
      have hz' : z - 1 ∈ offPoles := by
        have := add_half_mem_offPoles hz (-2)
        convert this using 1
        push_cast
        ring
      have h7 := hR.eq_zero _ _ (h1 (z - 1) hz')
      rw [sub_add_cancel, map_sub, map_neg, map_smul, sub_eq_zero] at h7
      rw [← h7, neg_neg]
  rwa [polarPart_map hF.continuousOn, ← h3] at h6

/-- **The transforms of a system.** -/
theorem exists_hasTransform_of_system {Q X : Type*} {V : Set Q} {rank : Q → ℕ} {s : Q → Finset X}
    {pred : Q → X → Q} {A : Q → X → E →L[ℂ] E} {n : X → ℕ} {m : X → ℤ} {ξ χ : Q → ι → E →L[ℂ] ℂ}
    {b γ : ℂ} {F : Q → ℤ → ℕ → E} (hs : ∀ q ∈ V, ∀ x ∈ s q, pred q x ∈ V ∧ rank (pred q x) < rank q)
    (hp : ∀ q ∈ V, p.IsAdapted (ξ q) (χ q) b)
    (hF : ∀ q ∈ V, ∃ N : ℕ, ∀ (k : ℤ) (a : ℕ), (N : ℤ) < k ∨ N < a → F q k a = 0)
    (h : ∀ q ∈ V, ∀ k a, Solves (ξ q) (χ q) b (F q k a) (-seriesDeriv 0 (F q) k a -
      ∑ x ∈ s q, A q x ((seriesDeriv γ)^[n x] (F (pred q x)) (k - m x) a))) :
    ∃ H : Q → ℂ → E, ∀ q ∈ V, HasTransform p (F q) (H q) := by
  classical
  have h1 : ∀ N, ∀ q ∈ V, rank q < N → ∃ H, HasTransform p (F q) H := fun N => by
    induction N with
    | zero => exact fun q _ hq => absurd hq (Nat.not_lt_zero _)
    | succ N ih =>
      intro q hq hqN
      have h2 : ∀ x : X, ∃ H, x ∈ s q → HasTransform p (F (pred q x)) H := fun x => by
        by_cases hx : x ∈ s q
        · obtain ⟨H, hH⟩ := ih _ (hs q hq x hx).1 (by have := (hs q hq x hx).2; omega)
          exact ⟨H, fun _ => hH⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose H hH using h2
      obtain ⟨⟨h', B, A', N', c, hS⟩, -⟩ := HasTransform.sum_terms (s q) (A q) n m hH γ
      obtain ⟨K, hK⟩ := hF q hq
      refine (hS.mono (le_max_left A' (K + 1)) le_rfl le_rfl).exists_of_solves (hp q hq)
        ⟨K, fun k hk a => hK k a (Or.inl hk)⟩ (fun k a ha => hK k a (Or.inr ?_)) (h q hq)
      have := le_max_right A' (K + 1)
      omega
  choose! H hH using fun q hq => h1 (rank q + 1) q hq (Nat.lt_succ_self _)
  exact ⟨H, hH⟩

end MolecularGround
