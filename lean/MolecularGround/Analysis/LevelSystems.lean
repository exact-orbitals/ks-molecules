module

public import MolecularGround.Analysis.LevelOperators
public import MolecularGround.Analysis.SeriesSystems

/-!
# The system of the coefficients

The equation of a formal solution is a system of equations for series with coefficients in spaces
with a weight. This file takes the system from one level to another.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

@[expose] public noncomputable section

namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

variable {d : ℕ} {ι : Type*}

/-- The sum `∑ L_i F_{j-i}` with `1 ≤ i ≤ j`, where `L i` acts by its finitely many terms `T i`, and
`M m j` is the multiplication by polynomials from the space of `F m` to the space of `F j`. -/
def levelSource (L : ℕ → LevelOperator d)
    (T : ℕ → ℤ → (Fin d →₀ ℕ) → Finset (OperatorExponents d))
    (M : ℕ → ℕ → MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗) (γ : ℂ)
    (F : ℕ → ℤ → (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗) (j : ℕ) (r : ℤ) (δ : Fin d →₀ ℕ) (k : ℤ) (a : ℕ) : 𝓗 :=
  ∑ i ∈ Finset.Icc 1 j, ∑ x ∈ T i r δ, (jetFactor δ x • M (j - i) j (L i x))
    ((seriesDeriv γ)^[x.sOrder] (F (j - i) (r - x.tPower) (δ - x.jetPower + x.jetOrder))
      (k - x.sPower) a)

theorem iterate_seriesDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (β : ℂ)
    (n : ℕ) : (seriesDeriv β)^[n] (0 : ℤ → ℕ → E) = 0 :=
  Function.iterate_fixed (funext₂ fun k a => by simp [seriesDeriv]) n

/-- The derivatives in `η` are paid for by the steps in `j`. -/
theorem IsLevelOperator.sum_le {L : ℕ → LevelOperator d} (hL : IsLevelOperator L) {i j J : ℕ}
    {x : OperatorExponents d} (hx : L i x ≠ 0) {δ : Fin d →₀ ℕ} (hi : i ≤ j)
    (hj : j + ∑ l, δ l ≤ J) : j - i + ∑ l, (δ - x.jetPower + x.jetOrder) l ≤ J := by
  have h1 := hL.jetOrder_le i x hx
  have h2 : ∑ l, (δ - x.jetPower + x.jetOrder) l ≤ ∑ l, δ l + ∑ l, x.jetOrder l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  omega

/-- **From one level to another.** -/
theorem exists_levelSystem {L : ℕ → LevelOperator d} (hL : IsLevelOperator L) {N : ℤ}
    {T : ℕ → ℤ → (Fin d →₀ ℕ) → Finset (OperatorExponents d)}
    (hT : ∀ i r δ x, x ∈ T i r δ ↔ L i x ≠ 0 ∧ x.jetPower ≤ δ ∧ N ≤ r - x.tPower)
    (M : ℕ → ℕ → MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗) {b b' b₀ : ℝ} (hbb : b' ≠ b) {J : ℕ}
    {ξ χ : ℕ → ι → 𝓗 →L[ℂ] ℂ}
    (hR : ∀ j, ∀ L ∈ uIcc b b', ∃ P R, IsReducedInverse (ξ j) (χ j) (L : ℂ) P R)
    {F : ℕ → ℤ → (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗} (hF0 : ∀ r δ, F 0 r δ = constSeries (F 0 r δ 0 0))
    (hFN : ∀ j ≤ J, ∀ r < N, ∀ δ, F j r δ = 0)
    (hFb : ∀ j ≤ J, ∀ r δ, ∃ n : ℕ, ∀ (k : ℤ) (a : ℕ), (n : ℤ) < k ∨ n < a → F j r δ k a = 0)
    (hF : ∀ j r δ, j + ∑ i, δ i ≤ J → ∀ k a, Solves (ξ j) (χ j) (b : ℂ) (F j r δ k a)
      (-seriesDeriv 0 (F j r δ) k a - levelSource L T M (b - b₀ : ℝ) F j r δ k a)) :
    ∃ U : ℕ → ℤ → (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗, ∀ j r δ, j + ∑ i, δ i ≤ J →
      (∀ k a, Solves (ξ j) (χ j) (b' : ℂ) (U j r δ k a)
        (-seriesDeriv 0 (U j r δ) k a - levelSource L T M (b' - b₀ : ℝ) U j r δ k a)) ∧
      (r < N → U j r δ = 0) ∧ (j = 0 → U j r δ = 0) ∧
      (∃ n : ℕ, ∀ (k : ℤ) (a : ℕ), (n : ℤ) < k ∨ n < a → U j r δ k a = 0) ∧
      (∀ (e : 𝓗 →L[ℂ] ℂ) (c : ℂ), (∀ k a, e (-seriesDeriv 0 (F j r δ) k a -
          levelSource L T M (b - b₀ : ℝ) F j r δ k a + (b + c) • F j r δ k a) = 0) →
        ∀ k a, e (-seriesDeriv 0 (U j r δ) k a -
          levelSource L T M (b' - b₀ : ℝ) U j r δ k a + (b' + c) • U j r δ k a) = 0) ∧
      ∀ P R, IsReducedInverse (ξ j) (χ j) (b' : ℂ) P R → j = 1 →
        U j r δ 0 0 = -P (∑ x ∈ T 1 r δ, M 0 1 (L 1 x) (powerKernel (b' - b : ℝ) 0
          (0 - x.sPower / 2) • F 0 (r - x.tPower) (δ - x.jetPower) 0 0)) ∧
        ∀ k a, k ≠ 0 ∨ a ≠ 0 → U j r δ k a = 0 := by
  let V : Set (ℕ × ℤ × (Fin d →₀ ℕ)) := {q | q.1 + ∑ i, q.2.2 i ≤ J}
  let s : ℕ × ℤ × (Fin d →₀ ℕ) → Finset (Σ _ : ℕ, OperatorExponents d) := fun q =>
    (Finset.Icc 1 q.1).sigma fun i => T i q.2.1 q.2.2
  let pred : ℕ × ℤ × (Fin d →₀ ℕ) → (Σ _ : ℕ, OperatorExponents d) → ℕ × ℤ × (Fin d →₀ ℕ) :=
    fun q x => (q.1 - x.1, q.2.1 - x.2.tPower, q.2.2 - x.2.jetPower + x.2.jetOrder)
  let A : ℕ × ℤ × (Fin d →₀ ℕ) → (Σ _ : ℕ, OperatorExponents d) → 𝓗 →L[ℂ] 𝓗 := fun q x =>
    jetFactor q.2.2 x.2 • M (q.1 - x.1) q.1 (L x.1 x.2)
  have hs : ∀ q ∈ V, ∀ x ∈ s q, pred q x ∈ V ∧ (pred q x).1 < q.1 := by
    rintro ⟨j, r, δ⟩ hq ⟨i, x⟩ hx
    obtain ⟨hi, hx⟩ := Finset.mem_sigma.1 hx
    have hi := Finset.mem_Icc.1 hi
    exact ⟨hL.sum_le ((hT _ _ _ _).1 hx).1 hi.2 hq, Nat.sub_lt (hi.1.trans hi.2) hi.1⟩
  have hsrc : ∀ (U : ℕ × ℤ × (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗) (γ : ℂ) q k a, ∑ x ∈ s q, A q x
      ((seriesDeriv γ)^[x.2.sOrder] (U (pred q x)) (k - x.2.sPower) a) =
        levelSource L T M γ (fun j r δ => U (j, r, δ)) q.1 q.2.1 q.2.2 k a :=
    fun U γ q k a => Finset.sum_sigma _ _ _
  obtain ⟨p, hpe, hpf, hpa⟩ := exists_jumpPath (Finset.range (J + 1)) hbb ξ χ fun j _ => hR j
  have hb1 : (b : ℂ) + p.endpoint = b' := by rw [hpe]; ring
  have hb2 : p.endpoint + ((b - b₀ : ℝ) : ℂ) = ((b' - b₀ : ℝ) : ℂ) := by
    rw [hpe]
    push_cast
    ring
  have hVJ : ∀ q ∈ V, q.1 ≤ J := fun q hq => (Nat.le_add_right _ _).trans hq
  let Fq : ℕ × ℤ × (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗 := fun q => F q.1 q.2.1 q.2.2
  obtain ⟨H, hH⟩ := exists_hasTransform_of_system (F := Fq) (γ := ((b - b₀ : ℝ) : ℂ))
    (n := fun x => x.2.sOrder) (m := fun x => x.2.sPower) (A := A) hs
    (fun q hq => hpa q.1 (Finset.mem_range.2 (Nat.lt_succ_of_le (hVJ q hq))))
    (fun q hq => hFb q.1 (hVJ q hq) q.2.1 q.2.2) fun q hq k a => by
      rw [hsrc]
      exact hF _ _ _ hq k a
  refine ⟨fun j r δ => polarPart (H (j, r, δ)), fun j r δ hj => ?_⟩
  have hq : (j, r, δ) ∈ V := hj
  obtain ⟨hS, hS'⟩ := HasTransform.sum_terms (s (j, r, δ)) (A (j, r, δ)) (fun x => x.2.sOrder)
    (fun x => x.2.sPower) (fun x hx => hH _ (hs _ hq x hx).1) ((b - b₀ : ℝ) : ℂ)
  rw [hb2] at hS hS'
  have hS1 := fun k a => (hS' k a).trans (hsrc (fun q => polarPart (H q)) _ (j, r, δ) k a)
  simp only [hsrc] at hS
  have hFq : HasTransform p (F j r δ) (H (j, r, δ)) := hH _ hq
  have hjJ : j ≤ J := hVJ _ hq
  refine ⟨fun k a => ?_, fun hr => ?_, fun h0 => ?_, hFq.exists_polarPart_eq_zero,
    fun e c he k a => ?_, fun P R hPR h1 => ?_⟩
  · have h := (hFq.solves hS (hF j r δ hj)).2 k a
    rwa [hb1, hS1] at h
  · rw [hFN j hjJ r hr δ] at hFq
    exact (polarPart_congr fun z hz => hFq.eqOn .zero z hz).trans (funext₂ fun k a =>
      polarPart_of_differentiableOn a (differentiableOn_const 0))
  · subst h0
    rw [hF0] at hFq
    exact (polarPart_congr (hFq.eqOn (hasTransform_const hpf _))).trans (polarPart_const hpf _)
  · have h := hFq.condition hS e he k a
    rwa [hb1, hS1] at h
  · subst h1
    have h2 : ∀ x ∈ T 1 r δ, x.sOrder = 0 ∧ x.jetOrder = 0 := fun x hx =>
      hL.first x ((hT _ _ _ _).1 hx).1
    have h3 := polarPart_eq_of_const hpf (T 1 r δ) (fun x => M 0 1 (L 1 x)) (fun x => x.sPower)
      (fun x => F 0 (r - x.tPower) (δ - x.jetPower) 0 0) hFq (fun k a => by
        have h := hF 1 r δ hj k a
        rw [levelSource, Finset.Icc_self, Finset.sum_singleton] at h
        convert h using 3 with x hx
        rw [(h2 x hx).1, (h2 x hx).2, Function.iterate_zero_apply, Nat.sub_self, add_zero, ← hF0]
        simp [jetFactor, (h2 x hx).2]) (hb1 ▸ hPR)
    rw [hpe] at h3
    exact_mod_cast h3

end MolecularGround
