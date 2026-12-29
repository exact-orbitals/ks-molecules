module

public import MolecularGround.Fractional.TrimerFilledLowest

/-! The rank-uniform Gram bound and the doubled-site chord estimate used
in the mirror-even trimer bridge comparison. -/

open Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : R3 → H} {G : Fin 3 → R3 → H} {ρ : R3 → ℝ} {T : ℝ}

/-- The actual orbital factor cap bounds each quadratic Gram evaluation. -/
theorem factor_gram_cap (h : IsFactor U G ρ T) (z : H) :
    (∫ x, ⟪z, U x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  let ξ : R3 → ℝ := fun x => ⟪z, U x⟫_ℝ
  have hξ : MemLp ξ 2 volume := (innerSL ℝ z).comp_memLp' h.gradient.memLp
  let b : H := ∫ x, ξ x • U x
  let A : ℝ := ∫ x, ξ x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : ‖b‖ ^ 2 ≤ 2 * A := h.cap ξ hξ
  have hinner : ⟪z, b⟫_ℝ = A := by
    rw [show b = ∫ x, ξ x • U x from rfl,
      ← integral_inner (L2Limit.integrable_smul hξ h.gradient.memLp)]
    simp only [real_inner_smul_right, ξ, A, pow_two]
  have hle : A ≤ ‖z‖ * ‖b‖ := hinner ▸ real_inner_le_norm z b
  change A ≤ 2 * ‖z‖ ^ 2
  by_cases h0 : A = 0
  · rw [h0]
    positivity
  have hsq : A ^ 2 ≤ ‖z‖ ^ 2 * (2 * A) := by
    calc
      _ ≤ (‖z‖ * ‖b‖) ^ 2 := pow_le_pow_left₀ hA hle 2
      _ = ‖z‖ ^ 2 * ‖b‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
  exact (mul_le_mul_iff_left₀ hpos).1 (by nlinarith)

/-- The bound for the unit vector field obtained by dividing by the square
root of the density. It uses the same factor and retains the exact cap. -/
theorem factor_normalized_gram_cap (h : IsFactor U G ρ T) (hp : ∀ x, 0 < ρ x) (z : H) :
    Integrable (fun x => ρ x * ⟪z, (√(ρ x))⁻¹ • U x⟫_ℝ ^ 2) ∧
      (∫ x, ρ x * ⟪z, (√(ρ x))⁻¹ • U x⟫_ℝ ^ 2) ≤ 2 * ‖z‖ ^ 2 := by
  have hξ : MemLp (fun x => ⟪z, U x⟫_ℝ) 2 volume :=
    (innerSL ℝ z).comp_memLp' h.gradient.memLp
  have he (x : R3) : ρ x * ⟪z, (√(ρ x))⁻¹ • U x⟫_ℝ ^ 2 = ⟪z, U x⟫_ℝ ^ 2 := by
    rw [real_inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt (hp x).le,
      ← mul_assoc, mul_inv_cancel₀ (hp x).ne', one_mul]
  simp_rw [he]
  exact ⟨hξ.integrable_sq, factor_gram_cap h z⟩

omit [CompleteSpace H] in
/-- When the last two unit site vectors agree by mirror symmetry, testing
on their common vector forces the first vector's overlap to be small. -/
theorem doubled_site_chord_lower {a b c : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hbc : b = c)
    {δ : ℝ}
    (hGram : ∀ z : H, ⟪z, a⟫_ℝ ^ 2 + ⟪z, b⟫_ℝ ^ 2 + ⟪z, c⟫_ℝ ^ 2 ≤ (2 + δ) * ‖z‖ ^ 2) :
    4 - 4 * √δ ≤ ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 := by
  subst c
  have h := hGram b
  rw [real_inner_self_eq_norm_sq, hb] at h
  have hsq : ⟪b, a⟫_ℝ ^ 2 ≤ δ := by linarith
  have hover := (le_abs_self ⟪b, a⟫_ℝ).trans (Real.abs_le_sqrt hsq)
  rw [norm_sub_sq_real, ha, hb, real_inner_comm b a]
  linarith

omit [CompleteSpace H] in
/-- A unit site's quadratic evaluation changes by at most twice the
distance to a unit frame value. The estimate is independent of rank. -/
theorem site_gram_eval_le {u a z : H} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) :
    ⟪z, a⟫_ℝ ^ 2 ≤ ⟪z, u⟫_ℝ ^ 2 + 2 * ‖u - a‖ := by
  have hva := (abs_real_inner_le_norm z a).trans_eq (by rw [hz, ha, mul_one])
  have hvu := (abs_real_inner_le_norm z u).trans_eq (by rw [hz, hu, mul_one])
  have hd := (abs_real_inner_le_norm z (u - a)).trans_eq (by rw [hz, one_mul])
  rw [inner_sub_right] at hd
  have hsum : |⟪z, u⟫_ℝ + ⟪z, a⟫_ℝ| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  calc
    _ ≤ ⟪z, u⟫_ℝ ^ 2 + |⟪z, u⟫_ℝ - ⟪z, a⟫_ℝ| * |⟪z, u⟫_ℝ + ⟪z, a⟫_ℝ| := by
      rw [← abs_mul, show (⟪z, u⟫_ℝ - ⟪z, a⟫_ℝ) * (⟪z, u⟫_ℝ + ⟪z, a⟫_ℝ) =
        ⟪z, u⟫_ℝ ^ 2 - ⟪z, a⟫_ℝ ^ 2 by ring]
      linarith [neg_le_abs (⟪z, u⟫_ℝ ^ 2 - ⟪z, a⟫_ℝ ^ 2)]
    _ ≤ _ := by
      have hprod := mul_le_mul hd hsum (abs_nonneg _) (norm_nonneg _)
      linarith

omit [CompleteSpace H] in
/-- Disjoint site regions transfer the continuous weighted Gram bound to
the three site vectors with the explicit integrated distance loss. -/
theorem site_gram_le_of_integrated_frame {A : Fin 3 → Set R3} {a : Fin 3 → H}
    {u : R3 → H} {ν : R3 → ℝ} {B : ℝ} (z : H) (hz : ‖z‖ = 1)
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (ha : ∀ i, ‖a i‖ = 1) (hu : ∀ᵐ x, ‖u x‖ = 1) (hν : ∀ᵐ x, 0 ≤ ν x)
    (hνI : Integrable ν)
    (hGramI : Integrable (fun x => ν x * ⟪z, u x⟫_ℝ ^ 2))
    (hGram : (∫ x, ν x * ⟪z, u x⟫_ℝ ^ 2) ≤ B)
    (hErr : ∀ i, IntegrableOn (fun x => ν x * ‖u x - a i‖) (A i)) :
    ∑ i, (∫ x in A i, ν x) * ⟪z, a i⟫_ℝ ^ 2 ≤
      B + 2 * ∑ i, ∫ x in A i, ν x * ‖u x - a i‖ := by
  have hsite (i : Fin 3) :
      (∫ x in A i, ν x) * ⟪z, a i⟫_ℝ ^ 2 ≤
        (∫ x in A i, ν x * ⟪z, u x⟫_ℝ ^ 2) + 2 * ∫ x in A i, ν x * ‖u x - a i‖ := by
    have hi := hGramI.integrableOn (s := A i)
    have hle : ∀ᵐ x ∂volume.restrict (A i), ν x * ⟪z, a i⟫_ℝ ^ 2 ≤
        ν x * ⟪z, u x⟫_ℝ ^ 2 + 2 * (ν x * ‖u x - a i‖) :=
      ae_restrict_of_ae ((hu.and hν).mono fun x hx => by
        have ht := mul_le_mul_of_nonneg_left (site_gram_eval_le hx.1 (ha i) hz) hx.2
        rw [mul_add] at ht
        linarith)
    have ht := integral_mono_ae ((hνI.integrableOn (s := A i)).mul_const (⟪z, a i⟫_ℝ ^ 2))
      (hi.add ((hErr i).const_mul 2)) hle
    rw [integral_mul_const] at ht
    change _ ≤ ∫ x in A i, ν x * ⟪z, u x⟫_ℝ ^ 2 + 2 * (ν x * ‖u x - a i‖) at ht
    rw [integral_add hi ((hErr i).const_mul 2), integral_const_mul] at ht
    exact ht
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsite i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← integral_iUnion_fintype hA hdisj (fun i => hGramI.integrableOn)] at hsum
  have hbound : (∫ x in ⋃ i, A i, ν x * ⟪z, u x⟫_ℝ ^ 2) ≤ B :=
    (setIntegral_le_integral hGramI (hν.mono fun x hx => mul_nonneg hx (sq_nonneg _))).trans hGram
  linarith

end Gram

end MolecularGround.Fractional
