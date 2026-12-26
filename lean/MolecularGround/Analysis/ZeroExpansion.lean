module

public import MolecularGround.Analysis.SystemRegular

/-!
# A zero expansion gives every order

If the expansion of a function of a system on a cone is zero in the directions of `𝒰`, then the
averages of the function over `𝒰` have every order (`IsConeSystem.hasOrder_of_isZeroOn`).
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 𝒰 : Set (Config m)}

/-- The factors of a coefficient that vanishes at `X` are zero in the direction of `X`. -/
lemma SeriesCoefficient.factor_eq_zero {Φ : ℝ → OpenTest 𝒞 → Decaying q} (C : SeriesCoefficient Φ)
    (h : C.toLog.IsZeroOn 𝒰) (l : ℝ) {X : Config m} (hX : X ∈ 𝒰) (j : Fin C.size) :
    C.factor j l (‖X‖⁻¹ • X) = 0 := by
  refine Fintype.linearIndependent_iff.1 C.indep (fun j => C.factor j l (‖X‖⁻¹ • X)) ?_ j
  refine Decaying.ext ((Decaying.sum_smul_ae _ _).trans ?_)
  filter_upwards [h l X hX, Decaying.zero_ae (q := q)] with y h2 h3
  rw [h3, ← C.toLog_value, h2]

namespace IsConeSystem

variable {e : Division n m q} {D : ℝ} {γ : Config m → ℝ} {ι : Type} {grade : ι → ℕ}
  {u : ι → Config n → ℂ}

/-- **A zero expansion gives every order.** -/
theorem hasOrder_of_isZeroOn {hγ : IsConeExponent 𝒞 γ}
    {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q} (hΦ : HasSystemSeries e hγ D grade u Φ)
    (C : ∀ i t, SeriesCoefficient (Φ i t)) (h𝒰𝒞 : 𝒰 ⊆ 𝒞) {i : ι}
    (h : ∀ s : ℕ, (C i (grade i - s)).toLog.IsZeroOn 𝒰) (σ : ℝ) :
    HasOrder (decayScale q) 𝒰 (e.family hγ D (u i)) σ := by
  -- The terms vanish for the test functions on `𝒰`.
  have h1 : ∀ t : ℤ, t ≤ grade i → ∀ l, ∀ a : OpenTest 𝒞, (∀ x ∉ 𝒰, a x = 0) → Φ i t l a = 0 := by
    intro t ht l a ha
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = grade i - s := ⟨(grade i - t).toNat, by omega⟩
    rw [(C i _).apply_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_eq_zero_of_ae (ae_of_all _ fun X => ?_), zero_smul]
    by_cases hX : X ∈ 𝒰
    · rw [(hΦ.series i).density_homogeneous hγ.cone (e.family_add hγ D (u i)) (C i _).indep
        (C i _).contDiffOn_factor (C i _).apply_eq j l (h𝒰𝒞 hX),
        (C i _).factor_eq_zero (h s) _ hX, smul_zero, smul_zero, Pi.zero_apply]
    · rw [ha X hX, zero_smul, Pi.zero_apply]
  have h2 := (hΦ.series i).order (grade i) ⌊σ⌋ fun t ht => hΦ.eq_zero ht
  intro K hK hK𝒰 κ hκ
  obtain ⟨k, w, B, hw, hB, h3⟩ := h2 K hK (hK𝒰.trans h𝒰𝒞) κ hκ
  refine ⟨k, w, B, hw, hB, fun a M ha hM l hl => ?_⟩
  have h4 := h3 a M ha hM l hl
  beta_reduce at h4
  rw [Finset.sum_eq_zero, sub_zero] at h4
  · refine h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by linarith [Int.floor_le σ]) hl)) (mul_nonneg hB hM.nonneg)))
  · intro t ht
    rw [h1 t (Finset.mem_Ioc.1 ht).2 l a fun x hx => ha x fun h => hx (hK𝒰 h), smul_zero]

end IsConeSystem

end MolecularGround
