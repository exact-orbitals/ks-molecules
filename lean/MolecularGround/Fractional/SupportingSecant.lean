module

public import Mathlib

/-!
# Supporting secants at real particle number

Minimize the greatest chord slope from an integer strictly below the mean.
The strict drop at the ceiling makes one candidate negative. The vanishing
energy per particle then reduces the minimization to a finite set.
-/

open Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- A globally supporting affine line with contacts bracketing the real mean. -/
structure IsSupportingSecant (E : ℕ → ℝ) (N : ℝ) (p q : ℕ) (a b : ℝ) : Prop where
  left : (p : ℝ) < N
  right : N ≤ (q : ℝ)
  slope_neg : b < 0
  lower : ∀ j : ℕ, a + b * j ≤ E j
  left_contact : E p = a + b * p
  right_contact : E q = a + b * q
  finite_contacts : {j : ℕ | E j = a + b * j}.Finite

/-- The two contact counts realize the mean and the line value with the
same convex weights. The weight on the left contact may be zero. -/
theorem IsSupportingSecant.exists_weights {E : ℕ → ℝ} {N a b : ℝ} {p q : ℕ}
    (h : IsSupportingSecant E N p q a b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) * p + t * q = N ∧
      (1 - t) * E p + t * E q = a + b * N := by
  have hd : 0 < (q : ℝ) - p := sub_pos.mpr (h.left.trans_le h.right)
  let t := (N - p) / ((q : ℝ) - p)
  have hmean : (1 - t) * p + t * q = N := by
    dsimp [t]
    field_simp [hd.ne']
    ring
  refine ⟨t, div_pos (sub_pos.mpr h.left) hd,
    (div_le_one hd).2 (sub_le_sub_right h.right _), hmean, ?_⟩
  rw [h.left_contact, h.right_contact, ← hmean]
  ring

private theorem shifted_ratio_tendsto (E : ℕ → ℝ) (c : ℝ)
    (hE : Tendsto (fun j : ℕ => E j / (j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => (E j - c) / (j : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => c / (j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c)
  simpa only [sub_div, sub_zero] using hE.sub h

/-- The supporting negative secant exists under the discrete binding drop at
the ceiling and vanishing energy per particle. The left endpoint remains
strictly below the mean when the mean is integral. -/
theorem exists_supportingSecant (E : ℕ → ℝ) {N : ℝ}
    (hN : 0 < N) (hmono : Antitone E)
    (hdrop : E ⌈N⌉₊ < E (⌈N⌉₊ - 1))
    (hlimit : Tendsto (fun j : ℕ => E j / (j : ℝ)) atTop (𝓝 0)) :
    ∃ (p q : ℕ) (a b : ℝ), IsSupportingSecant E N p q a b := by
  classical
  let Q := ⌈N⌉₊
  let P := Finset.range Q
  have hQ : 0 < Q := by
    change 0 < ⌈N⌉₊
    exact Nat.lt_ceil.mpr (by simpa using hN)
  have hp0 : 0 ∈ P := Finset.mem_range.mpr hQ
  let sec (p q : ℕ) : ℝ := (E q - E p) / ((q : ℝ) - p)
  have hmax (q : ℕ) : ∃ p ∈ P, ∀ i ∈ P, sec i q ≤ sec p q :=
    P.exists_max_image (fun p => sec p q) ⟨0, hp0⟩
  choose p hp hple using hmax
  let f (q : ℕ) : ℝ := sec (p q) q
  have h₀ : f Q < 0 := by
    have hpQ : p Q < Q := Finset.mem_range.mp (hp Q)
    have hprev : p Q ≤ Q - 1 := by omega
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hdrop.trans_le (hmono hprev)))
      (sub_pos.mpr (by exact_mod_cast hpQ))
  have htail₀ := (shifted_ratio_tendsto E (E 0) hlimit).eventually (Ioi_mem_nhds h₀)
  obtain ⟨M, hM⟩ := htail₀.exists_forall_of_atTop
  let S := (Finset.range (max M Q + 1)).filter fun q => Q ≤ q
  have hQS : Q ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right M Q)), le_rfl⟩
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image f ⟨Q, hQS⟩
  have hqQ : Q ≤ q := (Finset.mem_filter.mp hqS).2
  have hfmin (j : ℕ) (hj : Q ≤ j) : f q ≤ f j := by
    by_cases hmem : j ∈ S
    · exact hqmin j hmem
    · have hMj : M ≤ j := by
        have he : ¬ j < max M Q + 1 := fun hh => hmem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hj⟩)
        omega
      have hlt : f Q < sec 0 j := by
        simpa only [f, sec, Nat.cast_zero, sub_zero] using hM j hMj
      exact (hqmin Q hQS).trans (hlt.le.trans (hple j 0 hp0))
  let b := f q
  let a := E (p q) - b * p q
  have hpq : p q < Q := Finset.mem_range.mp (hp q)
  have hden : 0 < (q : ℝ) - p q :=
    sub_pos.mpr (by exact_mod_cast hpq.trans_le hqQ)
  have hb : b < 0 := (hqmin Q hQS).trans_lt h₀
  have hleft : E (p q) = a + b * p q := by dsimp [a]; ring
  have hright : E q = a + b * q := by
    have he : b * ((q : ℝ) - p q) = E q - E (p q) := (div_mul_cancel₀ _ hden.ne')
    dsimp only [a]
    linarith
  have hlowerLeft (j : ℕ) (hj : j < Q) : a + b * j ≤ E j := by
    have hpos : 0 < (q : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj.trans_le hqQ)
    have hh : (E q - E j) / ((q : ℝ) - j) ≤ b := hple q j (Finset.mem_range.mpr hj)
    have hh' := (div_le_iff₀ hpos).1 hh
    linarith
  have hlower (j : ℕ) : a + b * j ≤ E j := by
    by_cases hj : j < Q
    · exact hlowerLeft j hj
    · have hjQ : Q ≤ j := Nat.le_of_not_gt hj
      have hpj : p j < Q := Finset.mem_range.mp (hp j)
      have hpos : 0 < (j : ℝ) - p j := sub_pos.mpr (by exact_mod_cast hpj.trans_le hjQ)
      have hh : b ≤ (E j - E (p j)) / ((j : ℝ) - p j) := hfmin j hjQ
      have hh' := (le_div_iff₀ hpos).1 hh
      linarith [hlowerLeft (p j) hpj]
  have hfinite : {j : ℕ | E j = a + b * j}.Finite := by
    have ht := (shifted_ratio_tendsto E a hlimit).eventually (Ioi_mem_nhds hb)
    obtain ⟨L, hL⟩ := ht.exists_forall_of_atTop
    refine (Finset.range (L + 1)).finite_toSet.subset fun j hj => ?_
    apply Finset.mem_range.mpr
    by_contra! hge
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hlt := (lt_div_iff₀ hjpos).1 (hL j (by omega))
    change E j = a + b * j at hj
    linarith
  exact ⟨p q, q, a, b, Nat.lt_ceil.mp hpq,
    (Nat.le_ceil N).trans (by exact_mod_cast hqQ), hb, hlower, hleft, hright, hfinite⟩

end MolecularGround.Fractional
