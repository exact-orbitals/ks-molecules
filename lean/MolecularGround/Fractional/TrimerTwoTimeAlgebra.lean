module

public import Mathlib.Analysis.SpecialFunctions.Exp
open Filter

/-! The comparison of the two nontrivial levels from two heat entries. -/

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

/-- Eliminating the standard term bounds the deficit in the trivial term
under the reverse ordering of the physical gaps. -/
theorem two_time_deficit {A B C x y ε : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h₁ : |A+C*x+B*y| ≤ ε) (h₂ : |A+C*x^2+B*y^2| ≤ ε) :
    A*(1-x) ≤ 2*ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₁
  have hl := (abs_le.mp h₁).1
  have hu := (abs_le.mp h₂).2
  have hp := mul_nonneg (mul_nonneg hC hx) (sub_nonneg.mpr hyx)
  have hq := mul_nonneg hA (sub_nonneg.mpr hyx)
  have hm := mul_le_mul_of_nonneg_left hl hy
  have hxε := mul_le_of_le_one_left hε (hyx.trans hx₁)
  nlinarith only [hp, hq, hm, hu, hxε]

private theorem exp_deficit {s η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hs : η ≤ s) :
    η/2 ≤ 1 - Real.exp (-s) := by
  have hη0 : 0 < 1+η := by linarith
  have hc : 1+η ≤ Real.exp η := by simpa only [add_comm] using Real.add_one_le_exp η
  have he : Real.exp (-s) ≤ (1+η)⁻¹ := by
    calc
      Real.exp (-s) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (neg_le_neg hs)
      _ = (Real.exp η)⁻¹ := Real.exp_neg _
      _ ≤ (1+η)⁻¹ := inv_anti₀ hη0 hc
  have h : η/2 ≤ 1-(1+η)⁻¹ := by
    have ht : (1+η)*(1-(1+η)⁻¹) = η := by
      field_simp [hη0.ne']
      ring
    apply (mul_le_mul_iff_right₀ hη0).1
    rw [ht]
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hη₁)]
  linarith

/-- Two small cycle entries, with a positive lower bound on the first gap,
force the standard level strictly below the alternating level. -/
theorem two_time_strict_gap {A B C a b t η ε : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (ht : 0 ≤ t) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hgap : η ≤ t*a) (herror : 2*ε < A*η/2)
    (h₁ : |A + C*Real.exp (-t*a) + B*Real.exp (-t*b)| ≤ ε)
    (h₂ : |A + C*(Real.exp (-t*a))^2 + B*(Real.exp (-t*b))^2| ≤ ε) :
    b < a := by
  by_contra! hab
  let x := Real.exp (-t*a)
  let y := Real.exp (-t*b)
  have htx : 0 ≤ t*a := hη.trans hgap
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hyx : y ≤ x := Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hab ht))
  have hh := two_time_deficit hA hC (Real.exp_pos _).le hx₁ (Real.exp_pos _).le hyx h₁ h₂
  have hlow := mul_le_mul_of_nonneg_left (exp_deficit hη hη₁ hgap) hA
  change A*(1-x) ≤ _ at hh
  rw [← neg_mul] at hlow
  change A*(η/2) ≤ A*(1-x) at hlow
  linarith

/-- The 0.03 exponential margin absorbs constant factors in both cycle
entry errors. -/
theorem eventually_two_time_strict_gap (c A₀ K : ℝ)
    (hc : 0 < c) (hA₀ : 0 < A₀) (hK : 0 ≤ K) :
    ∀ᶠ D : ℝ in atTop, ∀ {A B C a b t ε : ℝ},
      A₀ ≤ A → 0 ≤ C → D ≤ t → c * Real.exp (-247/100*D) ≤ D*a →
      ε ≤ K * Real.exp (-5/2*D) →
      |A + C*Real.exp (-t*a) + B*Real.exp (-t*b)| ≤ ε →
      |A + C*(Real.exp (-t*a))^2 + B*(Real.exp (-t*b))^2| ≤ ε →
      b < a := by
  let c₀ := min c 1
  have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  let M := 4*K/(A₀*c₀)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  filter_upwards [eventually_ge_atTop (1 + (100/3)*M)] with D hD A B C a b t ε
    hA hC ht ha hε h₁ h₂
  have hD0 : 0 < D := by linarith
  have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_right
    ((mul_pos hc (Real.exp_pos _)).le.trans ha) hD0
  let η := c₀ * Real.exp (-247/100*D)
  have hη : 0 ≤ η := mul_nonneg hc₀.le (Real.exp_pos _).le
  have hη₁ : η ≤ 1 := calc
    η ≤ 1 * Real.exp (-247/100*D) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
    _ ≤ 1 := by rw [one_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hgap : η ≤ t*a :=
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ha).trans
      (mul_le_mul_of_nonneg_right ht ha0)
  have hbig : M < Real.exp ((3/100)*D) :=
    (show M < (3/100)*D + 1 by linarith).trans_le (Real.add_one_le_exp _)
  have herror : 2*ε < A*η/2 := by
    have hAB : 0 < A₀*c₀ := mul_pos hA₀ hc₀
    have hex : Real.exp ((3/100)*D) * Real.exp (-5/2*D) =
        Real.exp (-247/100*D) := by rw [← Real.exp_add]; congr 1; ring
    have hm := mul_lt_mul_of_pos_right hbig hAB
    have hM' : M*(A₀*c₀) = 4*K := div_mul_cancel₀ _ hAB.ne'
    rw [hM'] at hm
    have hh := mul_lt_mul_of_pos_right hm (Real.exp_pos (-5/2*D))
    have hh' : 4*K*Real.exp (-5/2*D) < A₀*c₀*Real.exp (-247/100*D) := by
      calc
        _ < Real.exp ((3/100)*D)*(A₀*c₀)*Real.exp (-5/2*D) := hh
        _ = _ := by rw [show Real.exp ((3/100)*D)*(A₀*c₀)*Real.exp (-5/2*D) =
          A₀*c₀*(Real.exp ((3/100)*D)*Real.exp (-5/2*D)) by ring, hex]
    have hend := mul_le_mul_of_nonneg_right hA hη
    dsimp [η] at hend ⊢
    linarith
  exact two_time_strict_gap (hA₀.le.trans hA) hC (hD0.le.trans ht) hη hη₁ hgap herror h₁ h₂

end MolecularGround.Fractional.Trimer
