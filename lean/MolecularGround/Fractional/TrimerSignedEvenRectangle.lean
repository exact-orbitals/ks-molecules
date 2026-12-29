module

public import MolecularGround.Fractional.TrimerSignedProfile

open Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The far side of the fixed angular rectangle is positive. -/
theorem signedEvenReference_right {κ ζ : ℝ} (hκ : 0 < κ)
    (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 3 / 2) : 0 < signedEvenReference κ ζ 1 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hss : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hζs : ζ < Real.sqrt 3 := by nlinarith [sq_nonneg (Real.sqrt 3 - (3 / 2))]
  have harg : 0 ≤ κ * ζ / 2 := by positivity
  have hcosh : Real.cosh (κ * ζ / 2) ≤ Real.exp (κ * ζ / 2) := by
    rw [Real.cosh_eq]
    have he := Real.exp_le_exp.mpr (show -(κ * ζ / 2) ≤ κ * ζ / 2 by linarith)
    linarith
  have hscaled := mul_lt_mul_of_pos_left hζs (show 0 < κ / 2 by positivity)
  have hexp : -(κ * 1) / (2 * Real.sqrt 3) + κ * ζ / 2 < κ * 1 / Real.sqrt 3 := by
    have he : κ / 2 * Real.sqrt 3 = κ * 1 / Real.sqrt 3 + (κ * 1) / (2 * Real.sqrt 3) := by
      field_simp [hs.ne']
      nlinarith [hss,congrArg (κ * ·) hss]
    rw [he] at hscaled
    rw [show κ * ζ / 2 = κ / 2 * ζ by ring,
      show -(κ * 1) / (2 * Real.sqrt 3) = -(κ * 1 / (2 * Real.sqrt 3)) by ring]
    linarith only [hscaled]
  unfold signedEvenReference
  apply sub_pos.mpr
  refine (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le).trans_lt ?_
  rw [← Real.exp_add]
  exact Real.exp_lt_exp.mpr hexp

/-- Uniform strict side margins on a compact exponent and latitude range. -/
theorem exists_signedEvenReference_rectangle :
    ∃ τ d U : ℝ, 0 < τ ∧ 0 < d ∧ 0 ≤ U ∧
      ∀ κ ∈ Icc (1 / 2 : ℝ) 2, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      signedEvenReference κ ζ 0 < -τ ∧ τ < signedEvenReference κ ζ 1 ∧
      ∀ ξ ∈ Icc (0 : ℝ) 1, d ≤ deriv (signedEvenReference κ ζ) ξ ∧
        deriv (signedEvenReference κ ζ) ξ ≤ U := by
  let K := Icc (1 / 2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) (3 / 2)
  let K' := K ×ˢ Icc (0 : ℝ) 1
  let f : ℝ × ℝ → ℝ := fun p => -signedEvenReference p.1 p.2 0
  let g : ℝ × ℝ → ℝ := fun p => signedEvenReference p.1 p.2 1
  let s : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    (p.1.1 / Real.sqrt 3) * Real.exp (p.1.1 * p.2 / Real.sqrt 3) +
      (p.1.1 / (2 * Real.sqrt 3)) * Real.exp (-(p.1.1 * p.2) / (2 * Real.sqrt 3)) *
        Real.cosh (p.1.1 * p.1.2 / 2)
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(1,1),by norm_num [K]⟩
  have hne' : K'.Nonempty := ⟨((1,1),0),⟨by norm_num [K],by norm_num⟩⟩
  have hf : Continuous f := by
    unfold f signedEvenReference
    fun_prop
  have hg : Continuous g := by
    unfold g signedEvenReference
    fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  obtain ⟨p,hp,hfp⟩ := hc.exists_isMinOn hne hf.continuousOn
  obtain ⟨q,hq,hgq⟩ := hc.exists_isMinOn hne hg.continuousOn
  obtain ⟨t,_,hst⟩ := (hc.prod isCompact_Icc).exists_isMaxOn hne' hs.continuousOn
  have hpp : p.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ p.2 ∈ Icc (1 / 2 : ℝ) (3 / 2) := hp
  have hqq : q.1 ∈ Icc (1 / 2 : ℝ) 2 ∧ q.2 ∈ Icc (1 / 2 : ℝ) (3 / 2) := hq
  have hfp0 : 0 < f p := neg_pos.mpr (signedEvenReference_left
    (by linarith [hpp.1.1]) (by linarith [hpp.2.1]))
  have hgq0 : 0 < g q := signedEvenReference_right
    (by linarith [hqq.1.1]) (by linarith [hqq.2.1]) hqq.2.2
  let τ := min (f p) (g q) / 2
  have hτ : 0 < τ := half_pos (lt_min hfp0 hgq0)
  have hd : 0 < (1 / 2) / Real.sqrt 3 := by positivity
  refine ⟨τ, (1 / 2) / Real.sqrt 3, max (s t) 0, hτ, hd, le_max_right _ _,
    fun κ hκ ζ hζ => ?_⟩
  have hfκ : f p ≤ f (κ,ζ) := hfp ⟨hκ,hζ⟩
  have hgκ : g q ≤ g (κ,ζ) := hgq ⟨hκ,hζ⟩
  have hl : τ < f (κ,ζ) :=
    (show τ < f p by dsimp [τ]; linarith [min_le_left (f p) (g q)]).trans_le hfκ
  have hu : τ < g (κ,ζ) :=
    (show τ < g q by dsimp [τ]; linarith [min_le_right (f p) (g q)]).trans_le hgκ
  refine ⟨by simpa only [f,neg_neg] using neg_lt_neg hl, hu, fun ξ hξ => ⟨?_,?_⟩⟩
  · have hslope := signedEvenReference_slope (ζ := ζ) (by linarith [hκ.1] : 0 < κ) hξ.1
    simp only [mul_zero,zero_div,Real.exp_zero,mul_one] at hslope
    exact (div_le_div_of_nonneg_right hκ.1 (Real.sqrt_nonneg _)).trans hslope
  · rw [(signedEvenReference_deriv κ ζ ξ).deriv]
    exact (show s ((κ,ζ),ξ) ≤ s t from hst ⟨⟨hκ,hζ⟩,hξ⟩).trans (le_max_left _ _)

/-- Positive radial and physical normalization factors preserve the
same rectangle, with uniform margins after bounding their product. -/
theorem exists_scaledSignedEvenReference_rectangle {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    ∃ τ d U : ℝ, 0 < τ ∧ 0 < d ∧ 0 ≤ U ∧
      ∀ κ ∈ Icc (1 / 2 : ℝ) 2, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ a ∈ Icc m M,
      let P := fun ξ => a * signedEvenReference κ ζ ξ
      P 0 < -τ ∧ τ < P 1 ∧
      ∀ ξ ∈ Icc (0 : ℝ) 1, d ≤ deriv P ξ ∧ deriv P ξ ≤ U := by
  obtain ⟨τ,d,U,hτ,hd,hU,h⟩ := exists_signedEvenReference_rectangle
  refine ⟨m * τ,m * d,M * U,by positivity,by positivity,mul_nonneg (hm.le.trans hM) hU,?_⟩
  intro κ hκ ζ hζ a ha P
  obtain ⟨hLeft,hRight,hSlope⟩ := h κ hκ ζ hζ
  have ha0 : 0 < a := hm.trans_le ha.1
  have hτa := mul_le_mul_of_nonneg_right ha.1 hτ.le
  refine ⟨?_,?_,fun ξ hξ => ?_⟩
  · have hlt := mul_lt_mul_of_pos_left hLeft ha0
    dsimp [P]
    rw [mul_neg] at hlt
    linarith only [hlt,hτa]
  · exact hτa.trans_lt (mul_lt_mul_of_pos_left hRight ha0)
  · have hDer := (signedEvenReference_deriv κ ζ ξ)
    have hEq : deriv P ξ = a * deriv (signedEvenReference κ ζ) ξ := by
      rw [hDer.deriv]
      exact (hDer.const_mul a).deriv
    rw [hEq]
    exact ⟨mul_le_mul ha.1 (hSlope ξ hξ).1 hd.le ha0.le,
      mul_le_mul ha.2 (hSlope ξ hξ).2 (hd.le.trans (hSlope ξ hξ).1) (hm.le.trans hM)⟩

/-- The common radial exponential in the centered reference stays
bounded below throughout the far angular slices. -/
theorem signedEvenReference_radialFactor {D κ r : ℝ}
    (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) (hr : 2 * D ^ 2 ≤ r) (hr0 : 0 < r) :
    Real.exp (-(1 / 6 : ℝ)) ≤ Real.exp (-κ * (D ^ 2 / r) / 6) ∧
      Real.exp (-κ * (D ^ 2 / r) / 6) ≤ 1 := by
  have hk : 0 ≤ κ := by linarith [hκ.1]
  have hsmall : D ^ 2 / r ≤ 1 / 2 := (div_le_iff₀ hr0).2 (by linarith)
  have hb : κ * (D ^ 2 / r) ≤ 1 := by
    nlinarith only [mul_le_mul hκ.2 hsmall (by positivity : 0 ≤ D ^ 2 / r) (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : 0 ≤ κ * (D ^ 2 / r) := by positivity
  refine ⟨Real.exp_le_exp.mpr (by linarith),?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

end MolecularGround.Fractional.ReciprocalCrossing
