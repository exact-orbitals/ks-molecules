module

public import MolecularGround.Fractional.TrimerSignedEvenFarSlopes
public import MolecularGround.Fractional.TrimerSignedSliceAssembly

/-! A physically small signed radial-gauge error gives the exact
slice-root and two-sided slope conditions for the terminal argument. -/

open Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A uniform bound for the physical transverse error in the fixed north chart. -/
private theorem evenChordSlope_bound {D κ p M C : ℝ} (hD : 3 ≤ D)
    (hκ : |κ| ≤ 2) (hp : |p| ≤ 1) (hM : 0 ≤ M) :
    carrierChordSlope D κ p (2 * M) C + 4 * M ≤ 244 * M + 4 * C + 2 := by
  have hDsq : 1 ≤ D ^ 2 := by nlinarith
  have hEight : 8 / D ^ 2 ≤ 8 := div_le_self (by norm_num) hDsq
  have hPower : 2 * |p| / D ^ 2 ≤ 2 := (div_le_self (by positivity) hDsq).trans (by linarith)
  have H : 4 + (8 / D ^ 2 + 8 * (2 * |κ| + 2 * |p| / D ^ 2)) ≤ 60 := by
    linarith only [hκ,hEight,hPower]
  unfold carrierChordSlope
  linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 2 * M by positivity)]

/-- Uniform stability of the physical signed slice under its checked
exterior operator and amplitude errors. The supplied spatial function
already has the phase in which the leading reference is increasing. -/
theorem exists_signedEvenPhysical_root_and_slopes {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ D₀ τ d U : ℝ, 3 ≤ D₀ ∧ 0 < τ ∧ 0 < d ∧ 0 ≤ U ∧
      ∀ D ≥ D₀, ∀ κ ∈ Icc (1 / 2 : ℝ) 2, ∀ r ≥ 2 * D ^ 2,
      ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ a ∈ Icc a₀ 1,
      ∀ {ε M C : ℝ}, 0 < ε → 0 ≤ M → 0 ≤ C →
      ε * (244 * M + 4 * C + 2) ≤ τ →
      let p := κ⁻¹ - 1
      let sites := EquilateralTrimer.centeredVertices D
      let w := fun x : R3 => carrierWeight κ p ‖x‖
      let b₀ := fun x : R3 => ∑ i, (a * evenSiteCoefficient i) *
        radialSiteWeight κ p ‖x - sites i‖
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)
      ∀ {E : R3 → ℝ}, ContDiffOn ℝ ∞ E Ω →
      (∀ x ∈ Ω, |E x| ≤ ε * M) →
      (∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ ε * C) →
      let B := fun t => b₀ (crossingChart D (chartPoint r t ζ)) /
        w (crossingChart D (chartPoint r t ζ)) + E (crossingChart D (chartPoint r t ζ))
      ContinuousOn B (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ B (interior (Icc (0 : ℝ) 1)) ∧
      (∃ root ∈ Ioo (0 : ℝ) 1, B root = 0) ∧
      ∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv B t ∧ deriv B t ≤ U := by
  obtain ⟨D₀,τ₀,d₀,U₀,hD₀,hτ₀,hd₀,hU₀,hRef⟩ := exists_signedEvenReference_farSlopes ha₀
  let τ := min τ₀ (d₀ / 2)
  have hτ := lt_min hτ₀ (half_pos hd₀)
  refine ⟨D₀,τ,d₀ / 2,U₀ + τ,hD₀,hτ,half_pos hd₀,by positivity,?_⟩
  intro D hD κ hκ r hr ζ hζ a ha ε M C hε hM hC hSmall p sites w b₀ Ω E hE hAmp hSource B
  let Q := fun t => ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p
    (referenceDistance D r ζ (sites i) t) / carrierWeight κ p r
  let Bs := fun x => b₀ x / w x + E x
  have hD3 := hD₀.trans hD
  have hD2 : 2 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hR : D ^ 2 / 2 < D ^ 2 := by nlinarith
  have hk0 : 0 < κ := by linarith [hκ.1]
  have hp0 : 0 ≤ 1 + p := by dsimp [p]; linarith [inv_pos.mpr hk0]
  have hκD : 1 + p ≤ κ * D ^ 2 := by
    have H : 1 ≤ κ * D := by
      have hMul := mul_le_mul hκ.1 hD3 (by norm_num : (0 : ℝ) ≤ 3) hk0.le
      linarith [hMul]
    have hH := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) H 2
    dsimp [p]
    rw [show 1 + (κ⁻¹ - 1) = 1 / κ by simp [one_div]]
    apply (div_le_iff₀ hk0).2
    nlinarith only [hH]
  obtain ⟨hQc,hQd,hQl,hQu,hQ'⟩ := hRef D hD κ hκ r hr ζ hζ a ha
  have hBd : DifferentiableOn ℝ Q (interior (Icc (0 : ℝ) 1)) := hQd.mono interior_subset
  have hSlope (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      d₀ / 2 + τ ≤ deriv Q t ∧ deriv Q t ≤ U₀ + τ - τ := by
    obtain ⟨hL,hU⟩ := hQ' t (interior_subset ht)
    constructor
    · linarith only [hL,min_le_right τ₀ (d₀ / 2)]
    · linarith only [hU]
  have hChart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |t| < 2 ∧ 2 < north D (chartPoint 1 t ζ) ∧
        D * ‖unitAngularPoint D t ζ - EuclideanSpace.single 2 1‖ ≤ 3 :=
    by
      obtain ⟨_,_,hm,hN,hCap,_⟩ := signedEvenRectangle_chart hD3 hr ht hζ
      exact ⟨hm,hN,hCap⟩
  have hComparison (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Bs (crossingChart D (chartPoint r t ζ)) = Q t + E (crossingChart D (chartPoint r t ζ)) := by
    have ht' := (signedEvenRectangle_chart hD3 hr ht hζ).1
    dsimp [Bs,b₀,w,Q,referenceDistance]
    rw [norm_crossingChart hD0 ht', Finset.sum_div]
    rfl
  have hK := evenChordSlope_bound (C := C) hD3
    (by rw [abs_of_pos hk0]; exact hκ.2) (signedEvenRectangle_power hκ) hM
  have hSmall' : ε * M ≤ τ ∧
      ε * (((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + 2 / 2)) ≤ τ := by
    constructor
    · exact (mul_le_mul_of_nonneg_left (by linarith) hε.le).trans hSmall
    · rw [show ((carrierChordSlope D κ p (2 * M) C + 4 * M) / 2) * (1 + 2 / 2) =
        carrierChordSlope D κ p (2 * M) C + 4 * M by ring]
      exact (mul_le_mul_of_nonneg_left hK hε.le).trans hSmall
  have h6 : (3 : ℝ) + 3 = 6 := by norm_num
  exact signedLocalComparison_root_and_slopes hD2 hR hM hC hp0 hκD hε hr
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (by simpa only [h6] using hE)
    (by simpa only [h6] using hAmp) (by simpa only [h6] using hSource) hQc hBd
    (hQl.trans_le (neg_le_neg (min_le_left _ _))) ((min_le_left _ _).trans_lt hQu)
    hSlope hChart hComparison hSmall'

end MolecularGround.Fractional.ReciprocalCrossing
