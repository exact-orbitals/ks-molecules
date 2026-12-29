module

public import MolecularGround.Fractional.TrimerLogCutoffPhysicalInputs
public import MolecularGround.Fractional.TrimerLogCutoffFamily
public import MolecularGround.Fractional.TrimerSignedLocalCaps

/-! The fixed signed crossing consumes the remaining two physical odd
carrier bounds at the exact positions needed by the logarithmic test. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- On the fixed north chart, the upper bound at the signed zero and
the lower bound along each slice produce the terminal contradiction. -/
theorem physicalTerminalStrip_inner_not_inInfinitesimalClass {D κ p R μ d L G C k : ℝ}
    (hD : 11 ≤ D) (_hR : 0 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    (hd : 0 < d) (hL : 0 ≤ L) (hG : 0 ≤ G) (hC : 0 ≤ C) (hk : 0 < k)
    {H B v : R3 → ℝ}
    (hOuter : ∀ᶠ n : ℕ in atTop,
      let T := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1)
      T ⊆ chartSource D ∧ (∀ x ∈ T, 2 ≤ north D x) ∧
      crossingChart D '' T ⊆ signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∧
      (∫ x in crossingChart D '' T, ∑ i, partialDeriv i B x ^ 2) ≤ G * (n : ℝ) ^ 2)
    (hSlice : ∀ r ≥ R, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      let b := fun t => B (crossingChart D (chartPoint r t ζ))
      ContinuousOn b (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ b (interior (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv b t ∧ deriv b t ≤ L) ∧
      ∃ root ∈ Icc (2 * μ) (1 - 2 * μ), b root = 0)
    (hUpper : ∀ r ≥ R, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      let x := crossingChart D (chartPoint r t ζ)
      B x = 0 → H x ≤ C * (carrierWeight κ p r / r ^ 2))
    (hLower : ∀ r ≥ R, ∀ ζ ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ t ∈ Icc μ (1 - μ),
      let x := crossingChart D (chartPoint r t ζ)
      k * carrierWeight κ p r * |B x| ≤ H x) :
    let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1}
    ContDiffOn ℝ ∞ H Ω → (∀ x ∈ Ω, 0 < H x) →
    (∀ x ∈ Ω, Δ H x = 2 * v x * H x) → ContDiffOn ℝ ∞ B Ω →
    ¬ InInfinitesimalClass v := by
  intro Ω hH hHP hEq hB
  have hD0 : 0 < D := by linarith
  have hΩ : IsOpen Ω :=
    (signedExteriorCap_isOpen hD0.ne' _).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  let K := (4 * C + 1) / (k * d)
  have hK : 0 < K := by dsimp [K]; positivity
  let T : LogAnnularStripData D Ω H B :=
    { l := 0, u := 1, z₀ := 1 / 2, z₁ := 3 / 2
      l_inner := μ, u_inner := 1 - μ, z₀_inner := 3 / 4, z₁_inner := 5 / 4
      outer_x := by norm_num
      outer_z := by norm_num
      inner_x := by linarith
      inner_z := by norm_num
      inner_x_sub := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
      inner_z_sub := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
      ref_in_chart := ?_
      northMin := 2
      northMin_pos := by norm_num
      slope := d
      slope_pos := hd
      displacement := K
      displacement_pos := hK
      strip := L * K
      strip_nonneg := mul_nonneg hL hK.le
      gradient := G
      gradient_nonneg := hG
      outer_tail := ?_
      root_tail := ?_
      doubling_tail := ?_ }
  · exact T.not_inInfinitesimalClass hD0 hΩ hH hHP hEq hB
  · intro x hx
    have he : chartPoint (x 0) (x 1) (x 2) = x := by ext i; fin_cases i <;> rfl
    have H := chartPoint_mem_box.mp (show chartPoint (x 0) (x 1) (x 2) ∈
      chartBox (Ioo (1 / 2 : ℝ) 3) (Ioo (1 / 2 : ℝ) (3 / 2)) (Ioo (0 : ℝ) 1) by rwa [he])
    change 0 < x 0 ∧ 0 < D ^ 2 - x 1 ^ 2 - x 2 ^ 2
    have hX := pow_le_pow_left₀ H.2.2.1.le H.2.2.2.le 2
    have hZ := pow_le_pow_left₀ (show 0 ≤ x 2 by linarith [H.2.1.1]) H.2.1.2.le 2
    exact ⟨by linarith [H.1.1],by nlinarith [sq_nonneg (D - 11)]⟩
  · obtain ⟨N,hN⟩ := exists_nat_ge (2 : ℝ)
    filter_upwards [hOuter,eventually_ge_atTop N] with n h hn
    obtain ⟨hSrc,hNorth,hCap,hGrad⟩ := h
    refine ⟨hSrc,hNorth,?_,hGrad⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hCap ⟨x,hx,rfl⟩,?_⟩
    have he : chartPoint (x 0) (x 1) (x 2) = x := by ext i; fin_cases i <;> rfl
    have H := chartPoint_mem_box.mp (show chartPoint (x 0) (x 1) (x 2) ∈
      chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1) by rwa [he])
    have hn2 : 2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    change 0 < crossingChart D x 1
    rw [crossingChart_second]
    exact div_pos (mul_pos (by linarith [H.1.1]) (by linarith [H.2.1.1])) hD0
  · obtain ⟨N,hN⟩ := exists_nat_ge (2 * R)
    filter_upwards [eventually_ge_atTop N] with n hn r hr ζ hζ
    have hnR : 2 * R ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    obtain ⟨_,hBd,hS,root,hRt,hZero⟩ := hSlice r (by linarith [hr.1]) ζ hζ
    exact ⟨hBd,fun t ht => (hS t ht).1,root,⟨by linarith [hRt.1],by linarith [hRt.2]⟩,hZero⟩
  · obtain ⟨N,hN⟩ := exists_nat_ge (max (max (K / μ) R) 1)
    filter_upwards [eventually_ge_atTop N] with n hn r hr ζ hζ
    have hnR : max (max (K / μ) R) 1 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    have hrr : max (max (K / μ) R) 1 ≤ r := hnR.trans hr.1
    have hrR : R ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hrr)
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hrr
    have hr0 : 0 < r := by linarith
    have hζ' : ζ ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
    obtain ⟨hBc,hBd,hS,root,hRt,hZero⟩ := hSlice r hrR ζ hζ'
    have hRoot : root ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hRt.1],by linarith [hRt.2]⟩
    have hKr : K / r ^ 2 ≤ μ := by
      have hh := (div_le_iff₀ hμ).1 ((le_max_left _ _).trans ((le_max_left _ _).trans hrr))
      apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
      calc
        K ≤ r * μ := hh
        _ ≤ r ^ 2 * μ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (r - 1)]) hμ.le
        _ = μ * r ^ 2 := mul_comm _ _
    have hDispInner : root + K / r ^ 2 ∈ Icc μ (1 - μ) :=
      ⟨by linarith [hRt.1, show 0 ≤ K / r ^ 2 by positivity], by linarith [hRt.2]⟩
    obtain ⟨hSh,_,hDisp,hDouble,hSmall⟩ := logCrossing_slice_data_at_displaced hC hk hd hL hr0
      (w := carrierWeight κ p r) (H := fun t => H (crossingChart D (chartPoint r t ζ))) (Real.exp_pos _) hRoot hZero hBc hBd hS (hUpper r hrR ζ hζ' root hRoot hZero)
      (hLower r hrR ζ hζ _ hDispInner) (by linarith [hRt.2])
    refine ⟨root,root + K / r ^ 2,by linarith [hRt.1],hSh,by linarith [hRt.2],
      hDouble,?_,hSmall⟩
    exact hDisp.le

/-- Bounds on the full rectangle imply the inner terminal hypotheses. -/
theorem physicalTerminalStrip_not_inInfinitesimalClass {D κ p R μ d L G C k : ℝ}
    (hD : 11 ≤ D) (_hR : 0 ≤ R) (hμ : 0 < μ) (hμ1 : μ ≤ 1 / 8)
    (hd : 0 < d) (hL : 0 ≤ L) (hG : 0 ≤ G) (hC : 0 ≤ C) (hk : 0 < k)
    {H B v : R3 → ℝ}
    (hOuter : ∀ᶠ n : ℕ in atTop,
      let T := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1)
      T ⊆ chartSource D ∧ (∀ x ∈ T, 2 ≤ north D x) ∧
      crossingChart D '' T ⊆ signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∧
      (∫ x in crossingChart D '' T, ∑ i, partialDeriv i B x ^ 2) ≤ G * (n : ℝ) ^ 2)
    (hSlice : ∀ r ≥ R, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2),
      let b := fun t => B (crossingChart D (chartPoint r t ζ))
      ContinuousOn b (Icc (0 : ℝ) 1) ∧ DifferentiableOn ℝ b (interior (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ interior (Icc (0 : ℝ) 1), d ≤ deriv b t ∧ deriv b t ≤ L) ∧
      ∃ root ∈ Icc (2 * μ) (1 - 2 * μ), b root = 0)
    (hUpper : ∀ r ≥ R, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      let x := crossingChart D (chartPoint r t ζ)
      B x = 0 → H x ≤ C * (carrierWeight κ p r / r ^ 2))
    (hLower : ∀ r ≥ R, ∀ ζ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      let x := crossingChart D (chartPoint r t ζ)
      k * carrierWeight κ p r * |B x| ≤ H x) :
    let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1}
    ContDiffOn ℝ ∞ H Ω → (∀ x ∈ Ω, 0 < H x) →
    (∀ x ∈ Ω, Δ H x = 2 * v x * H x) → ContDiffOn ℝ ∞ B Ω →
    ¬ InInfinitesimalClass v := by
  intro Ω hH hHP hEq hB
  refine physicalTerminalStrip_inner_not_inInfinitesimalClass hD _hR hμ hμ1 hd hL hG hC hk
    hOuter hSlice hUpper ?_ hH hHP hEq hB
  intro r hr ζ hζ t ht
  exact hLower r hr ζ ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
    t ⟨by linarith [ht.1],by linarith [ht.2]⟩

end MolecularGround.Fractional.ReciprocalCrossing
