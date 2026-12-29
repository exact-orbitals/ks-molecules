module

public import MolecularGround.Fractional.TrimerProjectedPhysicalOuter
public import MolecularGround.Fractional.TrimerProjectedGradientFamily

/-! The actual normalized signed projection supplies the terminal
annular geometry and quadratic gradient bound. -/

open Filter MeasureTheory Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

private theorem wideEvenChart {D r ξ ζ : ℝ} (hD : 11 ≤ D) (hr : 0 < r)
    (hξ : ξ ∈ Icc (-1 : ℝ) 2) (hζ : ζ ∈ Icc (0 : ℝ) 2) :
    chartPoint r ξ ζ ∈ chartSource D ∧ 2 < north D (chartPoint r ξ ζ) ∧
    D * ‖unitAngularPoint D ξ ζ - EuclideanSpace.single 2 1‖ ≤ 4 := by
  have hD0 : 0 < D := by linarith
  have hξq : ξ ^ 2 ≤ 4 := by
    have h := abs_le.mpr ⟨by linarith [hξ.1],hξ.2⟩
    have H := pow_le_pow_left₀ (abs_nonneg ξ) h 2
    rw [sq_abs] at H
    nlinarith only [H]
  have hζq : ζ ^ 2 ≤ 4 := by nlinarith [pow_le_pow_left₀ hζ.1 hζ.2 2]
  have hn (t : ℝ) : 4 < northSquare D (chartPoint t ξ ζ) := by
    change 4 < D ^ 2 - ξ ^ 2 - ζ ^ 2
    nlinarith [sq_nonneg (D - 11)]
  have hN (t : ℝ) : 2 < north D (chartPoint t ξ ζ) := by
    unfold north
    exact (Real.lt_sqrt (by norm_num)).2 (by nlinarith [hn t])
  refine ⟨⟨hr,(by norm_num : (0 : ℝ) < 4).trans (hn r)⟩,hN r,?_⟩
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 4)).1
  exact (unitAngularPoint_northCap hD0 (by linarith [hN 1])).trans (by nlinarith)

private theorem wideEvenChart_cap {D r ξ ζ : ℝ} (hD : 11 ≤ D) (hr : D ^ 2 ≤ r)
    (hξ : ξ ∈ Icc (-1 : ℝ) 2) (hζ : ζ ∈ Icc (0 : ℝ) 2) :
    crossingChart D (chartPoint r ξ ζ) ∈
      signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1) := by
  have hD0 : 0 < D := by linarith
  have hr0 : 0 < r := (by positivity : 0 < D ^ 2).trans_le hr
  obtain ⟨hSrc,hNorth,hCap⟩ := wideEvenChart hD hr0 hξ hζ
  have hn : ‖crossingChart D (chartPoint r ξ ζ)‖ = r := norm_crossingChart hD0 hSrc
  change D ^ 2 / 2 < ‖crossingChart D (chartPoint r ξ ζ)‖ ∧
    D * ‖exteriorDirection D (crossingChart D (chartPoint r ξ ζ)) - _‖ < 6
  refine ⟨by rw [hn]; nlinarith,?_⟩
  unfold exteriorDirection
  rw [hn]
  rw [max_eq_right hr,chartPoint_radial_unitAngular,smul_smul,inv_mul_cancel₀ hr0.ne',one_smul]
  exact hCap.trans_lt (by norm_num)

private theorem chartPoint_evaluate (x : R3) : chartPoint (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- On the exact outer cutoff boxes the actual projected scalar has
the uniform-in-radius quadratic gradient bound. -/
theorem eventually_physicalProjected_annuli :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)
      let B := fun x : R3 => -b x / carrierWeight κ p ‖x‖
      ContDiffOn ℝ ∞ B Ω ∧
      ∃ G : ℝ, 0 ≤ G ∧ ∀ᶠ n : ℕ in atTop,
        let T := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1)
        T ⊆ chartSource D ∧ (∀ x ∈ T, 2 ≤ north D x) ∧ crossingChart D '' T ⊆ Ω ∧
        (∫ x in crossingChart D '' T, ∑ i, partialDeriv i B x ^ 2) ≤ G * (n : ℝ) ^ 2 := by
  obtain ⟨M,F,hM,hF,hOuter⟩ := eventually_physicalProjected_outerCap
  filter_upwards [hOuter,eventually_ge_atTop (11 : ℝ)] with D hOuter hD
  intro g hg P b ρ hb hbe hρc hρ κ p Ω B
  obtain ⟨hB,hSource⟩ := hOuter g hg P hb hbe hρc hρ
  refine ⟨hB,?_⟩
  let U := chartBox (Ioo (1 / 4 : ℝ) 4) (Ioo (0 : ℝ) 2) (Ioo (-1 : ℝ) 2)
  let R₀ := 4 * D ^ 2
  let w := fun x : R3 => carrierWeight κ p ‖x‖
  have hD0 : 0 < D := by linarith
  have hU : IsOpen U := chartBox_isOpen isOpen_Ioo isOpen_Ioo isOpen_Ioo
  have hUM (x : R3) (hx : x ∈ U) :
      x 0 ∈ Ioo (1 / 4 : ℝ) 4 ∧ x 2 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (-1 : ℝ) 2 :=
    chartPoint_mem_box.mp (by rwa [chartPoint_evaluate])
  have hUSrc : U ⊆ chartSource D := by
    intro x hx
    obtain ⟨hr,hζ,hξ⟩ := hUM x hx
    have H : chartPoint (x 0) (x 1) (x 2) ∈ chartSource D :=
      (wideEvenChart hD (by linarith [hr.1])
        (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hζ)).1
    rwa [chartPoint_evaluate] at H
  have hKU : chartBox (Icc (1 / 2 : ℝ) 3) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1) ⊆ U := by
    intro x hx
    obtain ⟨hr,hζ,hξ⟩ := chartPoint_mem_box.mp (show chartPoint (x 0) (x 1) (x 2) ∈ _ by
      rwa [chartPoint_evaluate])
    rw [← chartPoint_evaluate x]
    exact chartPoint_mem_box.mpr ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,
      ⟨by linarith [hζ.1],by linarith [hζ.2]⟩,⟨by linarith [hξ.1],by linarith [hξ.2]⟩⟩
  have hΩ : IsOpen Ω := signedExteriorCap_isOpen hD0.ne' _
  have hR₀ : 4 ≤ R₀ := by dsimp [R₀]; nlinarith
  have hSrc : ∀ R ≥ R₀, ∀ x ∈ crossingChart D '' (radialScale R '' U),
      x ∈ Ω ∧ |B x| ≤ M ∧ |gaugeDrift w B x| ≤ (F * D) / ‖x‖ ^ 2 := by
    intro R hR
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨hr,hζ,hξ⟩ := hUM y hy
    have hrr : D ^ 2 ≤ R * y 0 := by
      have hR0 : 0 ≤ R := by linarith
      have h1 := mul_le_mul_of_nonneg_left hr.1.le hR0
      dsimp [R₀] at hR
      linarith
    have hEq : radialScale R y = chartPoint (R * y 0) (y 1) (y 2) := rfl
    have hx : crossingChart D (radialScale R y) ∈ Ω := by
      rw [hEq]
      exact wideEvenChart_cap hD hrr (Ioo_subset_Icc_self hξ) (Ioo_subset_Icc_self hζ)
    exact ⟨hx,hSource _ hx⟩
  obtain ⟨G,hG,hGrad⟩ := projectedGradientFamily_outerBox hD0 hR₀ hM
    (mul_nonneg hF hD0.le) hU hUSrc (fun x hx => (hUM x hx).1) hKU hΩ hB hSrc
  refine ⟨G,hG,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge R₀
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : R₀ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  let T := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc (1 / 2 : ℝ) (3 / 2)) (Icc (0 : ℝ) 1)
  have hTM (x : R3) (hx : x ∈ T) :
      x 0 ∈ Icc ((n : ℝ) / 2) (3 * n) ∧
        x 2 ∈ Icc (1 / 2 : ℝ) (3 / 2) ∧ x 1 ∈ Icc (0 : ℝ) 1 :=
    chartPoint_mem_box.mp (by rwa [chartPoint_evaluate])
  have hWide (x : R3) (hx : x ∈ T) :
      D ^ 2 ≤ x 0 ∧ x 1 ∈ Icc (-1 : ℝ) 2 ∧ x 2 ∈ Icc (0 : ℝ) 2 := by
    obtain ⟨hr,hζ,hξ⟩ := hTM x hx
    exact ⟨by dsimp [R₀] at hnR; nlinarith [hr.1],
      ⟨by linarith [hξ.1],by linarith [hξ.2]⟩,⟨by linarith [hζ.1],by linarith [hζ.2]⟩⟩
  have hLocal (x : R3) (hx : x ∈ T) : x ∈ chartSource D ∧ 2 ≤ north D x := by
    obtain ⟨hr,hξ,hζ⟩ := hWide x hx
    have H := wideEvenChart hD (show 0 < x 0 by nlinarith) hξ hζ
    rw [chartPoint_evaluate] at H
    exact ⟨H.1,H.2.1.le⟩
  refine ⟨fun x hx => (hLocal x hx).1,fun x hx => (hLocal x hx).2,?_,hGrad n hnR⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hr,hξ,hζ⟩ := hWide x hx
  simpa only [chartPoint_evaluate] using wideEvenChart_cap hD hr hξ hζ

end MolecularGround.Fractional.ReciprocalCrossing
