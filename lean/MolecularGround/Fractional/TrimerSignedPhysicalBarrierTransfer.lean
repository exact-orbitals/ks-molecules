module

public import MolecularGround.Fractional.TrimerSignedDifferenceBarrier
public import MolecularGround.Fractional.TrimerPhysicalSignedGauge
public import MolecularGround.Fractional.TrimerSignedReferenceResidual
public import MolecularGround.Fractional.TrimerSignedEvenCap
public import MolecularGround.Fractional.TrimerSignedSliceAssembly
public import MolecularGround.Fractional.TrimerScalarPhysical

/-! The concrete exterior signed barrier consumes only the physical
matching-sphere error. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The exactly matched exterior comparison uses the actual physical
states and globally controlled neutral norm. -/
theorem eventually_signedPhysicalBarrierTransfer :
    ∃ K M C : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      ∀ (c : Fin 3 → ℝ), (∀ i, |c i| ≤ 1) → ∀ δ ≥ 0,
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let R := D * Real.sqrt D
      let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
      let b₀ := fun x : R3 => ∑ i, c i * radialSiteWeight κ p ‖x - g.position i‖
      let ε := max δ (max (32 * (K + 2) * D / (R - D)) (1 / D))
      ε ≤ 1 →
      (∀ x, ‖x‖ = R → |b x - b₀ x| ≤ δ * S x) →
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)
      let w := fun x : R3 => carrierWeight κ p ‖x‖
      let E := fun x : R3 => (b x - b₀ x) / w x
      κ ∈ Icc (1 / 2 : ℝ) 2 ∧ 0 < ε ∧ ContDiffOn ℝ ∞ E Ω ∧
      (∀ x ∈ Ω, |E x| ≤ ε * M) ∧ ∀ x ∈ Ω, |scaledCarrierGauge D κ p E x| ≤ ε * C := by
  obtain ⟨K₀,hK₀,hNorm⟩ := eventually_neutralNorm_siteSum
  obtain ⟨D₀,C₀,hD₀,hC₀,hGauge⟩ := equilateralPhysicalSigned_trace_to_gauge
  let H := 3 * Real.exp (52 + Real.log 2)
  let K := 2 * C₀ * K₀ + 6
  let M := 2 * H
  let C := 2 * K * H + 2 * M
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨K,M,C,hK,hM,hC,?_⟩
  filter_upwards [hNorm,eventually_rates (ε := 1) (by norm_num),
    eventually_ge_atTop D₀,eventually_ge_atTop (4096 : ℝ)] with D hNorm hRates hD hLarge
  intro g hg P b ρ hb hbe hρc hρ c hc δ hδ κ p R S b₀ ε hε₁ hTrace Ω w E
  have hD1 : 1 ≤ D := by linarith
  have hDp : 0 < D := by linarith
  have hκ₁ := (hRates g P).1
  have hI := (hRates g P).2.1
  have hκ₂ : κ ≤ 2 := by
    have H' := (hRates g P).2.2.1
    have hA : |κ - 1| ≤ 1 := by
      nlinarith only [H',mul_le_mul_of_nonneg_left hD1 (abs_nonneg (κ - 1))]
    linarith [(abs_le.mp hA).2]
  have hκ : κ ∈ Icc (1 / 2 : ℝ) 2 := ⟨hκ₁,hκ₂⟩
  have hk0 : 0 < κ := by linarith
  have hs (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    exact (sq_le_sq₀ (norm_nonneg _) hDp.le).1
      (by nlinarith [(centeredVertex_geometry D i).2,sq_nonneg D])
  have hSq : 64 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hDp.le).2 (by linarith)
  have hSqrt : Real.sqrt D < D / 2 := (Real.sqrt_lt hDp.le (by positivity : 0 ≤ D / 2)).2 (by nlinarith)
  have hr : 24 * D + 1548 ≤ R := by
    dsimp [R]
    linarith [mul_le_mul_of_nonneg_left hSq hDp.le]
  have hRfar : R < D ^ 2 / 2 := by
    dsimp [R]
    nlinarith [mul_lt_mul_of_pos_left hSqrt hDp]
  have hRₛ : 0 < R - D := by linarith
  have hR₂ : 2 * D + 8 ≤ R := by linarith
  have hδA : δ ≤ ε := le_max_left _ _
  have hBε : 32 * (K + 2) * D ≤ ε * (R - D) := (div_le_iff₀ hRₛ).1
    ((le_max_left _ _).trans (le_max_right _ _))
  have hεD : 1 / D ≤ ε := (le_max_right _ _).trans (le_max_right _ _)
  have hε : 0 < ε := (one_div_pos.mpr hDp).trans_le hεD
  have hV (x : R3) (hx : R < ‖x‖) : 0 < P.ion.energy - P.neutral.energy - 1 / ‖x‖ := by
    rw [← hI]
    have hR₈ : 8 < ‖x‖ := by linarith
    have hInv : 1 / ‖x‖ < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) hR₈
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hκ₁ 2]
  have hNorm' : ∀ᵐ x, R < ‖x‖ → Real.sqrt (ρ x) ≤ K₀ * S x := by
    refine ae_of_all _ fun x hx => ?_
    have hlog := Real.log_le_sub_one_of_pos hDp
    have hdist : Real.log D + 1 / 2 ≤ siteDistance g x := by
      linarith [(siteDistance_radius g hs x).2]
    have H' := hNorm g hs P ρ hρ hρc x hdist
    rwa [siteSum_eq_shifted,show (∑ i, shiftedSite g κ x i) = S x by
      simp only [shiftedSite,dist_eq_norm_sub,S,p]] at H'
  have hpp : |p * (p + 1)| ≤ 2 := by
    have hp := signedEvenRectangle_power hκ
    have hp' : |p + 1| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    rw [abs_mul]
    exact (mul_le_mul hp hp' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hRef (x : R3) (hx : R < ‖x‖) :
      |Δ b₀ x - 2 * (P.ion.energy - P.neutral.energy - 1 / ‖x‖) * b₀ x| ≤
      2 * (6 * D * S x / ‖x‖ ^ 2) := by
    rw [← hI]
    have h := signedReference_residual hD1 hk0 rfl (by norm_num : (0 : ℝ) ≤ 1) g.position hs c hc
      (x := x) (by linarith)
    have hS : 0 ≤ S x := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg (norm_nonneg _) _)
    refine h.trans ?_
    gcongr
    linarith
  let q := signedDifferenceBarrier D R κ p ε (32 * (K + 2) * D) g.position
  obtain ⟨hq,hqs,hqb,hqL⟩ := signedDifferenceBarrier_bounds hD1 hR₂ hκ hK hδ hδA hε₁ hBε
    g.position hs
  have hΩ : IsOpen Ω := signedExteriorCap_isOpen hDp.ne' _
  have hΩR : Ω ⊆ {x | R < ‖x‖} := fun x hx => hRfar.trans hx.1
  have hCap (x : R3) (hx : x ∈ Ω) : q x / w x ≤ ε * M ∧ S x / w x ≤ H := by
    have hS : S x / w x ≤ H := by
      have H' := signedEvenCap_siteSum_bound (by linarith : 11 ≤ D) hκ hx
      simpa only [S,w,hg] using H'
    have hw : 0 < w x := Real.exp_pos _
    have hq' := (hqb x (hΩR hx).le).2.1
    refine ⟨(div_le_div_of_nonneg_right hq' hw.le).trans ?_,hS⟩
    dsimp [M]
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
  have hTrace' (x : R3) (hx : ‖x‖ = R) : |b x - b₀ x| ≤ ε * S x := by
    apply (hTrace x hx).trans
    exact mul_le_mul_of_nonneg_right hδA
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hQtrace (x : R3) (hx : ‖x‖ = R) : ε * S x ≤ q x := by
    have hB := signedDifferenceBarrier_bounds hD1 hR₂ hκ hK hε.le (le_refl ε) hε₁ hBε
      g.position hs
    exact (hB.2.2.1 x hx.ge).1
  have hres := hGauge D hD g hs P.hn.1 P.hi.1 hk0 hI hr hK₀.le (by norm_num : (0 : ℝ) ≤ 6)
    hε.le hM hb hbe hρc hρ c hNorm' hV hRef hq hqs
    (fun x hx => (hqb x hx).2.2) (fun x hx => by rw [← hI]; exact hqL x hx)
    hTrace' hQtrace hΩ hΩR hCap
  refine ⟨hκ,hε,hres.1,hres.2.1,fun x hx => (hres.2.2 x hx).trans ?_⟩
  exact (scaledSignedSource_le_smallError hD1 hK hH hε.le hM hεD).trans
    (mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [mul_le_mul_of_nonneg_right hpp hM]) hε.le)

end MolecularGround.Fractional.ReciprocalCrossing
