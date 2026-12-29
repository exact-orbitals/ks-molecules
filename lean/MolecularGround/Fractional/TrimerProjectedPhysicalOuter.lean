module

public import MolecularGround.Fractional.TrimerSignedPhysicalBarrierTransfer

/-! The normalized actual projected channel has bounded amplitude
and inverse-square drift on the full outer cap, independently of matching. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem eventually_physicalProjected_outerCap :
    ∃ M F : ℝ, 0 ≤ M ∧ 0 ≤ F ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → ρ =ᵐ[volume] densityOf P.neutral.spinor →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let Ω := signedExteriorCap D (D ^ 2 / 2) 6 (EuclideanSpace.single 2 1)
      let w := fun x : R3 => carrierWeight κ p ‖x‖
      let B := fun x : R3 => -b x / w x
      ContDiffOn ℝ ∞ B Ω ∧ ∀ x ∈ Ω, |B x| ≤ M ∧
        |gaugeDrift w B x| ≤ ((F * D) / ‖x‖ ^ 2) := by
  obtain ⟨K,hK,hNorm⟩ := eventually_neutralNorm_siteSum
  obtain ⟨D₀,C,hD₀,hC,hSrc⟩ := equilateralIon_uniformNormalizedSource
  let H := 3 * Real.exp (52 + Real.log 2)
  let M := 4 * K * H
  let F := (C + 2) * M
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨M,F,hM,hF,?_⟩
  filter_upwards [hNorm,eventually_rates (ε := 1) (by norm_num),
    eventually_ge_atTop D₀,eventually_ge_atTop (4096 : ℝ)] with D hNorm hRates hD hLarge
  intro g hg P b ρ hb hbe hρc hρ κ p Ω w B
  have hDp : 0 < D := by linarith
  have hk1 := (hRates g P).1
  have hI := (hRates g P).2.1
  have hk0 : 0 < κ := by linarith
  have hk2 : κ ≤ 2 := by
    have hO := (hRates g P).2.2.1
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ D by linarith) (abs_nonneg (κ - 1))
    have h : |κ - 1| ≤ 1 := by nlinarith only [hO,hh]
    linarith [(abs_le.mp h).2]
  have hκ : κ ∈ Icc (1 / 2 : ℝ) 2 := ⟨hk1,hk2⟩
  have hs (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    exact (sq_le_sq₀ (norm_nonneg _) hDp.le).1
      (by nlinarith [(centeredVertex_geometry D i).2,sq_nonneg D])
  have hΩ : IsOpen Ω := signedExteriorCap_isOpen hDp.ne' _
  have hExt (x : R3) (hx : x ∈ Ω) : 24 * D + 1548 ≤ ‖x‖ := by
    have hp : D ^ 2 / 2 < ‖x‖ := hx.1
    nlinarith [sq_nonneg (D - 4096)]
  have hΩ₀ : Ω ⊆ ({0}ᶜ : Set R3) :=
    fun x hx => norm_pos_iff.mp (by linarith [hExt x hx])
  have hΩNuc : Ω ⊆ (range g.molecule.position)ᶜ := by
    rintro x hx ⟨i,rfl⟩
    exact (hExt (g.position i) hx).not_gt (by linarith [hs i])
  let e := oneLeaves (0 : Fin 3)
  let W := fun X : Config 1 => carrierWeight κ p ‖pos X 0‖
  let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
  have hNS (x : R3) (hx : x ∈ Ω) : Real.sqrt (ρ x) ≤ K * S x := by
    have hlog := Real.log_le_sub_one_of_pos hDp
    have hDist : Real.log D + 1 / 2 ≤ siteDistance g x := by
      linarith [(siteDistance_radius g hs x).2,hExt x hx]
    have H' := hNorm g hs P ρ hρ hρc x hDist
    rwa [siteSum_eq_shifted,show (∑ i, shiftedSite g κ x i) = S x by
      simp only [shiftedSite,dist_eq_norm_sub,S,p]] at H'
  have hCap (x : R3) (hx : x ∈ Ω) : S x / w x ≤ H := by
    simpa only [S,w,hg] using signedEvenCap_siteSum_bound (by linarith : 11 ≤ D) hκ hx
  have hW (x : R3) : W (oneConfig x) = w x := by simp [W,w,pos_oneConfig]
  have hMass : ∀ᵐ x, x ∈ Ω →
      (∑ σ : Spins 2, Real.sqrt
          (∫ y, ‖normalizedUpGroundFiber e P.neutral W σ (oneConfig x) y‖ ^ 2)) ≤ M := by
    filter_upwards [physical_up_mass_sum_le P.neutral hρ W] with x h hx
    have hw : 0 < w x := Real.exp_pos _
    have hh := h (by rwa [hW])
    rw [hW] at hh
    refine hh.trans ?_
    have hNS' := div_le_div_of_nonneg_right (hNS x hx) hw.le
    rw [mul_div_assoc] at hNS'
    exact mul_le_mul_of_nonneg_left
      (hNS'.trans (mul_le_mul_of_nonneg_left (hCap x hx) hK.le)) (by norm_num) |>.trans_eq (by dsimp [M]; ring)
  have hSmooth := (physicalProjected_contDiffOn P.hn.1 P.hi.1 (0 : Fin 3) hb hbe).mono hΩNuc
  have hGauge := physicalProjected_pointwiseGauge_of_normalization hDp e P.hn.1 P.hi.1
    (hSrc D hD g hs e P.neutral P.ion P.hi.1) hC hM hΩ hΩ₀ hExt hk0 hI hSmooth
    (hbe.mono fun _ h _ => h) hMass
  have hwS : ContDiffOn ℝ ∞ w Ω :=
    ((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp.mono hΩ₀
  have hQ : ContDiffOn ℝ ∞ (fun x => b x / w x) Ω :=
    hSmooth.div hwS (fun _ _ => (Real.exp_pos _).ne')
  refine ⟨hSmooth.neg.div hwS (fun _ _ => (Real.exp_pos _).ne'),fun x hx => ⟨?_,?_⟩⟩
  · dsimp [B]
    rw [neg_div,abs_neg]
    exact hGauge.1 x hx
  · have hd := scaledCarrierGauge_const_mul D κ p (-1)
      ((hQ.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    have hE : B = fun y => (-1 : ℝ) * (b y / w y) := by funext y; simp [B,neg_div]
    rw [← hE] at hd
    have hDg : gaugeDrift w B x = -gaugeDrift w (fun y => b y / w y) x := by
      unfold scaledCarrierGauge at hd
      change (‖x‖ ^ 2 / D ^ 2) * gaugeDrift w B x = -1 *
        ((‖x‖ ^ 2 / D ^ 2) * gaugeDrift w (fun y => b y / w y) x) at hd
      have hr : 0 < ‖x‖ := by linarith [hExt x hx]
      apply mul_left_cancel₀ (ne_of_gt (by positivity : 0 < ‖x‖ ^ 2 / D ^ 2))
      linarith only [hd]
    rw [hDg,abs_neg]
    refine (hGauge.2 x hx).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hp := signedEvenRectangle_power hκ
    have hp' : |p + 1| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hpp : |p * (p + 1)| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hp hp' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    dsimp [F]
    nlinarith [mul_le_mul_of_nonneg_right hpp hM,
      mul_le_mul_of_nonneg_right (show 1 ≤ D by linarith) (show 0 ≤ 2 * M by positivity)]

end MolecularGround.Fractional.ReciprocalCrossing
