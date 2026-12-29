module

public import MolecularGround.Fractional.TrimerOddLowerComparison
public import MolecularGround.Fractional.TrimerMixedTaggedFloor
public import MolecularGround.Fractional.TrimerProjectedPhysicalOuter

/-! The fractional density gives a lower bound for the same-potential odd
ratio on the inner crossing directions. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

set_option maxHeartbeats 650000 in
theorem eventually_physicalOddLower_of_signedGradient :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
      ∀ (P : PhysicalPair g) {t : ℝ}, 0 < t → t < 1 →
      ∀ {b ρ : R3 → ℝ}, Continuous b →
      b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
        P.neutral P.ion (oneConfig x)).re) →
      Continuous ρ → (∀ x, 0 < ρ x) → ρ =ᵐ[volume] P.density t →
      ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ →
      let κ := P.neutralRate
      let p := κ⁻¹ - 1
      let w := fun x : R3 => carrierWeight κ p ‖x‖
      let B := fun x : R3 => -b x / w x
      let Ω := signedExteriorCap D (D^2 / 2) 6 (EuclideanSpace.single 2 1)
      ∀ {K V : Set R3}, IsCompact K → IsOpen V → K ⊆ V →
      ∀ {R₀ d : ℝ}, 0 < R₀ → 0 < d → outerDirections R₀ V ⊆ Ω →
      (∀ x ∈ outerDirections R₀ V, d^2 / ‖x‖^2 ≤ ∑ i, partialDeriv i B x ^ 2) →
      ∀ {q : R3 → ℝ}, ContDiffOn ℝ ∞ q (outerDirections R₀ V) →
      (∀ x ∈ outerDirections R₀ V, 0 < q x) →
      (∀ᵐ x, x ∈ outerDirections R₀ V → gaugeDrift (fun y => √(ρ y)) q x ≤ 0) →
      ∃ R k : ℝ, 0 < k ∧ ∀ x, R ≤ ‖x‖ → unitDirection x ∈ K → k ≤ q x := by
  obtain ⟨Kₙ,hKₙ,hNorm⟩ := eventually_neutralNorm_siteSum
  obtain ⟨M,F,hM,hF,hOuter⟩ := eventually_physicalProjected_outerCap
  filter_upwards [hNorm,eventually_mixedTagged_floor,eventually_ionRoot_neutralCarrier_invSq,
    hOuter,eventually_rates (ε := 1) (by norm_num),eventually_ge_atTop (4096 : ℝ)]
    with D hNorm hDir hIon hOuter hRate hD
  intro g hg P t ht ht₁ b ρ hb hbe hρ hρP hρe hρs κ p w B Ω K V hK hV hKV R₀ d hR₀ hd hPatch hGrad q hq hqP hqEq
  have hDp : 0 < D := by linarith
  have hκ1 := (hRate g P).1
  have hκ0 : 0 < κ := by linarith
  have hκ2 : κ ≤ 2 := by
    have hO := (hRate g P).2.2.1
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ D by linarith) (abs_nonneg (κ - 1))
    have h : |κ - 1| ≤ 1 := by nlinarith only [hO,hh]
    linarith [(abs_le.mp h).2]
  have hκ : κ ∈ Icc (1 / 2 : ℝ) 2 := ⟨hκ1,hκ2⟩
  have hs (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    exact (sq_le_sq₀ (norm_nonneg _) hDp.le).1
      (by nlinarith [(centeredVertex_geometry D i).2,sq_nonneg D])
  obtain ⟨ρn,hρne,hρnc,hρnn,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨ρi,hρie,hρic,hρin,_⟩ := neutralSmoothDensityData P.hi.1
  have hdens {n : ℕ} (s : State g.molecule (n+1)) : densityOf s.spinor = contactSectorVectorDensity s := by
    unfold densityOf contactSectorVectorDensity
    congr 1
    funext j x
    exact s.length_sq x
  have hρm : ρ = fun x => (1-t)*ρn x + t*ρi x := by
    refine Measure.eq_of_ae_eq (μ := volume) ?_ hρ
      ((continuous_const.mul hρnc).add (continuous_const.mul hρic))
    filter_upwards [hρe,hρne,hρie] with x hx hn hi
    rw [hx]
    change P.density t x = (1-t)*ρn x + t*ρi x
    rw [hn,hi,hdens,hdens,PhysicalPair.density]
  obtain ⟨Ci,Ri,hCi,hRi,hIR⟩ := hIon g hs P hρic hρie
  obtain ⟨uₙ,lₙ,Gₙ,uᵢ,lᵢ,Gᵢ,C,R,hC,hR,huc,hue,hu,hic,hie,hi,hNormSq,hFloor⟩ :=
    hDir g hs P ht ht₁
  let R₁ := max R₀ (max (max R Ri) 1)
  let U := outerDirections R₁ V
  have hR₁ : 0 < R₁ := hR₀.trans_le (le_max_left _ _)
  have hU : IsOpen U := outerDirections_open hR₁ hV
  have hUsub : U ⊆ outerDirections R₀ V := fun x hx =>
    ⟨(show R₀ < ‖x‖ from (le_max_left _ _).trans_lt (show R₁ < ‖x‖ from hx.1)),hx.2⟩
  have hU₀ : U ⊆ ({0}ᶜ : Set R3) :=
    fun _ hx => norm_ne_zero_iff.mp (ne_of_gt (hR₁.trans hx.1))
  have hUR (x : R3) (hx : x ∈ U) : R ≤ ‖x‖ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx.1.le)
  have hURi (x : R3) (hx : x ∈ U) : Ri ≤ ‖x‖ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hx.1.le)
  have hU1 (x : R3) (hx : x ∈ U) : 1 ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx.1.le)
  have hUH (x : R3) (hx : x ∈ U) : D^2 / 2 < ‖x‖ := (hPatch (hUsub hx)).1
  have hUN : U ⊆ (range g.molecule.position)ᶜ := by
    rintro x hx ⟨i,rfl⟩
    nlinarith [hUH (g.position i) hx,hs i,sq_nonneg (D - 4096)]
  let A := fun x => √(ρ x)
  let z := fun x => √(A x / w x)
  have hApos (x : R3) : 0 < A x := Real.sqrt_pos.2 (hρP x)
  have hwpos (x : R3) : 0 < w x := Real.exp_pos _
  have hzpos (x : R3) : 0 < z x := Real.sqrt_pos.2 (div_pos (hApos x) (hwpos x))
  have hA : ContDiffOn ℝ ∞ A U := (hρs.mono hUN).sqrt fun x _ => (hρP x).ne'
  have hw : ContDiffOn ℝ ∞ w U :=
    (((contDiffOn_const.mul contDiffOn_norm).add (contDiffOn_const.mul contDiffOn_log_norm)).exp).mono hU₀
  have hz : ContDiffOn ℝ ∞ z U := (hA.div hw fun x _ => (hwpos x).ne').sqrt fun x _ =>
    (div_pos (hApos x) (hwpos x)).ne'
  have hAz (x : R3) : A x = w x * z x ^ 2 := by
    dsimp only [z]
    rw [Real.sq_sqrt (div_nonneg (hApos x).le (hwpos x).le)]
    field_simp [(hwpos x).ne']
  have hAsq (x : R3) : (A x)^2 = ρ x := Real.sq_sqrt (hρP x).le
  have hρI : Integrable ρ := (P.integrable t).congr hρe.symm
  let u := fun x => taggedMixture (1-t) t (uₙ x) (uᵢ x)
  let l := fun x => taggedMixture (1-t) t (lₙ x) (lᵢ x)
  let G := fun i x => taggedMixture (1-t) t (Gₙ i x) (Gᵢ i x)
  have huH : HasH2Laplacian u G l := taggedMixture_hasH2 hu hi (1-t) t
  have hAe : A =ᵐ[volume] (fun x => ‖u x‖) := by
    filter_upwards [hρe,hNormSq] with x hx hSq
    change √(ρ x) = ‖u x‖
    rw [hx,← hSq,Real.sqrt_sq (norm_nonneg _)]
  have hB : ContDiffOn ℝ ∞ B U :=
    (hOuter g hg P hb hbe hρnc hρne).1.mono (hUsub.trans hPatch)
  obtain ⟨c,hc,hcGrad⟩ := physicalNormalizedProjection_energy_lower P hu.hasH1Gradient
    huc hue hb hbe hU hw (fun x _ => hwpos x) hd hB (fun x hx => hGrad x (hUsub hx))
  have hG := taggedMixture_normalizedEnergy_lower (sub_pos.mpr ht₁) ht.le hc
    (u' := uᵢ) (G' := Gᵢ) hcGrad
  have hF₀ : ∀ᵐ x ∂volume, x ∈ U →
      -(2 * C * (A x)^2 / ‖x‖^2) ≤ ⟪u x,l x⟫_ℝ - (A x)^2 * (Δ w x / w x) := by
    filter_upwards [hAe,hFloor] with x hA₀ hx hxU
    rw [show A x = ‖u x‖ from hA₀]
    exact hx (hUR x hxU)
  have hHalf := taggedHalfPower_gauge_lower huH hU hU₀ hA hw hz hAe (fun x _ => hAz x)
    (fun x _ => hwpos x) (fun x _ => hzpos x) hF₀ hG
  let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - g.position i‖
  let T := Kₙ * (3 * Real.exp (52 + Real.log 2)) + Ci
  let Z := √T
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hzZ (x : R3) (hx : x ∈ U) : z x ≤ Z := by
    have hxCap := hPatch (hUsub hx)
    have hlog := Real.log_le_sub_one_of_pos hDp
    have hExt : D ^ 2 / 2 < ‖x‖ := hxCap.1
    have hDist : Real.log D + 1 / 2 ≤ siteDistance g x := by
      nlinarith [(siteDistance_radius g hs x).2,sq_nonneg (D-4096)]
    have hN := hNorm g hs P ρn hρne hρnc x hDist
    have hN' : √(ρn x) ≤ Kₙ * S x := by
      rwa [siteSum_eq_shifted,show (∑ i, shiftedSite g κ x i) = S x by
        simp only [shiftedSite,dist_eq_norm_sub,S,p]] at hN
    have hCap : S x / w x ≤ 3 * Real.exp (52 + Real.log 2) := by
      simpa only [S,w,hg] using signedEvenCap_siteSum_bound (by linarith : 11 ≤ D) hκ hxCap
    have hNw := ((div_le_div_of_nonneg_right hN' (hwpos x).le).trans_eq (mul_div_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hCap hKₙ.le)
    have hI : √(ρi x) ≤ Ci * (w x / ‖x‖^2) := hIR x (hURi x hx)
    have hI' : √(ρi x) / w x ≤ Ci := by
      apply (div_le_iff₀ (hwpos x)).2
      refine hI.trans (mul_le_mul_of_nonneg_left ?_ hCi)
      have hR2 : 1 ≤ ‖x‖^2 := by nlinarith [hU1 x hx]
      exact div_le_self (hwpos x).le hR2
    have hAUpper : A x ≤ √(ρn x) + √(ρi x) := by
      apply (sq_le_sq₀ (hApos x).le (by positivity)).1
      rw [hAsq,congrFun hρm x]
      have hn := Real.sq_sqrt (hρnn x)
      have hi := Real.sq_sqrt (hρin x)
      have hn' := mul_le_of_le_one_left (hρnn x) (show 1-t ≤ 1 by linarith)
      have hi' := mul_le_of_le_one_left (hρin x) ht₁.le
      nlinarith only [hn,hi,hn',hi',mul_nonneg (Real.sqrt_nonneg (ρn x)) (Real.sqrt_nonneg (ρi x))]
    apply Real.sqrt_le_sqrt
    exact ((div_le_div_of_nonneg_right hAUpper (hwpos x).le).trans_eq (add_div _ _ _)).trans
      (add_le_add hNw hI')
  have hq₁ := hq.mono hUsub
  have hqSup := gaugeDrift_nonpos_of_ae hU hA hq₁ (fun x _ => (hApos x).ne')
    (hqEq.mono fun _ h hx => h (hUsub hx))
  exact exists_oddRatio_inner_lower hκ0 hR₁ (mul_pos (sub_pos.mpr ht₁) hc) hC hZ hK hV hKV
    hρ hρP hρI hA hz hq₁ (fun x hx => ⟨hAsq x,hzpos x,hzZ x hx,hqP x (hUsub hx),
      hqSup x hx,hAz x,hHalf x hx⟩)

end MolecularGround.Fractional.ReciprocalCrossing
