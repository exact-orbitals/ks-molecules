module

public import MolecularGround.Fractional.TrimerPhysicalOrthogonalChannel
public import MolecularGround.Fractional.TrimerRigidRepresentation
public import MolecularGround.Fractional.TrimerPhysicalOddBridge
public import MolecularGround.Fractional.TrimerUniformTransport
public import MolecularGround.Fractional.TrimerSelectedTerminal
public import MolecularGround.Fractional.TrimerPhysicalOddZeroUpper

/-! One fixed signed physical pair, on a common interval of fractional occupations. -/

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

def PhysicalInnerRatio : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1/8 → ∀ᶠ D : ℝ in atTop,
    ∀ (g : EquilateralTrimer D), g.position = EquilateralTrimer.centeredVertices D →
    ∀ (P : PhysicalPair g) (b : R3 → ℝ), Continuous b →
    b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re) →
    let B := fun x : R3 => -b x / carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖
    ∀ d : ℝ, 0 < d →
    (∀ s ≥ 2*D^2, ∀ ζ ∈ Icc (1/2 : ℝ) (3/2), ∀ ξ ∈ Ioo (0:ℝ) 1,
      d ≤ deriv (fun u => B (crossingChart D (chartPoint s u ζ))) ξ) →
    ∀ (t : ℝ), 0 < t → t ≤ 1/200000 →
    ∀ (r q : R3 → ℝ), r =ᵐ[volume] P.density t → PositiveRegularDensity (3-t) r →
    ContDiffOn ℝ ∞ r (range g.molecule.position)ᶜ →
    ContDiffOn ℝ ∞ q (rightHalf g) → (∀ x ∈ rightHalf g, 0 < q x) →
    (∀ᵐ x, x ∈ rightHalf g → gaugeDrift (fun y => √(r y)) q x ≤ 0) →
    ∃ R k : ℝ, 0 < k ∧ ∀ s ≥ R, ∀ ζ ∈ Icc (3/4 : ℝ) (5/4), ∀ ξ ∈ Icc μ (1-μ),
      k ≤ q (crossingChart D (chartPoint s ξ ζ))

variable {D t : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)

lemma signed_amplitude_control (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {F : R3 → TaggedSpace 2} (hF : Continuous F) (hFe : F =ᵐ[volume] taggedFiber P.neutral)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re))
    {r : R3 → ℝ} (hr : Continuous r) (hre : r =ᵐ[volume] P.density t) :
    ∀ x, |b x| ≤ 8 * √(r x) := by
  have he : b = sameIonTaggedProjection P.ion ∘ F := (hb.ae_eq_iff_eq volume
    ((sameIonTaggedProjection P.ion).continuous.comp hF)).mp
      (hbe.trans (sameIonTaggedProjection_ae P hFe).symm)
  have hm : ∀ᵐ x, ‖F x‖^2 ≤ 4*r x := by
    filter_upwards [hre,hFe,taggedFiber_norm P.neutral] with x hx hf hn
    rw [hx,hf,hn,PhysicalPair.density]
    linarith [mul_le_mul_of_nonneg_right ht' (contactSectorVectorDensity_nonneg P.neutral x),
      contactSectorVectorDensity_nonneg P.neutral x,
      mul_nonneg ht (contactSectorVectorDensity_nonneg P.ion x)]
  have h : (fun x => max (‖F x‖^2) (4*r x)) = fun x => 4*r x :=
    (show Continuous (fun x => max (‖F x‖^2) (4*r x)) by fun_prop).ae_eq_iff_eq volume
      (by fun_prop) |>.mp (hm.mono fun x hx => max_eq_right hx)
  intro x
  have hu : ‖F x‖^2 ≤ 4*r x := (le_max_left _ _).trans_eq (congrFun h x)
  have hs : ‖F x‖ ≤ 2 * √(r x) := by
    have hp : 0 ≤ r x := by linarith [sq_nonneg ‖F x‖]
    exact le_of_sq_le_sq (by rw [mul_pow,sq_sqrt hp];linarith) (by positivity)
  rw [he]
  exact (sameIonTaggedProjection_abs_le P.hi.1.1 (F x)).trans (by linarith)

lemma odd_cap_subset (hD : 3 ≤ D) (hg : ∀ i, ‖g.position i‖ ≤ D) :
    signedExteriorCap D (D^2/2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1} ⊆ rightHalf g := by
  intro x hx
  refine ⟨hx.2,?_⟩
  rintro ⟨i,rfl⟩
  have h := hx.1.1
  change D^2/2 < ‖g.position i‖ at h
  nlinarith [hg i]

lemma inner_terminal_lower {μ k κ p s ξ ζ : ℝ} {r H b : R3 → ℝ}
    (hD : 3 ≤ D) (hs : 2*D^2 ≤ s) (hμ : 0 < μ)
    (hξ : ξ ∈ Icc μ (1-μ)) (hζ : ζ ∈ Icc (3/4 : ℝ) (5/4))
    (hr : ∀ x, 0 < r x) (hb : ∀ x, |b x| ≤ 8 * √(r x)) (hk : 0 < k)
    (hq : k ≤ H (crossingChart D (chartPoint s ξ ζ)) / √(r (crossingChart D (chartPoint s ξ ζ)))) :
    let x := crossingChart D (chartPoint s ξ ζ)
    k/8 * carrierWeight κ p s * |-b x / carrierWeight κ p ‖x‖| ≤ H x := by
  intro x
  have hp : 0 < D := by linarith
  have hsrc := (signedEvenRectangle_chart hD hs
    (show ξ ∈ Icc (0:ℝ) 1 from ⟨by linarith [hξ.1],by linarith [hξ.2]⟩)
    (show ζ ∈ Icc (1/2:ℝ) (3/2) from ⟨by linarith [hζ.1],by linarith [hζ.2]⟩)).1
  have hn : ‖x‖ = s := norm_crossingChart hp hsrc
  have hw : 0 < carrierWeight κ p s := exp_pos _
  rw [hn,abs_div,abs_neg,abs_of_pos hw,mul_assoc,mul_div_cancel₀ _ hw.ne']
  exact (show k/8 * |b x| ≤ k * √(r x) by
    linarith only [mul_le_mul_of_nonneg_left (hb x) hk.le]).trans
    ((le_div_iff₀ (sqrt_pos.mpr (hr x))).mp hq)

set_option maxHeartbeats 800000 in
theorem centered_obstruction_of_ratio (hInner : PhysicalInnerRatio) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ᶠ D : ℝ in atTop,
      ∀ G : EquilateralTrimer D, G.position = EquilateralTrimer.centeredVertices D →
        ∃ P : PhysicalPair G, ∀ t : ℝ, 0 < t → t < t₀ →
          ∀ w : R3 → ℝ, Represents (3-t) w (P.density t) → ¬ InInfinitesimalClass w := by
  obtain ⟨t₀,ht₀,ht₁,hOdd⟩ := eventually_physical_odd_carrier
  obtain ⟨δ,hδ,hδ0,hMatching⟩ := eventually_physicalMirrorMatchingSphere
  have ha₀ : 0 < 1/(2*√π) := by positivity
  obtain ⟨μ,hμ,hμ1,hTerminal⟩ := eventually_matchingTerminal_inner_not_inInfinitesimalClass
    ha₀ hδ (Eventually.of_forall hδ0)
  obtain ⟨K,M,C,τ,d,U,hK,hM,hC,hτ,hd,hU,hCross⟩ := eventually_signedMatchingCrossing ha₀
  let η := min 1 (τ / (244 * M + 4 * C + 2))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hεlim := tendsto_signedMatching_error K hδ
  refine ⟨t₀,ht₀,by linarith,?_⟩
  filter_upwards [hMatching,hTerminal,hCross,hOdd,eventually_physicalTaggedQ_decay,eventually_oddCarrier_upper_of_neutralQ,
    hInner μ hμ hμ1,hεlim.eventually (Iio_mem_nhds hη),eventually_ge_atTop (3:ℝ)]
    with D hMatching hTerminal hCross hOdd hQ hUpper hInner hεD hD g hg
  have hSize (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    have hSq := (centeredVertex_geometry D i).2
    exact (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ D)).1 (by nlinarith [sq_nonneg D])
  obtain ⟨P,b,a,hm,hb,hbe,ha,hTrace⟩ := hMatching g hSize
  obtain ⟨ρ,hρ,hρc,_⟩ := neutralSmoothDensityData P.hn.1
  obtain ⟨F,hF,hFe,Rn,Cn,_,hCn,hQ⟩ := hQ g hSize P
  let κ := P.neutralRate
  let p := κ⁻¹-1
  let R := D * √D
  let ε := max (δ D) (max (32 * (K + 2) * D / (R - D)) (1 / D))
  have hε₁ : ε ≤ 1 := (show ε < η from hεD).le.trans (min_le_left _ _)
  have hε' : ε * (244 * M + 4 * C + 2) ≤ τ :=
    (le_div_iff₀ (by positivity : 0 < 244 * M + 4 * C + 2)).1
      ((show ε < η from hεD).le.trans (min_le_right _ _))
  have ht : ∀ x, ‖x‖ = R →
      |b x + ∑ i, (a * evenSiteCoefficient i) * radialSiteWeight κ p ‖x-g.position i‖| ≤
        δ D * ∑ i, radialSiteWeight κ p ‖x-g.position i‖ := by
    intro x hx
    have h := hTrace x hx
    rw [siteSum_eq_shifted] at h
    simpa only [shiftedSite,dist_eq_norm_sub] using h
  have hCross' := hCross g hg P hb hbe hρc hρ a ha (δ D) (hδ0 D) hε₁ hε' ht
  have hSlope := hInner g hg P b hb hbe d hd (fun s hs ζ hζ ξ hξ =>
    ((hCross' s hs ζ hζ).2.2.2 ξ (by rwa [interior_Icc])).1)
  refine ⟨P,fun t hpos hsmall w hrep hw => ?_⟩
  obtain ⟨r,H,v,A,hre,hr,hrS,hv,_,hA,hH,hEq,hRatio,hBounds,hDrift⟩ :=
    hOdd g hg P hm t hpos hsmall.le w hw hrep
  have hsmall' := hsmall.le.trans ht₁
  let Ω := signedExteriorCap D (D^2/2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1}
  have hΩ : IsOpen Ω :=
    (signedExteriorCap_isOpen (by linarith : D ≠ 0) _).inter
      (isOpen_lt continuous_const (by fun_prop))
  have hs : Ω ⊆ rightHalf g := odd_cap_subset hD hSize
  obtain ⟨C₀,R₁,hC₀,_,hu⟩ := hUpper g hSize P (show t ∈ Icc (0:ℝ) 1 from
    ⟨hpos.le,by linarith⟩) hF hFe hb hbe hr.continuous hre hΩ (hH.continuousOn.mono hs)
      hA.le hCn (ae_of_all _ fun x hx => (hBounds x (hs hx)).2) hQ
  have hu' := terminalOddUpper_from_radial hD hu
  obtain ⟨R₂,k,hk,hk'⟩ := hSlope t hpos hsmall' r (fun x => H x / √(r x)) hre hr hrS hRatio
    (fun x hx => div_pos (hBounds x hx).1 (sqrt_pos.mpr (hr.positive x))) hDrift
  have hab := signed_amplitude_control P hpos.le (by linarith) hF hFe hb hbe hr.continuous hre
  refine hTerminal g hg P hb hbe hρc hρ a ha ht (hH.mono hs) (fun x hx => (hBounds x (hs hx)).1) (fun x hx => hEq x (hs hx))
    (R₀ := max (max R₁ (2*D^2)) R₂) hC₀ (show 0 < k/8 by positivity)
    (fun s hs' => hu' s ((le_max_left _ _).trans hs')) ?_ hv
  intro s hs' ζ hζ ξ hξ
  exact inner_terminal_lower hD ((le_max_right _ _).trans ((le_max_left _ _).trans hs')) hμ
    hξ hζ hr.positive hab hk (hk' s ((le_max_right _ _).trans hs') ζ hζ ξ hξ)

theorem uniform_obstruction_of_ratio (hInner : PhysicalInnerRatio) : UniformTrimerObstruction :=
  uniformTrimerObstruction_of_centered (centered_obstruction_of_ratio hInner) RigidPlacement.pullback

end MolecularGround.Fractional.ReciprocalCrossing
