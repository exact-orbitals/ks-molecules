module

public import MolecularGround.Fractional.TrimerCrossingChart
public import MolecularGround.Fractional.TrimerCrossingSliceEstimates

/-!
# Product box integration in the crossing chart
-/

open Filter MeasureTheory Set
open scoped Interval ContDiff Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def chartPoint (r ξ ζ : ℝ) : R3 := WithLp.toLp 2 ![r, ξ, ζ]

/-- The angular transverse variable is innermost for Fubini integration. -/
def chartProduct : (ℝ × ℝ × ℝ) ≃ᵐ R3 :=
  (((MeasurableEquiv.refl ℝ).prodCongr
      (((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).trans
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.toMeasurableEquiv

private theorem chartProduct_apply (r ζ ξ : ℝ) : chartProduct (r, ζ, ξ) = chartPoint r ξ ζ := by
  ext i
  fin_cases i <;> rfl

private theorem chartProduct_preserving : MeasurePreserving chartProduct volume volume := by
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    ((volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _).comp
      Measure.measurePreserving_swap
  have hprod : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e) volume volume := by
    refine ⟨(MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e).measurable, ?_⟩
    change Measure.map (Prod.map id e) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map _ _ measurable_id he.measurable, Measure.map_id, he.map_eq]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp
    (((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp hprod)

/-- A three-dimensional chart box, in radius, latitude and transverse order. -/
def chartBox (A Z X : Set ℝ) : Set R3 := chartProduct '' (A ×ˢ (Z ×ˢ X))

theorem chartPoint_mem_box {A Z X : Set ℝ} {r ξ ζ : ℝ} :
    chartPoint r ξ ζ ∈ chartBox A Z X ↔ r ∈ A ∧ ζ ∈ Z ∧ ξ ∈ X := by
  rw [← chartProduct_apply, chartBox, chartProduct.injective.mem_set_image]
  rfl

theorem chartBox_measurable {A Z X : Set ℝ} (hA : MeasurableSet A) (hZ : MeasurableSet Z)
    (hX : MeasurableSet X) : MeasurableSet (chartBox A Z X) :=
  chartProduct.measurableEmbedding.measurableSet_image' (hA.prod (hZ.prod hX))

theorem chartBox_isOpen {A Z X : Set ℝ} (hA : IsOpen A) (hZ : IsOpen Z)
    (hX : IsOpen X) : IsOpen (chartBox A Z X) := by
  have hEq : chartBox A Z X = {p : R3 | p 0 ∈ A ∧ p 2 ∈ Z ∧ p 1 ∈ X} := by
    ext p
    have hp : chartPoint (p 0) (p 1) (p 2) = p := by
      ext i
      fin_cases i <;> rfl
    conv_lhs => rw [← hp, chartPoint_mem_box]
    rfl
  rw [hEq]
  exact (hA.preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((hZ.preimage (PiLp.continuous_apply 2 _ 2)).inter
      (hX.preimage (PiLp.continuous_apply 2 _ 1)))

theorem radialScale_chartBox {R : ℝ} {A Z X : Set ℝ} :
    radialScale R '' chartBox A Z X = chartBox ((fun r => R * r) '' A) Z X := by
  ext p
  have hp : chartPoint (p 0) (p 1) (p 2) = p := by
    ext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : chartPoint (q 0) (q 1) (q 2) = q := by
      ext i
      fin_cases i <;> rfl
    have qm : q 0 ∈ A ∧ q 2 ∈ Z ∧ q 1 ∈ X := by
      rw [← hq', chartPoint_mem_box] at hq
      exact hq
    change chartPoint (R * q 0) (q 1) (q 2) ∈ _
    rw [chartPoint_mem_box]
    exact ⟨⟨q 0, qm.1, rfl⟩, qm.2⟩
  · intro hm
    rw [← hp, chartPoint_mem_box] at hm
    obtain ⟨⟨r, hr, heq⟩, hz, hx⟩ := hm
    refine ⟨chartPoint r (p 1) (p 2), chartPoint_mem_box.mpr ⟨hr, hz, hx⟩, ?_⟩
    change chartPoint (R * r) (p 1) (p 2) = p
    change R * r = p 0 at heq
    rw [heq, hp]

theorem chartBox_compact {A Z X : Set ℝ} (hA : IsCompact A) (hZ : IsCompact Z)
    (hX : IsCompact X) : IsCompact (chartBox A Z X) := by
  have h : Continuous (fun q : ℝ × ℝ × ℝ => chartProduct q) := by
    have hx : (fun q : ℝ × ℝ × ℝ => chartProduct q) = fun q => chartPoint q.1 q.2.2 q.2.1 := by
      funext q
      obtain ⟨r, ζ, ξ⟩ := q
      exact chartProduct_apply r ζ ξ
    rw [hx]
    unfold chartPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;>
      fun_prop
  exact (hA.prod (hZ.prod hX)).image h

/-- Nested Fubini with the transverse coordinate innermost. -/
theorem chartBox_integral {A Z X : Set ℝ} {F : R3 → ℝ}
    (hF : IntegrableOn F (chartBox A Z X)) :
    ∫ p in chartBox A Z X, F p =
      ∫ r in A, ∫ ζ in Z, ∫ ξ in X, F (chartPoint r ξ ζ) := by
  have h₁ : IntegrableOn (F ∘ chartProduct) (A ×ˢ (Z ×ˢ X)) :=
    (chartProduct_preserving.integrableOn_image chartProduct.measurableEmbedding).mp hF
  have h₂ : ∀ᵐ r ∂(volume.restrict A),
      IntegrableOn (fun q : ℝ × ℝ => (F ∘ chartProduct) (r, q)) (Z ×ˢ X) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h₁
    exact h₁.prod_right_ae
  rw [chartBox, chartProduct_preserving.setIntegral_image_emb chartProduct.measurableEmbedding]
  have hFubini := setIntegral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ))) (F ∘ chartProduct)
    (by simpa only [Measure.volume_eq_prod] using h₁)
  rw [← Measure.volume_eq_prod] at hFubini
  change (∫ x in A ×ˢ (Z ×ˢ X), (F ∘ chartProduct) x) = _
  rw [hFubini]
  apply integral_congr_ae
  filter_upwards [h₂] with r hr
  have h := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q => (F ∘ chartProduct) (r, q))
    (by simpa only [← Measure.volume_eq_prod] using hr)
  simpa only [← Measure.volume_eq_prod, Function.comp_apply, chartProduct_apply] using h

/-- The iterated radial profile inherits integrability from the chart box. -/
theorem chartBox_profile_integrable {A Z X : Set ℝ} {F : R3 → ℝ}
    (hF : IntegrableOn F (chartBox A Z X)) :
    IntegrableOn (fun r => ∫ ζ in Z, ∫ ξ in X, F (chartPoint r ξ ζ)) A := by
  have h₁ : IntegrableOn (F ∘ chartProduct) (A ×ˢ (Z ×ˢ X)) :=
    (chartProduct_preserving.integrableOn_image chartProduct.measurableEmbedding).mp hF
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h₁
  refine h₁.integral_prod_left.congr ?_
  filter_upwards [h₁.prod_right_ae] with r hr
  have hr' : IntegrableOn (fun q : ℝ × ℝ => (F ∘ chartProduct) (r, q)) (Z ×ˢ X) := hr
  have h := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q => (F ∘ chartProduct) (r, q))
    (by simpa only [← Measure.volume_eq_prod] using hr')
  simpa only [← Measure.volume_eq_prod, Function.comp_apply, chartProduct_apply] using h

/-- Exact radial integration in interval-integral notation on a closed box. -/
theorem chartBox_integral_intervals {a b l u z₀ z₁ : ℝ} {F : R3 → ℝ}
    (hr : a ≤ b) (hx : l ≤ u) (hz : z₀ ≤ z₁)
    (hF : IntegrableOn F (chartBox (Icc a b) (Icc z₀ z₁) (Icc l u))) :
    ∫ p in chartBox (Icc a b) (Icc z₀ z₁) (Icc l u), F p =
      ∫ r in a..b, ∫ ζ in z₀..z₁, ∫ ξ in l..u, F (chartPoint r ξ ζ) := by
  rw [chartBox_integral hF, intervalIntegral.integral_of_le hr,
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext r
  rw [intervalIntegral.integral_of_le hz, ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext ζ
  rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]

theorem chartBox_intervalProfile_integrable {a b l u z₀ z₁ : ℝ} {F : R3 → ℝ}
    (hr : a ≤ b) (hx : l ≤ u) (hz : z₀ ≤ z₁)
    (hF : IntegrableOn F (chartBox (Icc a b) (Icc z₀ z₁) (Icc l u))) :
    IntervalIntegrable (fun r => ∫ ζ in z₀..z₁, ∫ ξ in l..u, F (chartPoint r ξ ζ))
      volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hr).2
  have h := chartBox_profile_integrable hF
  simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hz,
    ← integral_Icc_eq_integral_Ioc]
  exact h

/-- A smooth reference bump can be dilated to any positive annular radius.
A typical choice of `U` has radial range `(1/2,3)` and a larger angular
rectangle, while `K` has radial range `[1,2]` and the inner rectangle. -/
theorem exists_boundedCrossingBumps {D : ℝ} (hD : 0 < D) {U K : Set R3}
    (hU : IsOpen U) (hSrc : U ⊆ chartSource D) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ θ : ℝ → R3 → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0,
      IsTest (θ R) ∧ tsupport (θ R) ⊆ crossingChart D '' (radialScale R '' U) ∧
      (∀ x, θ R x ∈ Icc 0 1) ∧
      (∃ V, IsOpen V ∧ crossingChart D '' (radialScale R '' K) ⊆ V ∧
        ∀ x ∈ V, θ R x = 1) ∧
      (∫ x, ∑ i, partialDeriv i (θ R) x ^ 2) = C * R := by
  obtain ⟨f, hf, hfS, hfB, V, hOpenV, hKin, hfOne⟩ := exists_cutoff_eq_one
    (crossingChart_image_isOpen hD hU hSrc) (hK.image (crossingChart_continuous D))
    (Set.image_mono hKU)
  refine ⟨fun R x => f (R⁻¹ • x), ∫ x, ∑ i, partialDeriv i f x ^ 2,
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun R hR => ?_⟩
  let e : R3 ≃ₜ R3 := Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')
  have hcomp : HasCompactSupport (fun x : R3 => f (R⁻¹ • x)) := hf.compact.comp_homeomorph e
  have hScale : ContDiff ℝ ∞ (fun x : R3 => R⁻¹ • x) := by
    change ContDiff ℝ ∞ ((fun _ : R3 => R⁻¹) • (id : R3 → R3))
    exact contDiff_const.smul contDiff_id
  refine ⟨⟨hf.smooth.comp hScale, hcomp⟩, ?_, fun x => hfB (R⁻¹ • x), ?_,
    (dilation_kinetic hf hR).trans (mul_comm _ _)⟩
  · intro x hx
    have heq : tsupport (fun z : R3 => f (R⁻¹ • z)) = e ⁻¹' tsupport f := by
      unfold tsupport
      rw [e.preimage_closure]
      rfl
    rw [heq] at hx
    have hx' : R⁻¹ • x ∈ tsupport f := hx
    obtain ⟨p, hpu, hpx⟩ := hfS hx'
    refine ⟨radialScale R p, ⟨p, hpu, rfl⟩, ?_⟩
    rw [crossingChart_radialScale, hpx, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · refine ⟨e ⁻¹' V, hOpenV.preimage e.continuous, ?_, fun x hx => hfOne _ hx⟩
    rintro x ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    change R⁻¹ • crossingChart D (radialScale R q) ∈ V
    rw [crossingChart_radialScale, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact hKin ⟨q, hq, rfl⟩

/-- Geometric annular bumps at a fixed angular rectangle. The inner box is
contained in the open region on which the test is one. -/
theorem exists_annularBumps {D l u z₀ z₁ l' u' z₀' z₁' : ℝ} (hD : 0 < D)
    (hX : Icc l' u' ⊆ Ioo l u) (hZ : Icc z₀' z₁' ⊆ Ioo z₀ z₁)
    (hS : chartBox (Ioo (1 / 2) 3) (Ioo z₀ z₁) (Ioo l u) ⊆ chartSource D) :
    ∃ θ : ℝ → R3 → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0,
      IsTest (θ R) ∧
      tsupport (θ R) ⊆ crossingChart D '' chartBox (Ioo (R / 2) (3 * R))
        (Ioo z₀ z₁) (Ioo l u) ∧
      (∀ x, θ R x ∈ Icc 0 1) ∧
      (∃ V, IsOpen V ∧ crossingChart D '' chartBox (Icc R (2 * R))
        (Icc z₀' z₁') (Icc l' u') ⊆ V ∧ ∀ x ∈ V, θ R x = 1) ∧
      (∫ x, ∑ i, partialDeriv i (θ R) x ^ 2) = C * R := by
  have hKU : chartBox (Icc 1 2) (Icc z₀' z₁') (Icc l' u') ⊆
      chartBox (Ioo (1 / 2) 3) (Ioo z₀ z₁) (Ioo l u) := by
    apply Set.image_mono
    exact Set.prod_mono (fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      (Set.prod_mono hZ hX)
  obtain ⟨θ, C, hC, hθ⟩ := exists_boundedCrossingBumps hD
    (chartBox_isOpen isOpen_Ioo isOpen_Ioo isOpen_Ioo) hS
    (chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc) hKU
  refine ⟨θ, C, hC, fun R hR => ?_⟩
  have h := hθ R hR
  rw [radialScale_chartBox, radialScale_chartBox,
    image_mul_left_Ioo hR, image_mul_left_Icc' hR, mul_one,
    show R * (1 / 2) = R / 2 by ring,
    show R * 3 = 3 * R by ring, show R * 2 = 2 * R by ring] at h
  exact h

/-- A bump equal to one near the inner box leaves the transverse derivative
of the reciprocal profile unchanged there. -/
theorem reciprocal_transverse_eq {D : ℝ} {θ F : R3 → ℝ} {V : Set R3}
    (hV : IsOpen V) (hθ : ∀ x ∈ V, θ x = 1) {p : R3} (hp : crossingChart D p ∈ V) :
    partialDeriv 1 ((fun x => θ x * F x) ∘ crossingChart D) p =
      partialDeriv 1 (F ∘ crossingChart D) p := by
  have hpre : IsOpen (crossingChart D ⁻¹' V) := hV.preimage (crossingChart_continuous D)
  have hEv : ((fun x => θ x * F x) ∘ crossingChart D) =ᶠ[𝓝 p] F ∘ crossingChart D := by
    filter_upwards [hpre.mem_nhds (show p ∈ crossingChart D ⁻¹' V from hp)] with q hq
    have hq' : crossingChart D q ∈ V := hq
    simp only [Function.comp_apply, hθ _ hq', one_mul]
  exact congrArg (fun m : R3 →L[ℝ] ℝ => m (EuclideanSpace.single 1 1)) hEv.fderiv_eq

/-- Chart Jacobian converts a pointwise mass bound to its radial-weighted
coordinate integral. The bump contributes only its bound by one. -/
theorem crossingMass_comparison {D s₀ : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    {U : Set R3} (hU : MeasurableSet U) (hS : U ⊆ chartSource D)
    (hN : ∀ p ∈ U, s₀ ≤ north D p) {f b : R3 → ℝ}
    (hSup : Function.support f ⊆ crossingChart D '' U)
    (hL : IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
      f (crossingChart D p) ^ 2) U)
    (hR : IntegrableOn (fun p => p 0 ^ 2 * b p ^ 2) U)
    (hB : ∀ p ∈ U, f (crossingChart D p) ^ 2 ≤ b p ^ 2) :
    (∫ x, f x ^ 2) ≤ (D * s₀)⁻¹ * ∫ p in U, p 0 ^ 2 * b p ^ 2 := by
  have hEq : (∫ x in crossingChart D '' U, f x ^ 2) = ∫ x, f x ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hfx : f x = 0 := by
      by_contra hn
      exact hx (hSup hn)
    simp [hfx]
  rw [← hEq, crossingChart_integral hD hU hS, ← integral_const_mul]
  apply setIntegral_mono_on hL (hR.const_mul _) hU
  intro p hp
  have hC := (crossingJacobian_comparison hD hs₀ (hS hp) (hN p hp)).2
  rw [det_crossingChart hD (hS hp)] at hC
  calc
    _ ≤ (p 0 ^ 2 / (D * north D p)) * b p ^ 2 :=
      mul_le_mul_of_nonneg_left (hB p hp) (by have := north_pos (hS hp); positivity)
    _ ≤ (p 0 ^ 2 / (D * s₀)) * b p ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = _ := by ring

/-- Chart metric cancellation transfers transverse energy into spatial
energy on the whole test. Equality with the reciprocal profile is needed
only for its transverse derivative on the inner chart box. -/
theorem crossingEnergy_comparison {D s₀ : ℝ} (hD : 0 < D)
    {U : Set R3} (hU : MeasurableSet U) (hS : U ⊆ chartSource D)
    (hN : ∀ p ∈ U, s₀ ≤ north D p) {f b : R3 → ℝ}
    (hf : Differentiable ℝ f)
    (hInt : Integrable (fun x => ∑ i, partialDeriv i f x ^ 2))
    (hL : IntegrableOn (fun p => partialDeriv 1 b p ^ 2) U)
    (hR : IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
      (∑ i, partialDeriv i f (crossingChart D p) ^ 2)) U)
    (hEq : ∀ p ∈ U, partialDeriv 1 (f ∘ crossingChart D) p = partialDeriv 1 b p) :
    (s₀ / D) * (∫ p in U, partialDeriv 1 b p ^ 2) ≤
      ∫ x, ∑ i, partialDeriv i f x ^ 2 := by
  calc
    _ ≤ ∫ p in U, (p 0 ^ 2 / (D * north D p)) *
        (∑ i, partialDeriv i f (crossingChart D p) ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hL.const_mul _) hR hU
      intro p hp
      have h := transverse_metric_cancel hD (hS hp) (hf _)
      rw [hEq p hp, det_crossingChart hD (hS hp)] at h
      exact (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hN p hp) hD.le) (sq_nonneg _)).trans h
    _ = ∫ x in crossingChart D '' U, ∑ i, partialDeriv i f x ^ 2 :=
      (crossingChart_integral hD hU hS (fun x => ∑ i, partialDeriv i f x ^ 2)).symm
    _ ≤ _ := setIntegral_le_integral hInt (ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The outer annulus mass estimate. The signed comparison enters only in
the inverse-square angular mass bound. -/
theorem annularMass_onChart {D s₀ R l u z₀ z₁ C : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) {f b : R3 → ℝ}
    (hBox : let U := chartBox (Icc (R / 2) (3 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     Function.support f ⊆ crossingChart D '' U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
        f (crossingChart D p) ^ 2) U ∧
     IntegrableOn (fun p => p 0 ^ 2 * b p ^ 2) U ∧
     (∀ p ∈ U, f (crossingChart D p) ^ 2 ≤ b p ^ 2)) :
    (∀ r ∈ Icc (R / 2) (3 * R),
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤ C / r ^ 2) →
    (∫ x, f x ^ 2) ≤ (5 / 2 : ℝ) * (D * s₀)⁻¹ * C * R := by
  intro hAngular
  obtain ⟨hSrc, hNorth, hSup, hIntF, hIntB, hBound⟩ := hBox
  have hr : R / 2 ≤ 3 * R := by linarith
  let S := fun r => ∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2
  have hfub (r : ℝ) :
      (∫ ζ in z₀..z₁, ∫ ξ in l..u, (chartPoint r ξ ζ) 0 ^ 2 *
        b (chartPoint r ξ ζ) ^ 2) = r ^ 2 * S r := by
    change (∫ ζ in z₀..z₁, ∫ ξ in l..u, r ^ 2 * b (chartPoint r ξ ζ) ^ 2) = _
    simp_rw [intervalIntegral.integral_const_mul]
    rfl
  have hI := chartBox_intervalProfile_integrable hr hx hz hIntB
  simp_rw [hfub] at hI
  apply annularMass hR (by positivity : 0 ≤ (D * s₀)⁻¹) hI hAngular
  have h := crossingMass_comparison hD hs₀
    (chartBox_measurable measurableSet_Icc measurableSet_Icc measurableSet_Icc)
    hSrc hNorth hSup hIntF hIntB hBound
  rw [chartBox_integral_intervals hr hx hz hIntB] at h
  simp_rw [hfub] at h
  exact h

/-- The inner annulus kinetic estimate. The signed comparison enters only
in the quadratic transverse slice energy bound averaged over latitude. -/
theorem annularEnergy_onChart {D s₀ R l u z₀ z₁ c : ℝ} (hD : 0 < D) (hs₀ : 0 < s₀)
    (hR : 0 < R) (hx : l ≤ u) (hz : z₀ ≤ z₁) (hc : 0 ≤ c) {f b : R3 → ℝ}
    (hf : Differentiable ℝ f)
    (hInt : Integrable (fun x => ∑ i, partialDeriv i f x ^ 2))
    (hBox : let U := chartBox (Icc R (2 * R)) (Icc z₀ z₁) (Icc l u)
     U ⊆ chartSource D ∧ (∀ p ∈ U, s₀ ≤ north D p) ∧
     IntegrableOn (fun p => partialDeriv 1 b p ^ 2) U ∧
     IntegrableOn (fun p => (p 0 ^ 2 / (D * north D p)) *
       (∑ i, partialDeriv i f (crossingChart D p) ^ 2)) U ∧
     (∀ p ∈ U, partialDeriv 1 (f ∘ crossingChart D) p = partialDeriv 1 b p)) :
    (∀ r ∈ Icc R (2 * R),
      c * r ^ 2 ≤ ∫ ζ in z₀..z₁, ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2) →
    (s₀ / D) * c * R ^ 3 ≤ ∫ x, ∑ i, partialDeriv i f x ^ 2 := by
  intro hAngular
  obtain ⟨hSrc, hNorth, hIntB, hIntF, hEq⟩ := hBox
  have hr : R ≤ 2 * R := by linarith
  apply annularEnergy hR (div_nonneg hs₀.le hD.le) hc
    (chartBox_intervalProfile_integrable hr hx hz hIntB) hAngular
  have h := crossingEnergy_comparison hD
    (chartBox_measurable measurableSet_Icc measurableSet_Icc measurableSet_Icc)
    hSrc hNorth hf hInt hIntB hIntF hEq
  rwa [chartBox_integral_intervals hr hx hz hIntB] at h

/-- The spatially composed profile's chart partial is the derivative of
the affine transverse slice. -/
theorem hasDerivAt_chartSlice {b : R3 → ℝ} {r ξ ζ : ℝ}
    (hb : DifferentiableAt ℝ b (chartPoint r ξ ζ)) :
    HasDerivAt (fun t => b (chartPoint r t ζ)) (partialDeriv 1 b (chartPoint r ξ ζ)) ξ := by
  let v : R3 := EuclideanSpace.single 1 1
  have hEq : (fun t => chartPoint r t ζ) = fun t : ℝ => chartPoint r 0 ζ + t • v := by
    funext t
    ext i
    fin_cases i <;> simp [chartPoint, v, EuclideanSpace.single]
  have hAff : HasDerivAt (fun t => chartPoint r t ζ) v ξ := by
    rw [hEq]
    convert (((hasDerivAt_id ξ).smul_const v).const_add (chartPoint r 0 ζ)) using 1 <;> simp
  exact hb.hasFDerivAt.comp_hasDerivAt ξ hAff

/-- Explicit signed-channel hypotheses at each latitude yield the angular
mass premise of `annularMass_onChart`. Constants are fixed before radius
or latitude is varied. -/
theorem angularMass_of_signedSlices {r l u z₀ z₁ k d : ℝ} (hr : 0 < r) (hz : z₀ ≤ z₁)
    (hk : 0 < k) (hd : 0 < d) {b : R3 → ℝ}
    (hI : IntervalIntegrable (fun ζ => ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁)
    (hSlice : ∀ ζ ∈ Icc z₀ z₁, ∃ (B : ℝ → ℝ) (root : ℝ),
      root ∈ Icc l u ∧ B root = 0 ∧ ContinuousOn B (Icc l u) ∧
      DifferentiableOn ℝ B (interior (Icc l u)) ∧
      (∀ ξ ∈ interior (Icc l u), d ≤ deriv B ξ) ∧
      ContinuousOn (fun ξ => b (chartPoint r ξ ζ)) (Icc l u) ∧
      (∀ ξ ∈ Icc l u, 0 ≤ b (chartPoint r ξ ζ) ∧
        b (chartPoint r ξ ζ) ≤ (1 + (k * r ^ 2) * |B ξ|)⁻¹)) :
    (∫ ζ in z₀..z₁, ∫ ξ in l..u, b (chartPoint r ξ ζ) ^ 2) ≤
      ((z₁ - z₀) * (2 / (k * d))) / r ^ 2 := by
  apply latitudeMass hz hr hI
  intro ζ hζ
  obtain ⟨B, root, hroot, hzero, hB, hdif, hSlope, hCont, hBound⟩ := hSlice ζ hζ
  have H := transverseMass (mul_pos hk (by positivity : 0 < r ^ 2)) hd
    hroot hzero hB hdif hSlope hCont hBound
  convert H using 1
  field_simp [hk.ne', hd.ne', hr.ne']

/-- The root and displaced-point orbital inequalities yield the kinetic
premise of `annularEnergy_onChart`. The small intervals can depend on the
radius and latitude, while all constants are fixed. -/
theorem angularEnergy_of_displacedSlices {r l u z₀ z₁ C K : ℝ}
    (hr : 0 < r) (hz : z₀ ≤ z₁) (hC : 0 ≤ C) (hK : 0 < K) {b : R3 → ℝ}
    (hI : IntervalIntegrable
      (fun ζ => ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2) volume z₀ z₁)
    (hSlice : ∀ ζ ∈ Icc z₀ z₁, ∃ l' u' a h₀ h₁ : ℝ,
      l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧ 0 < a ∧ 0 ≤ h₀ ∧
      b (chartPoint r l' ζ) = a / (a + h₀) ∧
      b (chartPoint r u' ζ) = a / (a + h₁) ∧
      h₀ ≤ C * a ∧ (2 * C + 1) * a ≤ h₁ ∧ u' - l' ≤ K / r ^ 2 ∧
      (∀ ξ ∈ Icc l' u', DifferentiableAt ℝ b (chartPoint r ξ ζ)) ∧
      ContinuousOn (fun ξ => partialDeriv 1 b (chartPoint r ξ ζ)) (Icc l u)) :
    (z₁ - z₀) * ((((2 * (1 + C))⁻¹) ^ 2) / K) * r ^ 2 ≤
      ∫ ζ in z₀..z₁, ∫ ξ in l..u, partialDeriv 1 b (chartPoint r ξ ζ) ^ 2 := by
  apply latitudeEnergy hz hI
  intro ζ hζ
  obtain ⟨l', u', a, h₀, h₁, hl, hlu, hu, ha, hh₀, hbl, hbu, hroot, hdis, hWidth,
    hDiff, hCont⟩ := hSlice ζ hζ
  let g := fun ξ => partialDeriv 1 b (chartPoint r ξ ζ)
  have hSub := Icc_subset_Icc hl hu
  have hDer : ∀ ξ ∈ Icc l' u', HasDerivAt (fun t => b (chartPoint r t ζ)) (g ξ) ξ :=
    fun ξ hξ => hasDerivAt_chartSlice (hDiff ξ hξ)
  have H := transverseEnergy_of_orbital_bounds hlu ha hh₀ hC hr hK hDer
    (hCont.mono hSub) hbl hbu hroot hdis hWidth
  have hFull : IntervalIntegrable (fun ξ => g ξ ^ 2) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hl.trans (hlu.le.trans hu))]
    exact hCont.pow 2
  exact H.trans (intervalIntegral.integral_mono_interval hl hlu.le hu
    (ae_of_all _ fun _ => sq_nonneg _) hFull)

end MolecularGround.Fractional.ReciprocalCrossing
