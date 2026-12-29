module

public import MolecularGround.Fractional.TrimerPhysicalMixture
public import MolecularGround.Fractional.TrimerSignedTaggedTrace

/-! Realness and physical spin support reduce the full ionic ground
coefficient to the real up-tag scalar. -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- Complex overlap with the same ion in a fixed tagged spin sector. -/
def ionicTaggedAmplitude {mol : Molecule} (ion : State mol 2) (τ : Spins 1) :
    TaggedSpace 2 →L[ℂ] ℂ :=
  ∑ σ : Spins 2, (innerSL ℂ ((ion.hasH1Gradient σ).memLp.toLp (ion.ψ σ))).comp
    ((EuclideanSpace.proj (𝕜 := ℂ) ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ))).compLpL 2 volume)

private theorem complexTaggedAmplitude_ae {D : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) (τ : Spins 1) :
    ∀ᵐ x ∂volume, ionicTaggedAmplitude P.ion τ (taggedFiber P.neutral x) =
      Real.sqrt 3 • ∑ σ : Spins 2, (oneLeaves (0 : Fin 3)).realComponent
        (fun z => (P.ion.ψ σ z).re) (P.neutral.ψ ((oneLeaves (0 : Fin 3)).joinSpin (τ,σ)))
        (oneConfig x) := by
  filter_upwards [taggedFiber_coe P.neutral] with x hx
  let e := oneLeaves (0 : Fin 3)
  have hOne : oneConfig x = oneAt x := by
    ext q
    have h := congrArg (fun b : R3 => b q.2) (pos_oneConfig x q.1)
    change oneConfig x q = x q.2 at h
    exact h
  have hS (σ : Spins 2) :
      ⟪(P.ion.hasH1Gradient σ).memLp.toLp (P.ion.ψ σ),
        (EuclideanSpace.proj (𝕜 := ℂ) (e.joinSpin (τ,σ))).compLpL 2 volume
          (taggedFiber P.neutral x)⟫_ℂ =
      Real.sqrt 3 • e.realComponent (fun z => (P.ion.ψ σ z).re)
        (P.neutral.ψ (e.joinSpin (τ,σ))) (oneConfig x) := by
    let L := EuclideanSpace.proj (𝕜 := ℂ) (e.joinSpin (τ,σ))
    rw [L2.inner_def,Division.realComponent,hOne,← integral_smul]
    change (∫ z, ⟪((P.ion.hasH1Gradient σ).memLp.toLp (P.ion.ψ σ) : Lp ℂ 2 volume) z,
        L.compLpL 2 volume (taggedFiber P.neutral x) z⟫_ℂ) =
      ∫ z, Real.sqrt 3 • ((P.ion.ψ σ z).re • P.neutral.ψ (e.joinSpin (τ,σ)) (putAt 0 x z))
    refine integral_congr_ae ?_
    filter_upwards [(P.ion.hasH1Gradient σ).memLp.coeFn_toLp,
      L.coeFn_compLpL (taggedFiber P.neutral x),hx] with z hz hL hy
    rw [hz,hL,hy,RCLike.inner_apply']
    have hreal : P.ion.ψ σ z = ((P.ion.ψ σ z).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [P.real_ion σ z]
    conv_lhs => rw [hreal,Complex.conj_ofReal]
    change ((P.ion.ψ σ z).re : ℂ) *
      (((Real.sqrt (↑2 + 1 : ℝ) : ℝ) • P.neutral.spinor (putAt 0 x z)) (e.joinSpin (τ,σ))) = _
    simp only [PiLp.smul_apply,State.spinor,Complex.real_smul]
    norm_num
    ring
  unfold ionicTaggedAmplitude
  simp only [sum_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ => hS σ

private theorem downTag_ionOverlap_zero {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g) :
    ∀ᵐ x ∂volume, ionicTaggedAmplitude P.ion (fun _ => 1) (taggedFiber P.neutral x) = 0 := by
  let e := oneLeaves (0 : Fin 3)
  have hSpin : ∀ σ : Spins 2, σ 0 ≠ σ 1 →
      (Finset.univ.filter fun i => e.joinSpin (fun _ => 1,σ) i = 0).card ≠ 2 := by
    decide +kernel
  have hDown (σ : Spins 2) : ∀ᵐ x ∂volume,
      e.realComponent (fun z => (P.ion.ψ σ z).re)
        (P.neutral.ψ (e.joinSpin (fun _ => 1,σ))) (oneConfig x) = 0 := by
    by_cases hEq : σ 0 = σ 1
    · exact ae_of_all _ fun x => by
        unfold Division.realComponent
        have hIon := (P.hi.2.1 σ hEq).mono fun z hz => congrArg Complex.re hz
        refine (integral_congr_ae (hIon.mono fun z hz => ?_)).trans (integral_zero _ _)
        simp [hz]
    · have h0 := P.hn.2.2.2 _ (hSpin σ hEq)
      have hX := oneConfig.measurePreserving.quasiMeasurePreserving.ae (e.ae_join_staying h0)
      filter_upwards [hX] with x hx
      unfold Division.realComponent
      exact (integral_congr_ae (hx.mono fun z hz => by simp [hz])).trans (integral_zero _ _)
  filter_upwards [complexTaggedAmplitude_ae P (fun _ => 1),ae_all_iff.2 hDown] with x hA h
  rw [hA]
  simp only [e,h,Finset.sum_const_zero,smul_zero]

private theorem upTag_ionOverlap_real {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g) :
    ∀ᵐ x ∂volume, (ionicTaggedAmplitude P.ion (fun _ => 0) (taggedFiber P.neutral x)).im = 0 := by
  let e := oneLeaves (0 : Fin 3)
  have hUp (σ : Spins 2) : ∀ᵐ x ∂volume,
      (e.realComponent (fun z => (P.ion.ψ σ z).re)
        (P.neutral.ψ (e.joinSpin (fun _ => 0,σ))) (oneConfig x)).im = 0 := by
    let ϕ := fun z => (P.ion.ψ σ z).re
    let u := P.neutral.ψ (e.joinSpin (fun _ => 0,σ))
    have h0 : ∀ᵐ x, (u x).im = 0 := P.hn.2.1 _
    have h0j := oneConfig.measurePreserving.quasiMeasurePreserving.ae (e.ae_join_staying h0)
    have hm := oneConfig.measurePreserving.quasiMeasurePreserving.ae
      (e.memLp_join (P.neutral.hasH1Gradient (e.joinSpin (fun _ => 0,σ))).memLp)
    filter_upwards [h0j,hm] with x hx hv
    have hInt : Integrable (fun z => ϕ z • u (e.join (oneConfig x) z)) :=
      L2Limit.integrable_smul (Complex.reCLM.comp_memLp' (P.ion.hasH1Gradient σ).memLp) hv
    change (∫ z, ϕ z • u (e.join (oneConfig x) z)).im = 0
    change Complex.imCLM (∫ z, ϕ z • u (e.join (oneConfig x) z)) = 0
    rw [← Complex.imCLM.integral_comp_comm hInt]
    refine (integral_congr_ae (hx.mono fun z hz => ?_)).trans (integral_zero _ _)
    simp [hz]
  filter_upwards [complexTaggedAmplitude_ae P (fun _ => 0),ae_all_iff.2 hUp] with x hA h
  rw [hA]
  simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.im_sum,
    e,h,Finset.sum_const_zero,mul_zero,zero_mul,add_zero]

/-- The full ionic coefficient is b in the up channel, and zero in
the down channel, for the same continuous physical tagged fiber. -/
theorem ionicTaggedAmplitude_eq {D : ℝ} {g : EquilateralTrimer D} (P : PhysicalPair g)
    {F : R3 → TaggedSpace 2} (hF : Continuous F) (hFe : F =ᵐ[volume] taggedFiber P.neutral)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re) :
    (∀ x, ionicTaggedAmplitude P.ion (fun _ => 0) (F x) = (b x : ℂ)) ∧
    ∀ x, ionicTaggedAmplitude P.ion (fun _ => 1) (F x) = 0 := by
  have hC (τ : Spins 1) : Continuous (fun x => ionicTaggedAmplitude P.ion τ (F x)) :=
    (ionicTaggedAmplitude P.ion τ).continuous.comp hF
  constructor
  · have hEq : (fun x => ionicTaggedAmplitude P.ion (fun _ => 0) (F x)) = fun x => (b x : ℂ) := by
      refine Measure.eq_of_ae_eq (μ := volume) ?_ (hC _) (Complex.continuous_ofReal.comp hb)
      filter_upwards [hFe,hbe,complexTaggedAmplitude_ae P (fun _ => 0),upTag_ionOverlap_real P]
        with x hx hbx hA hIm
      rw [hx]
      apply Complex.ext
      · rw [Complex.ofReal_re,hbx,hA]
        rfl
      · simpa using hIm
    exact congrFun hEq
  · have hEq : (fun x => ionicTaggedAmplitude P.ion (fun _ => 1) (F x)) = fun _ => 0 := by
      refine Measure.eq_of_ae_eq (μ := volume) ?_ (hC _) continuous_const
      filter_upwards [hFe,downTag_ionOverlap_zero P] with x hx hDown
      rwa [hx]
    exact congrFun hEq

end MolecularGround.Fractional.ReciprocalCrossing
