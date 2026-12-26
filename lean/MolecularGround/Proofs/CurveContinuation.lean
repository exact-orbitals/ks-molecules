module

public import MolecularGround.Analysis.CurveEquation
public import MolecularGround.Analysis.CurveTransport

/-!
# Continuation along the curve

A localized solution continues along every curve `s - i t σ(s)` (`curveContinuation`). The
continued function solves the equation on the curve, keeps the decay, and changes in `t` by its own
gradient.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

/-- **Continuation along the curve.** -/
theorem curveContinuation : CurveContinuation := by
  intro mol n E D Ψ hΨ hD0 hD C Y σ hσ hY T hT
  obtain ⟨g, ρ, hρ, hbend, hr⟩ := exists_curve_fields hΨ hD hσ hY hT
  obtain ⟨hdec, u, hu, humem, hureal⟩ := hr 0 le_rfl hD0
  have hρC : ρ * C ≤ 1 / 8 := by
    have h1 := hbend.small
    have h2 := mul_nonneg hbend.C_nonneg hT
    have h3 := mul_nonneg hρ.le hbend.C_nonneg
    nlinarith [mul_nonneg h3 h2, mul_nonneg h3 (sq_nonneg (C * T))]
  have hO : IsOpen (stadium ρ (-Complex.I) T) := isOpen_stadium
  have ht : ∀ t ∈ Icc 0 T, -((t : ℂ) * Complex.I) ∈ stadium ρ (-Complex.I) T := fun t ht =>
    mem_stadium ht.1 ht.2 (by simpa using hρ)
  have hmap : ∀ s : ℝ, bendMap σ 0 s 0 = fun y => y + s * σ y := fun s => funext fun y => by
    simp only [bendMap, Pi.zero_apply]
    ring
  have hzero : ∀ p (x : Config n), partialDeriv p (fun _ : Config n => (0 : ℝ)) x = 0 := by
    intro p x
    simp [partialDeriv]
  set U : ℂ → Config n → ℂ := fun z x => u z x (some none) with hU
  set G : ℂ → Fin n × Fin 3 → Config n → ℂ := fun z p x => u z x (some (some p)) with hG
  have hcomp : ∀ i, DifferentiableOn ℂ (fun z => component i (u z)) (stadium ρ (-Complex.I) T) :=
    fun i => (component i).differentiable.comp_differentiableOn hu
  -- The derivative in `z`.
  have hder := deriv_family hσ hdec.hasH1Gradient hρ hρC hT (hcomp (some none))
    (fun p => hcomp (some (some p))) (hureal.mono fun s hs => by
      filter_upwards [component_ae (some none) (u s), hs] with x h1 h2
      rw [h1, h2, stretchedField, jetPoint_some_none, zero_mul, Real.exp_zero, one_smul, hmap])
    fun p => hureal.mono fun s hs => by
      filter_upwards [component_ae (some (some p)) (u s), hs] with x h1 h2
      rw [h1, h2, stretchedField, jetPoint_some_some, weightedGradient]
      simp only [zero_mul, Real.exp_zero, one_smul, hzero, zero_smul, add_zero]
      rw [stretchedGradient, (hbend.deriv_bendMap s 0 (x p)).1, hmap, zero_mul, add_zero]
  -- All rates.
  have hrates : ∀ r, 0 ≤ r → r < D → ∃ W : ℂ → Lp ℂ 2 (volume : Measure (Config n)),
      DifferentiableOn ℂ W (stadium ρ (-Complex.I) T) ∧
      (∀ z ∈ stadium ρ (-Complex.I) T,
        W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) • U z x) ∧
      (∀ z ∈ stadium ρ (-Complex.I) T, deriv W z =ᵐ[volume] fun x => Real.exp (r * roundLength x) •
        ∑ p, σ (x p) / (1 + z * deriv σ (x p)) * G z p x) ∧
      ∀ z ∈ stadium ρ (-Complex.I) T, ∀ i,
        MemLp (fun x => Real.exp (r * roundLength x) • u z x i) 2 volume := by
    intro r hr0 hrD
    obtain ⟨-, v, hv, -, hvreal⟩ := hr r hr0 hrD
    have h1 := cutField_decay_eq hr0 hρ hT hv hu hvreal hureal
    refine ⟨fun z => component (some none) (v z),
      (component _).differentiable.comp_differentiableOn hv, fun z hz => ?_, fun z hz => ?_,
      fun z hz => (memLp_of_cutField hr0 (h1 hz)).2⟩
    · filter_upwards [component_ae (some none) (v z),
        (memLp_of_cutField hr0 (h1 hz)).1] with x h2 h3
      rw [h2, h3, jetPoint_some_none]
    · have hz' := hO.mem_nhds hz
      have h2 := (hv.differentiableAt hz').hasDerivAt
      have h3 : cutField (decayFactor r) (deriv v z) = deriv u z := by
        have h4 := (cutField (decayFactor r)).hasFDerivAt.comp_hasDerivAt z h2
        exact ((h4.congr_of_eventuallyEq
          (h1.symm.eventuallyEq_of_mem hz')).deriv).symm
      have h4 := ((component (some none)).hasFDerivAt.comp_hasDerivAt z h2).deriv
      have h5 := ((component (some none)).hasFDerivAt.comp_hasDerivAt z
        (hu.differentiableAt hz').hasDerivAt).deriv
      simp only [Function.comp_def] at h4 h5
      have h6 := hder z hz
      rw [h5] at h6
      rw [h4]
      filter_upwards [component_ae (some none) (deriv v z), (memLp_of_cutField hr0 h3).1, h6,
        component_ae (some none) (deriv u z),
        ae_all_iff.2 fun p => component_ae (some (some p)) (u z)] with x h7 h8 h9 h10 h11
      rw [h7, h8, jetPoint_some_none, ← h10, h9]
      simp only [h11, hG]
  refine ⟨U, G, ρ, hρ, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun t ht' => ⟨(humem _ (ht t ht')).1, fun η hη => ?_⟩, fun r hrD t ht' => ?_, ?_⟩
    · have h1 := hureal.self_of_nhds
      filter_upwards [h1] with x hx
      have h2 : stretchAll (bendMap σ 0 0 0) x = x := by
        ext p
        simp [bendMap]
      simp only [hU, Complex.ofReal_zero, zero_mul, neg_zero] at hx ⊢
      rw [hx, stretchedField, jetPoint_some_none, zero_mul, Real.exp_zero, one_smul, h2]
    · refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
        (hbend.integral_equation hρ hY hdec hΨ.equation hu humem hureal hη (ht t ht'))
      simp only [bentPoint_slope, bentSpeed_slope, bentSecond_slope, hU, hG]
    · obtain ⟨-, -, -, -, h1⟩ := hrates (max r 0) (le_max_right _ _) (max_lt hrD hD0)
      have h2 : ∀ i, MemLp (fun x => Real.exp (r * ‖x‖) • u (-((t : ℂ) * Complex.I)) x i) 2
          volume := fun i => by
        refine (h1 _ (ht t ht') i).mono ((Real.continuous_exp.comp
          (continuous_const.mul continuous_norm)).aestronglyMeasurable.smul
          (memLp_component i _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right (le_max_left r 0) (norm_nonneg x)).trans
          (mul_le_mul_of_nonneg_left (norm_le_roundLength x) (le_max_right r 0))
      exact ⟨h2 _, fun p => h2 _⟩
    · intro m hm hm' c c' hc t ht'
      have h1 := hasDerivWithinAt_weighted hO ht (fun r hr0 hrD =>
        (hrates r hr0 hrD).imp fun W hW => ⟨hW.1, hW.2.1, hW.2.2.1⟩) hm hm' hc ht'
      refine h1.congr_deriv ?_
      refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
      have h2 : -Complex.I * ∑ p, σ (x p) / (1 + -((t : ℂ) * Complex.I) * deriv σ (x p)) *
          G (-((t : ℂ) * Complex.I)) p x = ∑ p, -(σ (x p) * Complex.I) / curveSpeed σ t (x p) *
            G (-((t : ℂ) * Complex.I)) p x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [curveSpeed]
        ring_nf
      dsimp only
      rw [h2]
  · exact fun z hz => memLp_component _ _
  · intro b hb
    have hb' : MemLp (fun x => star (b x)) 2 volume := hb.star
    have h1 : (fun z => ∫ x, b x * U z x) = fun z =>
        ⟪hb'.toLp, component (some none) (u z)⟫_ℂ := funext fun z => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hb'.coeFn_toLp, component_ae (some none) (u z)] with x h2 h3
      rw [h2, h3, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply, mul_comm]
    rw [h1]
    exact (innerSL ℂ hb'.toLp).differentiable.comp_differentiableOn (hcomp (some none))
  · filter_upwards [hureal] with s hs
    filter_upwards [hs] with x hx
    simp only [hU]
    rw [hx, stretchedField, jetPoint_some_none, zero_mul, Real.exp_zero, one_smul, hmap]
    rfl

end MolecularGround
