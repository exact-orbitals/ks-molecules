module

public import MolecularGround.Fractional.TrimerTaggedFiber
public import MolecularGround.Fractional.TrimerTaggedGroundSource

/-! The signed scalar at the matching sphere is the projection of the
same normalized tagged Hilbert carrier used in physical norm estimates. -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

abbrev upJoined (σ : Spins 2) : Spins 3 :=
  (oneLeaves (0 : Fin 3)).joinSpin (fun _ => 0,σ)

def ionicReal {mol : Molecule} (ion : State mol 2) (σ : Spins 2) (z : Config 2) : ℂ :=
  ((ion.ψ σ z).re : ℂ)

theorem ionicReal_mem {mol : Molecule} (ion : State mol 2) (σ : Spins 2) :
    MemLp (ionicReal ion σ) 2 volume :=
  Complex.ofRealCLM.comp_memLp' (ion.hasH1Gradient σ).memLp.re

abbrev upCoord (σ : Spins 2) : EuclideanSpace ℂ (Spins 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (upJoined σ)).restrictScalars ℝ

/-- Real up-tag contraction with the fixed ionic state, acting on the
spin-complete tagged fiber. -/
def sameIonTaggedProjection {mol : Molecule} (ion : State mol 2) :
    Trimer.TaggedSpace 2 →L[ℝ] ℝ :=
  ∑ σ : Spins 2, (innerSL ℝ ((ionicReal_mem ion σ).toLp (ionicReal ion σ))).comp
    ((upCoord σ).compLpL 2 volume)

private theorem ionicReal_norm_le {mol : Molecule} {ion : State mol 2}
    (hi : ion.IsNormalized) (σ : Spins 2) :
    ‖(ionicReal_mem ion σ).toLp (ionicReal ion σ)‖ ≤ 1 := by
  have hh := integral_mono ((ionicReal_mem ion σ).integrable_norm_pow two_ne_zero)
    (ion.hasH1Gradient_spinor.memLp.integrable_norm_pow two_ne_zero) (fun z => by
      rw [ionicReal,Complex.norm_real]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (ion.spinor z) σ) 2))
  have hNorm : (∫ z, ‖ion.spinor z‖ ^ 2) = 1 := by
    simp_rw [show ∀ z, ‖ion.spinor z‖ ^ 2 = ion.totalDensity z from ion.length_sq]
    rw [← ion.normSq_eq]
    exact hi
  rw [hNorm] at hh
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [Lp.norm_toLp,toReal_eLpNorm_sq (ionicReal_mem ion σ),one_pow] using hh

/-- The constant here is independent of the molecular separation. -/
theorem sameIonTaggedProjection_abs_le {mol : Molecule} {ion : State mol 2}
    (hi : ion.IsNormalized) (u : Trimer.TaggedSpace 2) :
    |sameIonTaggedProjection ion u| ≤ 4 * ‖u‖ := by
  unfold sameIonTaggedProjection
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Spins 2, ‖u‖ := Finset.sum_le_sum fun σ _ => by
      have hp : ‖upCoord σ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        fun x => by
          change ‖x (upJoined σ)‖ ≤ 1 * ‖x‖
          rw [one_mul]
          exact PiLp.norm_apply_le x (upJoined σ)
      have hp' : ‖(upCoord σ).compLpL 2 (volume : Measure (Config 2))‖ ≤ 1 :=
        ((upCoord σ).norm_compLpL_le (p := 2) (μ := volume)).trans hp
      have hu : ‖(upCoord σ).compLpL 2 volume u‖ ≤ ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp' (norm_nonneg u)))
      exact (abs_real_inner_le_norm _ _).trans
        (by simpa only [one_mul] using
          mul_le_mul (ionicReal_norm_le hi σ) hu (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
    _ = _ := by simp [Spins,nsmul_eq_mul]

private theorem ionComponent_apply_tagged_ae {mol : Molecule}
    (ion : State mol 2) (neutral : State mol 3) (σ : Spins 2) :
    ∀ᵐ x ∂volume, ⟪(ionicReal_mem ion σ).toLp (ionicReal ion σ),
      (upCoord σ).compLpL 2 volume (Trimer.taggedFiber neutral x)⟫_ℝ =
        Real.sqrt 3 * ((oneLeaves (0 : Fin 3)).realComponent
          (fun z => (ion.ψ σ z).re) (neutral.ψ (upJoined σ)) (oneConfig x)).re := by
  filter_upwards [Trimer.taggedFiber_coe neutral] with x hx
  let e := oneLeaves (0 : Fin 3)
  let f := neutral.ψ (upJoined σ)
  have hOne : oneConfig x = oneAt x := by
    ext q
    have h := congrArg (fun b : R3 => b q.2) (pos_oneConfig x q.1)
    change oneConfig x q = x q.2 at h
    exact h
  have hU := (upCoord σ).coeFn_compLpL (Trimer.taggedFiber neutral x)
  have hu : (⇑((upCoord σ).compLpL 2 volume (Trimer.taggedFiber neutral x))) =ᵐ[volume]
      fun z => Real.sqrt 3 • f (putAt 0 x z) := by
    filter_upwards [hU,hx] with z hz hz'
    rw [hz,hz',show ((2 : ℕ) : ℝ) + 1 = 3 from by norm_num,map_smul]
    rfl
  have hMem : MemLp (fun z => f (putAt 0 x z)) 2 volume := by
    have h0 := ((Lp.memLp _).ae_eq hu).const_smul (Real.sqrt 3)⁻¹
    convert h0 using 1
    funext z
    simp only [Pi.smul_apply,smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne',one_smul]
  have hInt := L2Limit.integrable_smul ((ion.hasH1Gradient σ).memLp.re) hMem
  rw [L2.inner_def (𝕜 := ℝ),Division.realComponent,hOne]
  change _ = Real.sqrt 3 * (∫ z, (ion.ψ σ z).re • f (putAt 0 x z)).re
  rw [← RCLike.re_eq_complex_re,← integral_re hInt,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hu,(ionicReal_mem ion σ).coeFn_toLp] with z hz hz'
  rw [hz,hz',real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  simp [ionicReal,Complex.real_smul,mul_left_comm]

/-- Pointwise identification for the continuous normalized physical tagged
representative and the continuous actual signed scalar. -/
theorem sameIonTaggedProjection_eq {mol : Molecule} (ion : State mol 2) (neutral : State mol 3)
    {F : R3 → Trimer.TaggedSpace 2} (hF : Continuous F)
    (hFe : F =ᵐ[volume] Trimer.taggedFiber neutral) {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      neutral ion (oneConfig x)).re) : b = sameIonTaggedProjection ion ∘ F := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hb ((sameIonTaggedProjection ion).continuous.comp hF)
  filter_upwards [hFe,hbe,ae_all_iff.2 (ionComponent_apply_tagged_ae ion neutral)] with x hx hb' hp
  rw [hb',Function.comp_apply,hx]
  simp only [sameIonTaggedProjection,sum_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,hp,projectedUpGround,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Finset.mul_sum,upJoined]

/-- A physical tagged-vector matching-sphere trace passes to the actual
same-ion signed scalar with exactly the projected site coefficients. -/
theorem sameIonTaggedProjection_matchingTrace {mol : Molecule} {ion : State mol 2}
    (hi : ion.IsNormalized) {F : R3 → Trimer.TaggedSpace 2} {b S : R3 → ℝ}
    (hb : b = sameIonTaggedProjection ion ∘ F) {R ε : ℝ}
    (u : Fin 3 → Trimer.TaggedSpace 2) (a : Fin 3 → R3 → ℝ)
    (hTrace : ∀ x, ‖x‖ = R → ‖F x - ∑ i, a i x • u i‖ ≤ ε * S x) :
    ∀ x, ‖x‖ = R → |b x - ∑ i, (sameIonTaggedProjection ion (u i)) * a i x| ≤ 4 * ε * S x := by
  intro x hx
  rw [hb,Function.comp_apply,show (∑ i, sameIonTaggedProjection ion (u i) * a i x) =
      sameIonTaggedProjection ion (∑ i, a i x • u i) by simp [mul_comm]]
  rw [← map_sub]
  exact (sameIonTaggedProjection_abs_le hi _).trans
    ((mul_le_mul_of_nonneg_left (hTrace x hx) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

end MolecularGround.Fractional.ReciprocalCrossing
