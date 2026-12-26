module
public import MolecularGround.Analysis.ContinuumCutoffLocalComparison
public import MolecularGround.Analysis.ContinuumThresholdBaseNorm
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option backward.isDefEq.respectTransparency false in
theorem continuumCutoffDifferenceNorm (e : ℝ) (he : 0≤e) (v w : ContinuumPhysicalH1) :
    let J := continuumPhysicalH1Jet
    let ν := fun _ : ℝ=>0
    let X := continuumWeightedXNorm J ν e
    Integrable (continuumWeightedMassDensity J ν e v) →
    Integrable (continuumWeightedMassDensity J ν e w) →
    Integrable (continuumWeightedKineticDensity J ν (v-w)) ∧
    Integrable (continuumWeightedMassDensity J ν e (v-w)) ∧
    X (v-w)≤2*(X v+X w) := by
  intro J ν X hv hw
  have hN (a b : ℂ) : ‖a-b‖^2≤2*(‖a‖^2+‖b‖^2) := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have hV := continuumThresholdBaseNorm_components J continuumPhysicalH1Gradient e he v hv
  have hW := continuumThresholdBaseNorm_components J continuumPhysicalH1Gradient e he w hw
  have h0 : ∀ᵐ x,‖J none (v-w) x‖^2≤2*(‖J none v x‖^2+‖J none w x‖^2) := by
    filter_upwards [Lp.coeFn_sub (J none v) (J none w)] with x hx
    rw [map_sub,hx,Pi.sub_apply]
    exact hN _ _
  have hMass : ∀ᵐ x,continuumWeightedMassDensity J ν e (v-w) x≤
      2*(continuumWeightedMassDensity J ν e v x+continuumWeightedMassDensity J ν e w x) := by
    filter_upwards [h0] with x hx
    unfold continuumWeightedMassDensity
    simp only [ν,Real.exp_zero,Complex.ofReal_one,one_mul]
    have h1 := div_le_div_of_nonneg_right hx (norm_nonneg x)
    have h2 := mul_le_mul_of_nonneg_left hx he
    rw [mul_add,add_div, mul_div_assoc,mul_div_assoc] at h1
    nlinarith only [h1,h2]
  have hM : Integrable (continuumWeightedMassDensity J ν e (v-w)) := by
    apply ((hv.add hw).const_mul 2).mono' (continuumWeightedMassDensity_aemeasurable J ν e (by exact contDiff_const) (v-w)).aestronglyMeasurable
    filter_upwards [hMass] with x hx
    rw [Real.norm_of_nonneg (continuumWeightedMassDensity_nonneg J ν e he _ _)]
    exact hx
  have hK (u : ContinuumPhysicalH1) := continuumWeightedKineticDensity_integral J continuumPhysicalH1Gradient ν u u
    (by filter_upwards [] with x;simp [ν]) (by intro i;filter_upwards [] with x;simp [ν])
  refine ⟨(hK _).1,hM,?_⟩
  have hKi : (∫ x,continuumWeightedKineticDensity J ν (v-w) x)≤
      2*((∫ x,continuumWeightedKineticDensity J ν v x)+(∫ x,continuumWeightedKineticDensity J ν w x)) := by
    rw [(hK _).2,(hK _).2,(hK _).2,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [map_sub]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (J (some i) v) (J (some i) w)) 2
    nlinarith [sq_nonneg (‖J (some i) v‖-‖J (some i) w‖)]
  have hMi := integral_mono_ae hM ((hv.add hw).const_mul 2) hMass
  rw [integral_const_mul] at hMi
  change (∫ x,continuumWeightedMassDensity J ν e (v-w) x) ≤ 2*(∫ x,continuumWeightedMassDensity J ν e v x+continuumWeightedMassDensity J ν e w x) at hMi
  rw [integral_add hv hw] at hMi
  have hSq (u : ContinuumPhysicalH1) : X u^2=(∫ x,continuumWeightedKineticDensity J ν u x)+
      (∫ x,continuumWeightedMassDensity J ν e u x) := by
    unfold X continuumWeightedXNorm
    exact Real.sq_sqrt (add_nonneg (by rw [(hK u).2];exact Finset.sum_nonneg fun _ _=>sq_nonneg _)
      (integral_nonneg fun x=>continuumWeightedMassDensity_nonneg J ν e he u x))
  apply le_of_sq_le_sq _ (by unfold X continuumWeightedXNorm;positivity)
  rw [hSq (v-w)]
  have h := add_le_add hKi hMi
  have h' : (∫ x,continuumWeightedKineticDensity J ν (v-w) x)+(∫ x,continuumWeightedMassDensity J ν e (v-w) x)≤
      2*(X v^2+X w^2) := by rw [hSq v,hSq w];linarith
  have hv0 : 0≤X v := Real.sqrt_nonneg _
  have hw0 : 0≤X w := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hv0 hw0,sq_nonneg (X v),sq_nonneg (X w)]
end MolecularGround
