module

public import MolecularGround.Analysis.ContinuumWeightTruncation
public import MolecularGround.Analysis.ContinuumWeightFatou

open MeasureTheory Filter Set
open scoped ContDiff Topology

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuumAemeasurable_finsetSum {ι F : Type*} [MeasurableSpace F] [AddCommMonoid F]
    [MeasurableAdd₂ F] (s : Finset ι) (f : ι→R3→F)
    (h : ∀ i∈s, AEMeasurable (f i) volume) :
    AEMeasurable (fun x => ∑ i∈s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aemeasurable_const : AEMeasurable (fun _ : R3 => (0:F)) volume)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem continuumWeightedKineticDensity_aemeasurable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ) (v : H) :
    AEMeasurable (continuumWeightedKineticDensity J μ v) volume := by
  let r : R3→ℝ := fun x => ‖x‖
  let m : R3→ℝ := fun x => Real.exp (μ (r x))
  let p : R3→ℝ := fun x => deriv μ (r x)
  let g : ContinuumJetIndex→R3→ℂ := fun i x => J i v x
  let d : Fin 3→R3→ℂ := fun i x => (continuumDirection x i:ℂ)
  let S : R3→ℂ := fun x => ∑ i : Fin 3,d i x*g (some i) x
  let A : R3→ℝ := fun x => ∑ i : Fin 3,‖g (some i) x‖^2
  have hg (i : ContinuumJetIndex) : AEMeasurable (g i) volume :=
    (Lp.memLp (J i v)).aestronglyMeasurable.aemeasurable
  have hr : Measurable r := continuous_norm.measurable
  have hm' : Measurable m := Real.continuous_exp.measurable.comp (hm.continuous.measurable.comp hr)
  have hp : Measurable p := (hm.continuous_deriv (by simp)).measurable.comp hr
  have hrC : AEMeasurable (fun x => (r x:ℂ)) volume := (Complex.continuous_ofReal.measurable.comp hr).aemeasurable
  have hmC : AEMeasurable (fun x => (m x:ℂ)) volume := (Complex.continuous_ofReal.measurable.comp hm').aemeasurable
  have hpC : AEMeasurable (fun x => (p x:ℂ)) volume := (Complex.continuous_ofReal.measurable.comp hp).aemeasurable
  have hd (i : Fin 3) : Measurable (d i) := by
    unfold d continuumDirection
    fun_prop
  have hS : AEMeasurable S volume :=
    continuumAemeasurable_finsetSum Finset.univ (fun i x => d i x*g (some i) x) (fun i _ => (hd i).aemeasurable.mul (hg (some i)))
  have hA : AEMeasurable A volume :=
    continuumAemeasurable_finsetSum Finset.univ (fun i x => ‖g (some i) x‖^2) (fun i _ => (hg (some i)).norm.pow_const 2)
  have hD : AEMeasurable (fun x => (m x:ℂ)*(g none x/(r x:ℂ)+S x+(p x:ℂ)*g none x)) volume :=
    hmC.mul (((hg none).div hrC).add hS |>.add (hpC.mul (hg none)))
  have hAngular : AEMeasurable (fun x => (r x)^2*(m x)^2*(A x-‖S x‖^2)/(r x)^2) volume :=
    (((hr.aemeasurable.pow_const 2).mul (hm'.aemeasurable.pow_const 2)).mul (hA.sub (hS.norm.pow_const 2))).div (hr.aemeasurable.pow_const 2)
  exact (hD.norm.pow_const 2).add hAngular

theorem continuumTruncatedWeightDensities_tendsto
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ)
    (hm : Differentiable ℝ μ) (hμ : ∀ t,0≤μ t) (Eabs : ℝ) (v : H) (x : R3) :
    Tendsto (fun n : ℕ => continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v x+
        continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v x)
      atTop (𝓝 (continuumWeightedKineticDensity J μ v x+continuumWeightedMassDensity J μ Eabs v x)) := by
  let r := ‖x‖
  let dir := continuumDirection x
  let jet := fun i => J i v x
  let F : ℝ×ℝ→ℝ := fun p =>
    ‖continuumWeightedReducedDerivative p.1 r p.2 dir jet‖^2+
      continuumWeightedAngularSq r p.1 dir jet/r^2+
      (‖(p.1:ℂ)*jet none‖^2/r+Eabs*‖(p.1:ℂ)*jet none‖^2)
  have hF : Continuous F := by
    unfold F continuumWeightedReducedDerivative continuumWeightedAngularSq
    fun_prop
  have h1 := Real.continuous_exp.continuousAt.tendsto.comp (continuumTruncatedLogWeight_tendsto μ r)
  have h2 := continuumTruncatedLogWeight_deriv_tendsto μ hm hμ r
  have hp := h1.prodMk_nhds h2
  exact hF.continuousAt.tendsto.comp hp

theorem continuumTruncatedWeightDensities_fatou
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (μ : ℝ→ℝ)
    (hm : ContDiff ℝ ∞ μ) (hμ : ∀ t,0≤μ t) (Eabs : ℝ) (hE : 0≤Eabs) (v : H)
    (B : ℝ) (hB : 0≤B)
    (hKI : ∀ n, Integrable (continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v))
    (hMI : ∀ n, Integrable (continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v))
    (hBound : ∀ n, (∫ x,continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v x)+
       (∫ x,continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v x)≤B) :
    Integrable (continuumWeightedKineticDensity J μ v) ∧
    Integrable (continuumWeightedMassDensity J μ Eabs v) ∧
      (∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x)≤B := by
  let K := continuumWeightedKineticDensity J μ v
  let M := continuumWeightedMassDensity J μ Eabs v
  let F : ℕ→R3→ℝ := fun n x => continuumWeightedKineticDensity J (continuumTruncatedLogWeight μ n) v x+
    continuumWeightedMassDensity J (continuumTruncatedLogWeight μ n) Eabs v x
  have hKn (ν : ℝ→ℝ) : ∀ᵐ x, 0≤continuumWeightedKineticDensity J ν v x := by
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    exact continuumWeightedKineticDensity_nonneg J ν v x (by simpa using hx)
  have hMn (ν : ℝ→ℝ) (x : R3) : 0≤continuumWeightedMassDensity J ν Eabs v x :=
    continuumWeightedMassDensity_nonneg J ν Eabs hE v x
  have hFn (n : ℕ) : ∀ᵐ x, 0≤F n x := by
    filter_upwards [hKn (continuumTruncatedLogWeight μ n)] with x hx
    exact add_nonneg hx (hMn _ _)
  have hFM : ∀ᵐ x, 0≤K x+M x := by
    filter_upwards [hKn μ] with x hx
    exact add_nonneg hx (hMn _ _)
  have hKm := continuumWeightedKineticDensity_aemeasurable J μ hm v
  have hMm := continuumWeightedMassDensity_aemeasurable J μ Eabs hm v
  have hT : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (K x+M x)) :=
    ae_of_all _ fun x => continuumTruncatedWeightDensities_tendsto J μ (hm.differentiable (by simp)) hμ Eabs v x
  have hFB (n : ℕ) : (∫ x,F n x)≤B := by
    unfold F
    rw [integral_add (hKI n) (hMI n)]
    exact hBound n
  obtain ⟨hI,hB'⟩ := continuumWeightFatou B hB (fun n => (hKI n).add (hMI n)) hFn hFM (hKm.add hMm) hT hFB
  have hIK : Integrable K := by
    apply hI.mono' hKm.aestronglyMeasurable
    filter_upwards [hKn μ] with x hx
    rw [Real.norm_of_nonneg hx]
    exact le_add_of_nonneg_right (hMn _ _)
  have hIM : Integrable M := by
    apply hI.mono' hMm.aestronglyMeasurable
    filter_upwards [hKn μ] with x hx
    rw [Real.norm_of_nonneg (hMn _ _)]
    exact le_add_of_nonneg_left hx
  refine ⟨hIK,hIM,?_⟩
  rw [←integral_add hIK hIM]
  exact hB'

end MolecularGround

