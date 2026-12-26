module

public import MolecularGround.Analysis.ContinuumWeightedNorm
public import MolecularGround.Analysis.ContinuumWeightedJetNorms
public import MolecularGround.Analysis.ContinuumWeightedExteriorForm

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def continuumWeightedKineticDensity (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (μ : ℝ→ℝ) (v : H) (x : R3) : ℝ :=
  let r := ‖x‖
  let m := Real.exp (μ r)
  let dir := continuumDirection x
  let jet := fun i => J i v x
  ‖continuumWeightedReducedDerivative m r (deriv μ r) dir jet‖^2+
    continuumWeightedAngularSq r m dir jet/r^2

theorem continuumWeightedKineticDensity_integral
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (μ : ℝ→ℝ) (v w : H)
    (h0 : J none w =ᵐ[volume] fun x => (Real.exp (μ ‖x‖):ℂ)*J none v x)
    (hi : ∀ i : Fin 3, J (some i) w =ᵐ[volume] fun x =>
      (Real.exp (μ ‖x‖):ℂ)*(J (some i) v x+(deriv μ ‖x‖:ℝ)*(continuumDirection x i:ℂ)*J none v x)) :
    Integrable (continuumWeightedKineticDensity J μ v) ∧
      (∫ x, continuumWeightedKineticDensity J μ v x)=∑ i : Fin 3,‖J (some i) w‖^2 := by
  let g := fun i : Fin 3 => fun x => J (some i) w x
  let f := fun x => J none w x
  have h : HasH1Gradient f g := hG w
  have hD := (continuumWeakReducedRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hR := (continuumWeakRadialJet_memLp h).integrable_norm_pow two_ne_zero
  have hS : Integrable (fun x => ∑ i : Fin 3,‖g i x‖^2) :=
    integrable_finsetSum _ fun i _ => (h.memLp_gradient i).integrable_norm_pow two_ne_zero
  let K : R3→ℝ := fun x => ‖continuumWeakReducedRadialJet f g x‖^2+
    ((∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2)
  have hKI : Integrable K := hD.add (hS.sub hR)
  have hAE : K =ᵐ[volume] continuumWeightedKineticDensity J μ v := by
    filter_upwards [h0,ae_all_iff.2 hi,isRelative_id.ae_ne (0:R3)] with x hx hxg hx0
    have hxne : x≠0 := by simpa using hx0
    have hr : ‖x‖≠0 := norm_ne_zero_iff.2 hxne
    let r := ‖x‖
    let m := Real.exp (μ r)
    let dir := continuumDirection x
    let jet := fun i => J i v x
    let wjet := fun i => J i w x
    have hJet : wjet=continuumWeightedRightJet m (deriv μ r) dir jet := by
      funext i
      cases i with
      | none => exact hx
      | some i => exact hxg i
    have hdir := continuumDirection_sum_sq x hxne
    have hrad := continuumWeightedRight_radial m r (deriv μ r) dir jet hdir
    have hang := continuumWeightedRight_angular m r (deriv μ r) dir jet hdir
    rw [← hJet] at hrad hang
    have hD' : continuumWeightedReducedDerivative 1 r 0 dir wjet=continuumWeakReducedRadialJet f g x := by
      unfold continuumWeightedReducedDerivative continuumWeakReducedRadialJet continuumWeakRadialJet
      simp [wjet,f,g,dir,r,Complex.real_smul,div_eq_mul_inv,mul_comm]
    have hA : continuumWeightedAngularSq r 1 dir wjet/r^2=
        ((∑ i : Fin 3,‖g i x‖^2)-‖continuumWeakRadialJet g x‖^2) := by
      unfold continuumWeightedAngularSq continuumWeakRadialJet
      simp only [one_pow,mul_one,Complex.real_smul]
      change r^2*((∑ i : Fin 3,‖g i x‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*g i x‖^2)/r^2=_
      field_simp [show r≠0 from hr]
      rfl
    unfold K continuumWeightedKineticDensity
    dsimp only
    rw [← hD',hrad,← hA,hang]
  exact ⟨hKI.congr hAE,(integral_congr_ae hAE).symm.trans (continuumReducedKinetic_integral J hG w)⟩

end MolecularGround
