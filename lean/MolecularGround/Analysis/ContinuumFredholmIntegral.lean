module
public import MolecularGround.Analysis.ContinuumFredholmPointwise
public import MolecularGround.Analysis.ContinuumInteriorLossExplicit
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumFredholmIntegral_bound
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hG : ∀ v, HasH1Gradient (J none v) (fun i=>J (some i) v))
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • J none v x)
    (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖J (some i) v‖^2)
    (θ τ β : ℝ→ℝ) (E : ℂ) (R L a C : ℝ) (hRL : R≤L) (ha : 0<a) (hC : 0≤C)
    (v : H)
    (hD : Integrable (continuumWeightedPhysicalDensity J mol R θ τ (fun _=>0) β E v))
    (hP : ∀ x : R3,x≠0 →
      a*(continuumWeightedKineticDensity J (fun _=>0) v x+‖J none v x‖^2) ≤
      (continuumWeightedPhysicalDensity J mol R θ τ (fun _=>0) β E v x).re+
      (if ‖x‖<L then C*‖J none v x‖^2 else 0)+
      (if ‖x‖<R then mol.potential x*‖J none v x‖^2 else 0)) :
    (a/2)*(‖J none v‖^2+∑ i : Fin 3,‖J (some i) v‖^2) ≤
      (∫ x, continuumWeightedPhysicalDensity J mol R θ τ (fun _=>0) β E v x).re+
      (C+Cpot/(2*a))*‖continuumBallMultiplier L (J none v)‖^2 := by
  let K := continuumWeightedKineticDensity J (fun _=>0) v
  let D := continuumWeightedPhysicalDensity J mol R θ τ (fun _=>0) β E v
  let V := fun x=>‖J none v x‖^2
  let b := (ball (0:R3) L).indicator (fun x=>C*V x)
  let p := (ball (0:R3) R).indicator (fun x=>mol.potential x*V x)
  have h0 : J none v=ᵐ[volume] fun x=>(Real.exp ((fun _ : ℝ=>0) ‖x‖):ℂ)*J none v x := by simp
  have hi (i : Fin 3) : J (some i) v=ᵐ[volume] fun x=>
      (Real.exp ((fun _ : ℝ=>0) ‖x‖):ℂ)*(J (some i) v x+
        (deriv (fun _ : ℝ=>(0:ℝ)) ‖x‖:ℝ)*(continuumDirection x i:ℂ)*J none v x) := by simp
  obtain ⟨hKI,hK⟩ := continuumWeightedKineticDensity_integral J hG (fun _=>0) v v h0 hi
  have hVI : Integrable V := (Lp.memLp (J none v)).integrable_norm_pow two_ne_zero
  have hV : ∫ x,V x=‖J none v‖^2 := by rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _)]
  have hbI : Integrable b := (hVI.const_mul C).indicator measurableSet_ball
  have hpI : Integrable p := (continuumPhysicalCoulomb_integrable J W mol hW v).indicator measurableSet_ball
  have hA : (fun x=>a*(K x+V x)) ≤ᵐ[volume] (fun x=> (D x).re+b x+p x) := by
    filter_upwards [isRelative_id.ae_ne (0:R3)] with x hx
    have hx0 : x≠0 := by simpa using hx
    have hh := hP x hx0
    have hb : b x=(if ‖x‖<L then C*V x else 0) := by unfold b; by_cases hr : ‖x‖<L <;> simp [mem_ball,dist_zero_right,hr]
    have hp : p x=(if ‖x‖<R then mol.potential x*V x else 0) := by unfold p; by_cases hr : ‖x‖<R <;> simp [mem_ball,dist_zero_right,hr]
    rw [hb,hp]
    exact hh
  have hI := integral_mono_ae ((hKI.add hVI).const_mul a) ((hD.re.add hbI).add hpI) hA
  have hb : (∫ x,b x)=C*‖continuumBallMultiplier L (J none v)‖^2 := by
    unfold b V
    rw [integral_indicator measurableSet_ball,integral_const_mul,continuumBallMultiplier_normSq]
  have hp : (∫ x,p x)=∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2 := by
    unfold p V
    rw [integral_indicator measurableSet_ball]
  have hSplit : (∫ x,a*(K x+V x))=a*((∫ x,K x)+(∫ x,V x)) := by
    rw [integral_const_mul,integral_add hKI hVI]
  have hSplit' : (∫ x,(D x).re+b x+p x)=(∫ x,D x).re+(∫ x,b x)+(∫ x,p x) := by
    have hDR : Integrable (fun x=>(D x).re) := hD.re
    have hDRb : Integrable (fun x=>(D x).re+b x) := hDR.add hbI
    have hR : (∫ x,(D x).re)=(∫ x,D x).re := integral_re hD
    rw [integral_add hDRb hpI,integral_add hDR hbI,hR]
  change (∫ x,a*(K x+V x))≤∫ x,(D x).re+b x+p x at hI
  rw [hSplit,hSplit',hb,hp,hV] at hI
  change (∫ x,K x)=∑ i : Fin 3,‖J (some i) v‖^2 at hK
  rw [hK] at hI
  have hLoss := continuumInteriorLoss_physical_explicit mol J W Cpot R (a/2) hCpot (by positivity) hW hWkin v
  have hLoss' := (le_abs_self (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2)).trans hLoss
  have hden : Cpot/(4*(a/2))=Cpot/(2*a) := by ring_nf
  rw [hden] at hLoss'
  have hMR := mul_le_mul_of_nonneg_left (continuumLocalMass_mono (J none v) hRL)
    (show 0≤Cpot/(2*a) by positivity)
  have hM := mul_nonneg (show 0≤a/2 by positivity) (sq_nonneg ‖J none v‖)
  change _≤(∫ x,D x).re+_
  nlinarith only [hI,hLoss',hMR,hM]

end MolecularGround
