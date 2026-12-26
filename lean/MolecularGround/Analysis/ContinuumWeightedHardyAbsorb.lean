module

public import MolecularGround.Analysis.ContinuumWeightedGlobalAssembly
public import MolecularGround.Analysis.ContinuumWeightedMass
public import MolecularGround.Analysis.ContinuumInteriorLossExplicit

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumLocalMass_ae_eq
    (f g : ContinuumL2) (L : ℝ)
    (h : ∀ᵐ x, x∈ball (0:R3) L → f x=g x) :
    ‖continuumBallMultiplier L f‖^2=‖continuumBallMultiplier L g‖^2 := by
  rw [continuumBallMultiplier_normSq,continuumBallMultiplier_normSq]
  apply integral_congr_ae
  filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_ball] with x hx hxU
  rw [hx hxU]

theorem continuumLocalMass_mono (f : ContinuumL2) {R L : ℝ} (hRL : R≤L) :
    ‖continuumBallMultiplier R f‖^2≤‖continuumBallMultiplier L f‖^2 := by
  rw [continuumBallMultiplier_normSq,continuumBallMultiplier_normSq]
  exact setIntegral_mono_set ((Lp.memLp f).integrable_norm_pow two_ne_zero).integrableOn
    (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ fun x hx => ball_subset_ball hRL hx)

theorem continuumWeightedHardyAbsorb
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ u,W u=ᵐ[volume] fun x => mol.potential x • J none u x)
    (hWkin : ∀ u,‖W u‖^2≤Cpot*∑ i : Fin 3,‖J (some i) u‖^2)
    (θ τ μ β : ℝ→ℝ) (a Eabs R L C₀ : ℝ) (ha : 0<a) (hE : 0≤Eabs) (hE₁ : Eabs≤1) (hRL : R≤L)
    (hμ : ∀ r<L, μ r=0) :
    ∀ (E : ℂ) (v w : H)
      (h0 : J none w =ᵐ[volume] fun x => (Real.exp (μ ‖x‖):ℂ)*J none v x)
      (hi : ∀ i : Fin 3, J (some i) w =ᵐ[volume] fun x =>
        (Real.exp (μ ‖x‖):ℂ)*(J (some i) v x+(deriv μ ‖x‖:ℝ)*(continuumDirection x i:ℂ)*J none v x)),
      a*((∫ x,continuumWeightedKineticDensity J μ v x)+
        (∫ x in {x : R3 | L≤‖x‖}, continuumWeightedMassDensity J μ Eabs v x)) ≤
        (∫ x,continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re+
        C₀*‖continuumBallMultiplier L (J none v)‖^2+
        (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2) →
      (a/2)*((∫ x,continuumWeightedKineticDensity J μ v x)+(∫ x,continuumWeightedMassDensity J μ Eabs v x)) ≤
        (∫ x,continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re+
        (|C₀|+Cpot/a+5*a)*‖continuumBallMultiplier L (J none v)‖^2 := by
  intro E v w h0 hi hGlobal
  let D := Cpot/a
  have hD : 0≤D := by positivity
  have hLoss := continuumInteriorLoss_physical_explicit mol J W Cpot R (a/4) hCpot (by positivity) hW hWkin w
  have hDen : Cpot/(4*(a/4))=D := by unfold D; ring
  rw [hDen] at hLoss
  have hweq : ∀ᵐ x, x∈ball (0:R3) L → J none w x=J none v x := by
    filter_upwards [h0] with x hx hxU
    have hr : ‖x‖<L := by simpa [mem_ball,dist_zero_right] using hxU
    rw [hx,hμ _ hr,Real.exp_zero,Complex.ofReal_one,one_mul]
  have hM := continuumLocalMass_ae_eq (J none w) (J none v) L hweq
  have hMR := continuumLocalMass_mono (J none w) hRL
  have hIeq : (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2)=
    ∫ x in ball (0:R3) R,mol.potential x*‖J none w x‖^2 := by
    apply integral_congr_ae
    filter_upwards [hweq.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem measurableSet_ball] with x hx hxR
    rw [hx (ball_subset_ball hRL hxR)]
  obtain ⟨hKI,hKeq⟩ := continuumWeightedKineticDensity_integral J hG μ v w h0 hi
  obtain ⟨hMI,hMIbound⟩ := continuumWeightedMass_inner_bound J hG μ Eabs L (1/16) hE (by norm_num) v w h0
  have hP := hLoss
  rw [←hIeq] at hP
  have hP' := (le_abs_self (∫ x in ball (0:R3) R,mol.potential x*‖J none v x‖^2)).trans hP
  have hPmass := mul_le_mul_of_nonneg_left hMR hD
  rw [hM] at hPmass
  rw [hKeq] at hGlobal ⊢
  rw [hM] at hMIbound
  norm_num at hMIbound
  have hMsplit : (∫ x in ball (0:R3) L,continuumWeightedMassDensity J μ Eabs v x)+
      (∫ x in {x : R3 | L≤‖x‖},continuumWeightedMassDensity J μ Eabs v x)=
      ∫ x,continuumWeightedMassDensity J μ Eabs v x := by
    have he : {x : R3 | L≤‖x‖}=(ball (0:R3) L)ᶜ := by ext x; simp [mem_ball,dist_zero_right,not_lt]
    rw [he]
    exact integral_add_compl measurableSet_ball hMI
  rw [←hMsplit]
  have hMin : 0≤∫ x in ball (0:R3) L,continuumWeightedMassDensity J μ Eabs v x :=
    integral_nonneg fun x => continuumWeightedMassDensity_nonneg J μ Eabs hE v x
  have hMout : 0≤∫ x in {x : R3 | L≤‖x‖},continuumWeightedMassDensity J μ Eabs v x :=
    integral_nonneg fun x => continuumWeightedMassDensity_nonneg J μ Eabs hE v x
  have hMM := mul_le_mul_of_nonneg_left hMIbound ha.le
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg ‖continuumBallMultiplier L (J none v)‖)
  have hMassnonneg := mul_nonneg (show 0≤a/2 by positivity) (add_nonneg hMin hMout)
  have hextra := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 4+Eabs≤5 by linarith) ha.le)
    (sq_nonneg ‖continuumBallMultiplier L (J none v)‖)
  change _≤_+(|C₀|+D+5*a)*‖continuumBallMultiplier L (J none v)‖^2
  nlinarith only [hGlobal,hP',hPmass,hMM,hC,hMassnonneg,hextra]

end MolecularGround
