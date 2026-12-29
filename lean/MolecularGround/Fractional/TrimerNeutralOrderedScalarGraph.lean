module

public import MolecularGround.Fractional.TrimerNeutralTrialResidual
public import MolecularGround.Fractional.TrimerNeutralOrderedSymmetry
public import MolecularGround.Fractional.TrimerNeutralSpinGraph
public import MolecularGround.Fractional.TrimerNeutralSignedScalarGraph

/-! Signed scalar graph comparison for the concrete ordered trial. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open LocalizedGap

/-- Uniform scalar graph comparison of the canonical ordered trial component
to the actually selected mirror-even neutral. -/
theorem evenOrderedTrial_scalar_graph {D K A : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap)
    (H : HeatResolvent g.molecule) (hD : 384 * G.R ≤ D) (hRadial : G.Radial)
    (P : G.BlockLabels g H hD) {s : State g.molecule 3} (hs : g.IsNeutralMember s)
    (hsE : |s.energy| ≤ 2) (hD₀ : 6 ≤ D) {T : AtomicTrial (D / 8) K}
    (hA : 0 ≤ A) (hT : AtomicProfile.Accurate T A) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      (eLpNorm ((fun x => evenOrderedTrial g T x evenSpinTag) -
        (fun x => b • s.ψ evenSpinTag x)) 2 volume).toReal +
        (eLpNorm (Δ (fun x => evenOrderedTrial g T x evenSpinTag) -
          (fun x => b • ((2 * (g.molecule.coulombEnergy x - s.energy)) •
            s.ψ evenSpinTag x))) 2 volume).toReal ≤
      (20002 * (20001 / (1 / (16 * G.R)) + 20000) *
        (6 * (1 + AtomicProfile.residualConstant A 3))) / D ^ 2 := by
  let u := fun x => evenOrderedTrial g T x evenSpinTag
  let E := AtomicProfile.referenceEnergy D 3
  have hD' : 0 < D := by linarith
  have hδ : 0 < 1 / (16 * G.R) := by have h := G.radius_pos; positivity
  have hE' : E = -3/2 - 3/D := by norm_num [E,AtomicProfile.referenceEnergy]
  have hE : |E| ≤ 2 := by
    rw [hE']
    apply abs_le.mpr
    have hdiv : 3 / D ≤ (1 : ℝ) / 2 := (div_le_iff₀ hD').2 (by linarith only [hD₀])
    exact ⟨by linarith only [hdiv], by linarith only [show 0 ≤ 3 / D by positivity]⟩
  have hGap : 1 / (16 * G.R) ≤ G.level - E := by
    rw [LocalizedGap.level,hE']
    linarith only [show 0 ≤ 3/D by positivity]
  have hu : IsTest u := evenOrderedTrial_component_test g T evenSpinTag
  have huReal : ∀ᵐ x, (u x).im = 0 := Filter.Eventually.of_forall
    (evenOrderedTrial_real g T evenSpinTag)
  let U : HeatSpace := hu.memLp.toLp u
  have hU : U =ᵐ[volume] u := hu.memLp.coeFn_toLp
  obtain ⟨hR,hRBound⟩ := evenOrderedTrial_residual g hT hD' evenSpinTag
  let res := g.molecule.shifted E u (Δ u)
  let Rv : HeatSpace := hR.toLp res
  have hRv : Rv =ᵐ[volume] res := hR.coeFn_toLp
  have hNorm : ‖U‖ ^ 2 = 1/3 := by
    have ht := evenOrderedTrial_test g T
    have hAnti : IsAntisymmetric (fun σ x => evenOrderedTrial g T x σ) :=
      fun τ σ => Filter.Eventually.of_forall (evenOrderedTrial_exchange g T τ σ)
    have hSpin (σ : Spins 3) (hne : (Finset.univ.filter fun i => σ i = 0).card ≠ 2) :
        (fun x => evenOrderedTrial g T x σ) =ᵐ[volume] 0 :=
      Filter.Eventually.of_forall (evenOrderedTrial_fixed_spin g T σ hne)
    have hh := spinor_integral_sq_of_fixed_spin ht.memLp hAnti hSpin
    rw [show (∫ x, ‖evenOrderedTrial g T x‖ ^ 2) = 1 from
      T.localizedSpinor_norm g evenAssignmentAmplitude evenAssignmentAmplitude_norm (by linarith)] at hh
    rw [show ‖U‖ = (eLpNorm u 2 volume).toReal from Lp.norm_toLp _ hu.memLp, toReal_eLpNorm_sq hu.memLp]
    change 1 = 3 * ∫ x, ‖u x‖ ^ 2 at hh
    linarith only [hh]
  have hm : (Motion.mirror g).pull U = U := by
    apply Lp.ext
    refine ((Motion.mirror g).pull_ae U).trans ?_
    filter_upwards [(Motion.mirror g).mp.quasiMeasurePreserving.ae hU,hU] with z h₁ h₂
    exact h₁.trans ((evenOrderedTrial_mirror g T hT.1 evenSpinTag z).trans h₂.symm)
  have hp : (Motion.electrons g.molecule Central.swap).pull U = -U := by
    apply Lp.ext
    refine ((Motion.electrons g.molecule Central.swap).pull_ae U).trans ?_
    have hSpin : evenSpinTag ∘ Central.swap = evenSpinTag := by decide +kernel
    have hSign : Equiv.Perm.sign Central.swap = -1 :=
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
    filter_upwards [(Motion.electrons g.molecule Central.swap).mp.quasiMeasurePreserving.ae hU,
      hU,Lp.coeFn_neg U] with z h₁ h₂ h₃
    have hx := evenOrderedTrial_exchange g T Central.swap evenSpinTag z
    rw [hSpin,hSign] at hx
    norm_num at hx
    change U (permute Central.swap z) = (-U) z
    change U (permute Central.swap z) = u (permute Central.swap z) at h₁
    rw [h₁,h₃,Pi.neg_apply,h₂]
    exact hx
  obtain ⟨b,hb,hErr⟩ := G.residual_signed_scalar_graph g H hD hRadial P hs hsE hδ hGap hE
    hu huReal hU hRv hNorm hm hp
  have hNormRv : ‖Rv‖ ≤ 6 * (1 + AtomicProfile.residualConstant A 3) / D^2 := by
    have hRC : 0 ≤ AtomicProfile.residualConstant A 3 := by
      unfold AtomicProfile.residualConstant
      positivity
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [show ‖Rv‖ = (eLpNorm res 2 volume).toReal from Lp.norm_toLp _ hR,
      toReal_eLpNorm_sq hR]
    refine hRBound.trans ?_
    rw [div_pow, ← pow_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [hRC,sq_nonneg (AtomicProfile.residualConstant A 3)]
  refine ⟨b,hb,hErr.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hNormRv (by positivity)

end MolecularGround.Fractional.Trimer.AtomicTrial
