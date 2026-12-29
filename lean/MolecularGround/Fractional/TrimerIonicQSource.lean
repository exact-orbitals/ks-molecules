module

public import MolecularGround.Fractional.TrimerIonicProjectorFormula
public import MolecularGround.Fractional.TrimerUniformIonSource
import all MolecularGround.Fractional.TrimerIonicTaggedProjection

/-! The true ionic projected source uses the same normalized ion
and the monopole-subtracted tagged Coulomb multiplier. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- Lift a scalar multiplier on all components of the ion into the
specified tagged spin, without losing more than the finite spin factor. -/
theorem ionicTaggedEmbed_weighted {mol : Molecule} (ion : State mol 2) (τ : Spins 1)
    (W : Config 2 → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ σ : Spins 2, MemLp (fun y => W y • ion.ψ σ y) 2 volume ∧
      Real.sqrt (∫ y, ‖W y • ion.ψ σ y‖^2) ≤ B) :
    ∃ V : TaggedSpace 2, V =ᵐ[volume] (fun y => W y • ionicTaggedEmbed ion τ y) ∧ ‖V‖ ≤ 2*B := by
  let e := oneLeaves (0 : Fin 3)
  let f := fun y => W y • ionicTaggedRaw ion τ y
  have hf : MemLp f 2 volume := by
    apply MemLp.of_eval_piLp
    intro i
    by_cases h : (e.joinSpin.symm i).1 = τ
    · simpa only [f,PiLp.smul_apply,ionicTaggedRaw,e,h,ite_true] using
        (hW (e.joinSpin.symm i).2).1
    · simpa only [f,PiLp.smul_apply,ionicTaggedRaw,e,h,ite_false,smul_zero] using
        (MemLp.zero' : MemLp (fun _ : Config 2 => (0 : ℂ)) 2 volume)
  refine ⟨hf.toLp f, ?_, ?_⟩
  · filter_upwards [hf.coeFn_toLp,(ionicTaggedRaw_memLp ion τ).coeFn_toLp] with y hy he
    change ionicTaggedEmbed ion τ y = ionicTaggedRaw ion τ y at he
    simpa only [f,he] using hy
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [Lp.norm_toLp,toReal_eLpNorm_sq hf]
    have hN (y : Config 2) : ‖f y‖^2 = ∑ σ : Spins 2, ‖W y • ion.ψ σ y‖^2 := by
      rw [EuclideanSpace.norm_sq_eq,← e.joinSpin.sum_comp,Fintype.sum_prod_type,
        Finset.sum_eq_single τ]
      · simp only [f,PiLp.smul_apply,e,ionicTaggedRaw_join,ite_true]
      · intro υ _ h
        simp [f,e,ionicTaggedRaw_join,h]
      · simp
    simp_rw [hN]
    rw [integral_finsetSum _ fun σ _ => (hW σ).1.integrable_norm_pow two_ne_zero]
    have hS (σ : Spins 2) : (∫ y, ‖W y • ion.ψ σ y‖^2) ≤ B^2 := by
      have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hW σ).2 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at H
    refine (Finset.sum_le_sum fun σ _ => hS σ).trans_eq ?_
    have hCard : Fintype.card (Spins 2) = 4 := by decide
    simp only [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul]
    ring

/-- The component not removed by the ionic projector has the true
monopole-subtracted bound proportional to the neutral norm. -/
theorem eventually_ionicTaggedQ_source :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D),
      (∀ k, ‖g.position k‖ ≤ D) → ∀ (P : PhysicalPair g) (X : Config 1),
      24*D+1548 ≤ ‖pos X 0‖ → ∀ F : TaggedSpace 2,
      ∃ B : TaggedSpace 2,
        B =ᵐ[volume] (fun y => (g.molecule.tagEnergy X y+1/‖pos X 0‖) •
          ionicTaggedProject P.ion F y) ∧
        ‖ionicTaggedQ P.ion B‖ ≤ (C*D/‖pos X 0‖^2)*‖F‖ := by
  obtain ⟨D₀,C,hD₀,hC,hW⟩ := equilateralIon_uniformMonopoleL2
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D₀] with D hD g hg P X hX F
  let r := ‖pos X 0‖
  let W := fun y : Config 2 => g.molecule.tagEnergy X y+1/r
  let B := C*D/r^2
  have hD1 := hD₀.trans hD
  have hB : 0 ≤ B := by dsimp [B]; positivity
  choose Z hZ hN using fun τ : Spins 1 =>
    ionicTaggedEmbed_weighted P.ion τ W hB
      (fun σ => hW D hD g hg P.ion P.hi.1 σ X hX)
  let a := fun τ => ionicTaggedAmplitude P.ion τ F
  let V := ∑ τ, a τ • Z τ
  refine ⟨V,?_ ,?_⟩
  · have he : ionicTaggedProject P.ion F = ∑ τ, a τ • ionicTaggedEmbed P.ion τ :=
      ionicTaggedProject_eq_sum P.ion P.hi.1.1 F
    rw [he]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun τ => a τ • Z τ),
      Lp.coeFn_finsetSum Finset.univ (fun τ => a τ • ionicTaggedEmbed P.ion τ),
      ae_all_iff.2 hZ,ae_all_iff.2 fun τ => Lp.coeFn_smul (a τ) (Z τ),
      ae_all_iff.2 fun τ => Lp.coeFn_smul (a τ) (ionicTaggedEmbed P.ion τ)]
      with y hy hy' hz hs hs'
    change V y = W y • (∑ τ, a τ • ionicTaggedEmbed P.ion τ) y
    rw [hy,hy',Finset.sum_apply,Finset.sum_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ _ => by
      rw [hs τ,hs' τ,Pi.smul_apply,Pi.smul_apply,hz τ,smul_comm]
  · have hQ : ‖ionicTaggedQ P.ion V‖ ≤ ‖V‖ := by
      unfold ionicTaggedQ
      exact Submodule.norm_starProjection_apply_le _ V
    have ha (τ : Spins 1) : ‖a τ‖ ≤ ‖F‖ := by
      dsimp only [a]
      rw [← ionicTaggedEmbed_inner]
      exact (norm_inner_le_norm _ _).trans_eq (by
        rw [(ionicTaggedEmbed_orthonormal P.ion P.hi.1.1).norm_eq_one,one_mul])
    have hCard : Fintype.card (Spins 1) = 2 := by decide
    refine hQ.trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => ‖F‖ * (2*B)) (fun τ _ => ?_)).trans_eq ?_
    · rw [norm_smul]
      exact mul_le_mul (ha τ) (hN τ) (norm_nonneg _) (norm_nonneg _)
    · simp only [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,B]
      ring

end MolecularGround.Fractional.ReciprocalCrossing
