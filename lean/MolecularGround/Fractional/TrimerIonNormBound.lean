module

public import MolecularGround.Fractional.TrimerIonUniformGraph
public import MolecularGround.Fractional.TrimerTaggedConfigurationEmbedding
public import MolecularGround.Fractional.TrimerTaggedFiber

/-! Uniform pointwise bound for the continuous physical ionic root density. -/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- Bounded ionic energies give a common tagged supremum for normalized ions. -/
theorem ionRootDensity_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℝ} (g : EquilateralTrimer D)
      (ion : State g.molecule 2), ion.IsGround → ion.normSq = 1 → |ion.energy| ≤ 2 →
      ∀ {ρ : R3 → ℝ}, ρ =ᵐ[volume] densityOf ion.spinor → Continuous ρ →
      ∀ x, Real.sqrt (ρ x) ≤ C := by
  obtain ⟨C,hC,hEval⟩ := exists_configurationTaggedFiber_continuous
  refine ⟨2 * C * 20001 + 1, by positivity, fun {D} g ion hi hn hE {ρ} hρ hc x => ?_⟩
  let ℓ (y : Config 2) := (2 * (g.molecule.coulombEnergy y - ion.energy)) • ion.spinor y
  have hℓ : HasH2Laplacian ion.spinor ion.spinorGradient ℓ := neutralSpinor_groundH2 hi
  have hU (σ : Spins 2) : HasH2Laplacian (ion.ψ σ) (ion.grad σ)
      (fun y => (2 * (g.molecule.coulombEnergy y - ion.energy)) • ion.ψ σ y) :=
    (ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      ion.equation hi.2.le hi.excess_eq_zero σ hη
  have he (σ : Spins 2) :
      (∫ y, ‖(2 * (g.molecule.coulombEnergy y - ion.energy)) • ion.ψ σ y‖ ^ 2) ≤
        20000 ^ 2 * (∫ y, ‖ion.ψ σ y‖ ^ 2) := by
    let l := fun y => (2 * (g.molecule.coulombEnergy y - ion.energy)) • ion.ψ σ y
    have h0 : g.molecule.shifted ion.energy (ion.ψ σ) l = 0 := by
      funext y
      simp only [Molecule.shifted, l, Pi.zero_apply]
      module
    have hb := Trimer.EquilateralTrimer.ion_uniform_laplacian_graph g hE (hU σ)
    rw [h0, eLpNorm_zero, ENNReal.toReal_zero, add_zero] at hb
    change (∫ y, ‖l y‖ ^ 2) ≤ _
    rw [← toReal_eLpNorm_sq (hU σ).memLp_laplacian,
      ← toReal_eLpNorm_sq (ion.hasH1Gradient σ).memLp, ← mul_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2
  have hf : (eLpNorm ion.spinor 2 volume).toReal = 1 := by
    have h : (eLpNorm ion.spinor 2 volume).toReal ^ 2 = 1 := by
      rw [toReal_eLpNorm_sq hℓ.hasH1Gradient.memLp]
      calc
        _ = ∫ y, ion.totalDensity y := integral_congr_ae (ae_of_all _ ion.length_sq)
        _ = 1 := ion.normSq_eq.symm.trans hn
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm ion.spinor 2 volume)]
  have hl : (eLpNorm ℓ 2 volume).toReal ≤ 20000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by norm_num)
    rw [toReal_eLpNorm_sq hℓ.memLp_laplacian]
    have hsum (y : Config 2) : ‖ℓ y‖ ^ 2 =
        ∑ σ, ‖(2 * (g.molecule.coulombEnergy y - ion.energy)) • ion.ψ σ y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun σ _ => (hU σ).memLp_laplacian.integrable_norm_pow two_ne_zero)]
    refine (Finset.sum_le_sum fun σ _ => he σ).trans_eq ?_
    rw [← Finset.mul_sum]
    change 20000 ^ 2 * ion.normSq = _
    rw [hn, mul_one]
  obtain ⟨F,hF,hFae,hFb⟩ := hEval (0 : Fin 2) hℓ
  have hTagged : (fun y => Real.sqrt 2 • F y) =ᵐ[volume] taggedFiber ion := by
    filter_upwards [hFae, taggedSlice_mem ion] with y hfy hmem
    rw [hfy]
    have hmem' : MemLp (fun z => ion.spinor (putAt (0 : Fin 2) y z)) 2 volume := hmem
    simp only [configurationTaggedFiber, taggedFiber, dite_eq_left hmem, dite_eq_left hmem']
    norm_num
    rfl
  have hρae : (fun y => Real.sqrt (ρ y)) =ᵐ[volume] fun y => ‖Real.sqrt 2 • F y‖ := by
    have hd : densityOf ion.spinor = contactSectorVectorDensity ion := by
      unfold densityOf contactSectorVectorDensity
      congr 1
      funext j y
      exact ion.length_sq y
    filter_upwards [hρ, taggedFiber_norm ion, hTagged] with y hy hy' hyF
    rw [hy, hd, ← hy', Real.sqrt_sq (norm_nonneg _), hyF]
  have hPoint := Measure.eq_of_ae_eq hρae (Real.continuous_sqrt.comp hc)
    ((hF.const_smul (Real.sqrt 2)).norm)
  rw [congrFun hPoint x, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hFx := (hFb x).trans (mul_le_mul_of_nonneg_left (add_le_add hf.le hl) hC)
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  calc
    _ ≤ 2 * (C * (1 + 20000)) := mul_le_mul hs hFx (norm_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

end MolecularGround.Fractional.ReciprocalCrossing
