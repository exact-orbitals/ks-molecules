module

public import MolecularGround.Fractional.FockDephasing
public import MolecularGround.Analysis.Limits

/-!
# Coulomb sector energies under normalization

A positive rescaling of a sector wave rescales its extended energy by the
square of the scalar. The inverse scaling treats empty form domains as well.
-/

open MeasureTheory
open scoped ENNReal

public noncomputable section

namespace MolecularGround.Fractional

private def scaleSectorState {mol : Molecule} {n : ℕ} (s : State mol n) (c : ℝ) : State mol n where
  ψ σ x := c • s.ψ σ x
  grad σ a x := c • s.grad σ a x
  hasH1Gradient σ := (s.hasH1Gradient σ).const_smul c
  antisymmetric π σ := (s.antisymmetric π σ).mono fun x hx => by
    simp only [Complex.real_smul, hx]
    ring
  integrable_coulomb σ := ((s.integrable_coulomb σ).const_mul (c ^ 2)).congr
    (ae_of_all _ fun x => by
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)

private theorem energy_scaleSectorState {mol : Molecule} {n : ℕ} (s : State mol n) (c : ℝ) :
    (scaleSectorState s c).energy = c ^ 2 * s.energy := by
  unfold State.energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [scaleSectorState, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  ring

private theorem sectorShiftedEnergy_smul_le (mol : Molecule) (shift : ℝ) {n : ℕ}
    (ψ : Spins n → Config n → ℂ) {c : ℝ} (hc : 0 < c) :
    sectorShiftedEnergy mol shift (fun σ x => c • ψ σ x) ≤
      ENNReal.ofReal (c ^ 2) * sectorShiftedEnergy mol shift ψ := by
  unfold sectorShiftedEnergy
  rw [ENNReal.mul_iInf_of_ne (by simp [hc.ne']) ENNReal.ofReal_ne_top]
  refine le_iInf fun s => ?_
  let t : {t : State mol n // ∀ σ, t.ψ σ =ᵐ[volume] fun x => c • ψ σ x} :=
    ⟨scaleSectorState s.1 c, fun σ => (s.2 σ).mono fun x hx => by simp [scaleSectorState, hx]⟩
  refine (iInf_le _ t).trans_eq ?_
  dsimp only [t]
  rw [energy_scaleSectorState, sectorNormSq_smul, ← ENNReal.ofReal_mul (sq_nonneg c)]
  congr 1
  ring

/-- Positive rescaling preserves the extended Coulomb trace up to the square
of the scalar, including the value infinity. -/
theorem sectorShiftedEnergy_smul (mol : Molecule) (shift : ℝ) {n : ℕ}
    (ψ : Spins n → Config n → ℂ) {c : ℝ} (hc : 0 < c) :
    sectorShiftedEnergy mol shift (fun σ x => c • ψ σ x) =
      ENNReal.ofReal (c ^ 2) * sectorShiftedEnergy mol shift ψ := by
  apply le_antisymm (sectorShiftedEnergy_smul_le mol shift ψ hc)
  have h := sectorShiftedEnergy_smul_le mol shift (fun σ x => c • ψ σ x) (inv_pos.mpr hc)
  have he : (fun σ x => c⁻¹ • (c • ψ σ x)) = ψ := by
    funext σ x
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [he] at h
  have hcancel : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((c⁻¹) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, ENNReal.ofReal_one]
  calc
    _ ≤ ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal ((c⁻¹) ^ 2) *
        sectorShiftedEnergy mol shift (fun σ x => c • ψ σ x)) := by gcongr
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]

/-- A sector wave vanishing almost everywhere has the zero sector as a form
witness and therefore has zero shifted energy. -/
theorem sectorShiftedEnergy_zero_ae (mol : Molecule) (shift : ℝ) {n : ℕ}
    (ψ : Spins n → Config n → ℂ) (hz : ∀ σ, ψ σ =ᵐ[volume] 0) :
    sectorShiftedEnergy mol shift ψ = 0 := by
  let z : State mol n :=
    ⟨0, 0, fun _ => ⟨MemLp.zero', fun _ => MemLp.zero', fun _ _ _ => by simp⟩,
      fun _ _ => ae_of_all _ fun _ => by simp, fun _ => by simp⟩
  have hnorm : sectorNormSq ψ = 0 := by
    unfold sectorNormSq
    refine Finset.sum_eq_zero fun σ _ => ?_
    calc
      _ = ∫ _ : Config n, (0 : ℝ) := integral_congr_ae ((hz σ).mono fun x hx => by
        change ψ σ x = 0 at hx
        simp [hx])
      _ = _ := integral_zero _ _
  apply le_antisymm _ bot_le
  unfold sectorShiftedEnergy
  let w : {s : State mol n // ∀ σ, s.ψ σ =ᵐ[volume] ψ σ} := ⟨z, fun σ => (hz σ).symm⟩
  refine (iInf_le _ w).trans_eq ?_
  simp [w, z, State.energy, hnorm]

namespace FockEnsemble

/-- The extended shifted energy is unchanged, including at infinity. -/
theorem dephase_shiftedEnergy (Γ : FockEnsemble) (mol : Molecule) (shift : ℝ) :
    Γ.dephase.shiftedEnergy mol shift = Γ.shiftedEnergy mol shift :=
  Γ.dephase_diagonalObservable (fun _ ψ => sectorShiftedEnergy mol shift ψ)
    (fun _ ψ => sectorShiftedEnergy_zero_ae mol shift ψ)
    (fun _ ψ _ => sectorShiftedEnergy_smul mol shift ψ)

theorem dephase_hasEnergy_iff (Γ : FockEnsemble) (mol : Molecule) (N E : ℝ) :
    Γ.dephase.HasEnergy mol N E ↔ Γ.HasEnergy mol N E := by
  simp only [HasEnergy, dephase_hasMean_iff, dephase_shiftedEnergy]

theorem dephase_isGround_iff (Γ : FockEnsemble) (mol : Molecule) (N : ℝ) :
    Γ.dephase.IsGround mol N ↔ Γ.IsGround mol N := by
  simp only [IsGround, dephase_hasEnergy_iff]

end FockEnsemble

end MolecularGround.Fractional
