module

public import MolecularGround.Fractional.TrimerIonSpectralBlock

/-! Exact form and mass after subtracting finitely many orthonormal ionic eigenmodes. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

private theorem ionMass_eq_norm {U : IonSpace} {u : Config 2 → ℂ} (h : U =ᵐ[volume] u) :
    (∫ x, ‖u x‖ ^ 2) = ‖U‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae h h]
  simp only [real_inner_self_eq_norm_sq]

private theorem subtract_single_mass (U W : IonSpace) (hu : ‖U‖ = 1) :
    ‖W‖ ^ 2 = ‖⟪U, W⟫_ℂ‖ ^ 2 + ‖W - ⟪U, W⟫_ℂ • U‖ ^ 2 := by
  let c := ⟪U, W⟫_ℂ
  have hu' : ⟪U, U⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  have hOrth : ⟪c • U, W - c • U⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, hu', mul_one]
    change _ * (c - c) = _
    rw [sub_self, mul_zero]
  have hS : c • U + (W - c • U) = W := by abel
  have H := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  rw [hS, norm_smul, hu, mul_one] at H
  simpa only [pow_two, c] using H

private theorem inner_sum_modes {ι : Type*} [DecidableEq ι] (u : ι → IonSpace) (hOrtho : Orthonormal ℂ u)
    (S : Finset ι) (c : ι → ℂ) (i : ι) :
    ⟪u i, ∑ j ∈ S, c j • u j⟫_ℂ = if i ∈ S then c i else 0 := by
  classical
  rw [inner_sum]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hOrtho.norm_eq_one]
      norm_num
    · intro j _ hj
      rw [inner_smul_right, hOrtho.2 (Ne.symm hj), mul_zero]
    · exact fun h => (h hi).elim
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => by
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [inner_smul_right, hOrtho.2 hne, mul_zero]

private theorem ion_removeFinite_aux {ι : Type*} {mol : Molecule}
    (u : ι → IonSpace) (du : ι → Fin 2 × Fin 3 → Config 2 → ℂ)
    (l : ι → Config 2 → ℂ) (E : ι → ℝ) (hOrtho : Orthonormal ℂ u)
    (h₂ : ∀ i, HasH2Laplacian (u i) (du i) (l i))
    (hEigen : ∀ i, mol.shifted (E i) (u i) (l i) =ᵐ[volume] 0)
    {v : Config 2 → ℂ} {dv : Fin 2 × Fin 3 → Config 2 → ℂ} (hv : HasH1Gradient v dv)
    (S : Finset ι) :
    let V : IonSpace := hv.memLp.toLp v
    let c := fun i => ⟪u i, V⟫_ℂ
    let R := V - ∑ i ∈ S, c i • u i
    ∃ w dw, HasH1Gradient w dw ∧ R =ᵐ[volume] w ∧
      (∀ y, v y = (∑ i ∈ S, c i • u i y) + w y) ∧
      (∫ y, ‖v y‖ ^ 2) = (∑ i ∈ S, ‖c i‖ ^ 2) + (∫ y, ‖w y‖ ^ 2) ∧
      energyForm mol v dv = (∑ i ∈ S, E i * ‖c i‖ ^ 2) + energyForm mol w dw := by
  classical
  let V : IonSpace := hv.memLp.toLp v
  let c := fun i => ⟪u i, V⟫_ℂ
  change ∃ w dw, HasH1Gradient w dw ∧ (V - ∑ i ∈ S, c i • u i) =ᵐ[volume] w ∧
    (∀ y, v y = (∑ i ∈ S, c i • u i y) + w y) ∧
    (∫ y, ‖v y‖ ^ 2) = (∑ i ∈ S, ‖c i‖ ^ 2) + (∫ y, ‖w y‖ ^ 2) ∧
    energyForm mol v dv = (∑ i ∈ S, E i * ‖c i‖ ^ 2) + energyForm mol w dw
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨v, dv, hv, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.sum_empty, sub_zero] using hv.memLp.coeFn_toLp
    · simp
    · simp
    · simp
  | @insert i S hi ih =>
    obtain ⟨w, dw, hw, hW, hPt, hMass, hEnergy⟩ := ih
    let W : IonSpace := V - ∑ j ∈ S, c j • u j
    let z := fun y => w y - c i • u i y
    let dz := fun q y => dw q y - c i • du i q y
    have hAi := (h₂ i).clm (complexMult (c i))
    have hz : HasH1Gradient z dz := hw.sub hAi.hasH1Gradient
    have hR : V - ∑ j ∈ insert i S, c j • u j = W - c i • u i := by
      rw [Finset.sum_insert hi]
      dsimp only [W]
      abel
    have hZ : (W - c i • u i) =ᵐ[volume] z := by
      filter_upwards [Lp.coeFn_sub W (c i • u i), Lp.coeFn_smul (c i) (u i), hW]
        with y hy hu hw'
      change W y = w y at hw'
      simp only [z, hy, Pi.sub_apply, hu, Pi.smul_apply, hw']
    have hc : ⟪u i, W⟫_ℂ = c i := by
      rw [show W = V - ∑ j ∈ S, c j • u j from rfl, inner_sub_right,
        inner_sum_modes u hOrtho S c i, ite_eq_right hi, sub_zero]
    have hM := subtract_single_mass (u i) W (hOrtho.norm_eq_one i)
    rw [hc, ← ionMass_eq_norm (show W =ᵐ[volume] w from hW), ← ionMass_eq_norm hZ] at hM
    have hZero : mol.shifted (E i) (fun y => complexMult (c i) (u i y))
        (fun y => complexMult (c i) (l i y)) =ᵐ[volume] 0 := by
      filter_upwards [hEigen i] with y hy
      simpa only [Molecule.shifted, Pi.zero_apply, map_add, map_smul, map_zero] using
        congrArg (complexMult (c i)) hy
    have hShift := ion_shifted_energy_sub_of_source hAi hZero
      (MemLp.zero : MemLp (0 : Config 2 → ℂ) 2 volume) hw
    change energyForm mol z dz - E i * (∫ y, ‖z y‖ ^ 2) =
      energyForm mol w dw - E i * (∫ y, ‖w y‖ ^ 2) - ∫ y, ⟪(0 : ℂ), _⟫_ℝ at hShift
    simp only [inner_zero_left, integral_zero, sub_zero] at hShift
    rw [hM] at hShift
    have hStep : energyForm mol w dw = E i * ‖c i‖ ^ 2 + energyForm mol z dz := by
      linarith only [hShift]
    refine ⟨z, dz, hz, by rw [hR]; exact hZ, ?_, ?_, ?_⟩
    · intro y
      rw [Finset.sum_insert hi, hPt y]
      dsimp only [z]
      abel
    · rw [Finset.sum_insert hi, hMass, hM]
      ring
    · rw [Finset.sum_insert hi, hEnergy, hStep]
      ring

/-- Subtracting every supplied orthonormal eigenmode gives an H¹ high
representative, whose L² class is orthogonal to every mode. The mass and
the Coulomb form both split exactly, with the mode coefficients in L². -/
theorem ion_removeOrthonormalModes {ι : Type*} [Fintype ι] {mol : Molecule}
    (u : ι → IonSpace) (du : ι → Fin 2 × Fin 3 → Config 2 → ℂ)
    (l : ι → Config 2 → ℂ) (E : ι → ℝ) (hOrtho : Orthonormal ℂ u)
    (h₂ : ∀ i, HasH2Laplacian (u i) (du i) (l i))
    (hEigen : ∀ i, mol.shifted (E i) (u i) (l i) =ᵐ[volume] 0)
    {v : Config 2 → ℂ} {dv : Fin 2 × Fin 3 → Config 2 → ℂ} (hv : HasH1Gradient v dv) :
    let V : IonSpace := hv.memLp.toLp v
    let c := fun i => ⟪u i, V⟫_ℂ
    let R := V - ∑ i, c i • u i
    ∃ w dw, HasH1Gradient w dw ∧ R =ᵐ[volume] w ∧ (∀ i, ⟪u i,R⟫_ℂ = 0) ∧
      (∀ y, v y = (∑ i, c i • u i y) + w y) ∧
      (∫ y, ‖v y‖ ^ 2) = (∑ i, ‖c i‖ ^ 2) + (∫ y, ‖w y‖ ^ 2) ∧
      energyForm mol v dv = (∑ i, E i * ‖c i‖ ^ 2) + energyForm mol w dw := by
  classical
  intro V c R
  obtain ⟨w, dw, hw, hR, hPt, hMass, hForm⟩ :=
    ion_removeFinite_aux u du l E hOrtho h₂ hEigen hv Finset.univ
  refine ⟨w, dw, hw, hR, ?_, hPt, hMass, hForm⟩
  intro i
  rw [show R = V - ∑ j, c j • u j from rfl, inner_sub_right,
    inner_sum_modes u hOrtho Finset.univ c i, ite_eq_left (Finset.mem_univ i)]
  exact sub_self (c i)

/-- The zero shifted source is the exact Coulomb weak eigen-equation
with its canonical Laplacian representative. -/
theorem ion_h2Solution_of_shifted_zero {mol : Molecule} {E : ℝ}
    {u l : Config 2 → ℂ} {du : Fin 2 × Fin 3 → Config 2 → ℂ}
    (h : HasH2Laplacian u du l) (he : mol.shifted E u l =ᵐ[volume] 0) :
    IsH2Solution mol E u du := by
  let l' := fun y => (2 * (mol.coulombEnergy y - E)) • u y
  have hEq : l =ᵐ[volume] l' := by
    filter_upwards [he] with y hy
    have hS := congrArg (fun z : ℂ => (2 : ℝ) • z) hy
    simp only [Molecule.shifted, Pi.zero_apply, smul_add, smul_smul, smul_zero] at hS
    rw [show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul] at hS
    change l y = l' y
    exact (eq_of_sub_eq_zero (by simpa only [l', sub_eq_neg_add] using hS)).symm
  exact ⟨h.hasH1Gradient, h.memLp_laplacian.ae_eq hEq, fun η hη =>
    (h.weak η hη).trans (integral_congr_ae (hEq.mono fun y hy => congrArg (fun z : ℂ => η y • z) hy))⟩

end MolecularGround.Fractional.Trimer
