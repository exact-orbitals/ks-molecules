module

public import MolecularGround.Fractional.TrimerIonClusterMoments
public import MolecularGround.Analysis.Cutoffs
import all MolecularGround.Fractional.TrimerIonClusterMoments

/-! The opposite-spin lift transfers any scalar ionic form minimizer
to the actual two-electron equation, with no normalization requirement. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- A scalar form minimizer at the actual ionic energy solves the
unrestricted scalar Coulomb equation. -/
theorem scalarIonicMinimizer_hasH2 {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ} (hf : HasH1Gradient f df)
    (hc : energyForm mol f df = ion.energy * (∫ y, ‖f y‖^2)) :
    ∃ G, IsH2Solution mol ion.energy f G := by
  classical
  let hn : (2 : ℕ) ≤ 2 := le_rfl
  let g := fun σ q y =>
    if h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π then
      ((Equiv.Perm.sign h.choose : ℤ) : ℝ) •
        df ((Equiv.prodCongr h.choose⁻¹ (Equiv.refl (Fin 3))).symm q) (permute h.choose⁻¹ y)
    else 0
  have hH (σ : Spins 2) : HasH1Gradient (spinLift hn f σ) (g σ) := by
    by_cases or : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π
    · have hG := hf.reindex (Equiv.prodCongr or.choose⁻¹ (Equiv.refl (Fin 3))).symm
      change HasH1Gradient (fun x => f (permuteL or.choose⁻¹ x))
        (fun q x => df ((Equiv.prodCongr or.choose⁻¹ (Equiv.refl (Fin 3))).symm q)
          (permuteL or.choose⁻¹ x)) at hG
      simpa only [g, spinLift_orbit_eq f σ or, dite_eq_left or, permuteL_apply] using
        hG.const_smul (((Equiv.Perm.sign or.choose : ℤ) : ℝ))
    · have h0 : HasH1Gradient (fun _ : Config 2 => (0 : ℂ)) (fun _ _ => 0) :=
        ⟨MemLp.zero, fun _ => MemLp.zero, by intro η hη i; simp⟩
      simpa only [g, spinLift_offOrbit_eq f σ or, dite_eq_right or] using h0
  let s : State mol 2 := State.of (spinLift hn f) g hH (spinLift_antisymmetric hn f)
  have hNorm : s.normSq = 2 * ∫ y, ‖f y‖ ^ 2 := by
    change (∑ σ, ∫ y, ‖spinLift hn f σ y‖ ^ 2) = _
    simp only [scalar_spinLift_norm, ← Finset.sum_mul, spinOrbitMass]
  have hq (σ : Spins 2) : energyForm mol (s.ψ σ) (s.grad σ) =
      (if σ 0 = σ 1 then 0 else 1) * energyForm mol f df := by
    by_cases or : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins hn ∘ π
    · rw [ite_eq_right ((spinOrbit2 σ).mp or), one_mul]
      have hS : (((Equiv.Perm.sign or.choose : ℤ) : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, spinOrbitCoeff, one_pow]
      simpa only [s, State.of, g, spinLift_orbit_eq f σ or, dite_eq_left or, hS, one_mul] using
        scalar_orbitEnergy mol or.choose⁻¹ (((Equiv.Perm.sign or.choose : ℤ) : ℝ)) f df
    · rw [ite_eq_left (not_ne_iff.mp (mt (spinOrbit2 σ).mpr or)), zero_mul]
      simp [s, State.of, g, spinLift_offOrbit_eq f σ or, or, energyForm]
  have hEnergy : s.energy = 2 * energyForm mol f df := by
    rw [s.energy_eq]
    simp only [hq, ← Finset.sum_mul, spinOrbitMass]
  have hs : s.excess ion.energy = 0 := by
    rw [State.excess, hEnergy, hNorm,hc]
    ring
  let σ := distinctSpins hn
  have hC : s.ψ σ = f := spinLift_selected hn f
  have hEq : IsH2Solution mol ion.energy (s.ψ σ) (s.grad σ) :=
    (s.hasH1Gradient σ).hasH2Laplacian_of_equation
      (fun _ hη => s.equation hi.2.le hs σ hη)
  rw [hC] at hEq
  exact ⟨_,hEq⟩

/-- Hardy multiplication of a test that is one near the given compact
set proves local integrability of the full configuration Coulomb energy. -/
theorem coulombEnergy_locallyIntegrable (mol : Molecule) (n : ℕ) :
    LocallyIntegrable (mol.coulombEnergy (n := n)) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  obtain ⟨χ,hχ,-,-,U,_,hKU,hOne⟩ := exists_cutoff_eq_one isOpen_univ hK (subset_univ _)
  have hh := ((hχ.hasH1Gradient).memLp_coulombEnergy_smul (mol := mol)).locallyIntegrable
    (by norm_num)
  refine (hh.integrableOn_isCompact hK).congr_fun (fun x hx => ?_) hK.measurableSet
  change mol.coulombEnergy x • χ x = mol.coulombEnergy x
  rw [hOne x (hKU hx),smul_eq_mul,mul_one]

end MolecularGround.Fractional.ReciprocalCrossing
