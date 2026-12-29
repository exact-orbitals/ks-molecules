module

public import MolecularGround.Fractional.FockSectorConditioning
public import MolecularGround.Fractional.FiniteContactDensity

/-!
# Regular density of a Fock ensemble supported on finitely many bound sectors

The support and normalized ground representatives are inputs. The weights,
region identities and real mean are derived from the original ensemble.
-/

open MeasureTheory
open scoped ContDiff ENNReal NNReal

public section

namespace MolecularGround.Fractional.FockEnsemble

private theorem mean_eq_finset_sectorMass {Γ : FockEnsemble} {N : ℝ}
    (hN : Γ.HasMean N) (S : Finset ℕ) (hS : ∀ n ∉ S, Γ.blockWeight n = 0) :
    (∑ n ∈ S, Γ.sectorMass n * (n : ℝ)) = N := by
  have h := hN.2
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [hS n hn])] at h
  have he (n : ℕ) :
      ENNReal.ofReal (Γ.sectorMass n * (n : ℝ)) = (n : ℝ≥0∞) * Γ.blockWeight n := by
    rw [ENNReal.ofReal_mul (Γ.sectorMass_nonneg n), ← Γ.blockWeight_eq_ofReal_sectorMass]
    simp [mul_comm]
  rw [← Finset.sum_congr rfl (fun n _ => he n),
    ← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (Γ.sectorMass_nonneg n) (Nat.cast_nonneg n))] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun n _ => mul_nonneg
    (Γ.sectorMass_nonneg n) (Nat.cast_nonneg n)) hN.1).mp h

private theorem density_ae_eq {Γ : FockEnsemble} {ρ ρ' : R3 → ℝ}
    (hρ : Γ.HasDensity ρ) (hρ' : Γ.HasDensity ρ') : ρ' =ᵐ[volume] ρ := by
  refine hρ'.1.ae_eq_of_forall_setIntegral_eq _ _ hρ.1 fun A hm _ => ?_
  have h := (hρ'.2.2 A hm).symm.trans (hρ.2.2 A hm)
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hρ'.2.1))
    (integral_nonneg_of_ae (ae_restrict_of_ae hρ.2.1))).mp h

/-- Conditional on the actual occupied number sectors being bound and their
positive components having normalized ground representatives, the given
ensemble has a positive regular density of its original real mean. -/
theorem exists_regularContactDensity {Γ : FockEnsemble} {mol : Molecule} {N : ℝ}
    (binding : Binding) (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hN : Γ.HasMean N) (hpos : 0 < N) (hbound : HasBoundSupport Γ mol)
    (hG : ∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
      ∃ s : State mol n, s.IsGround ∧
        ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) :
    ∃ ρ : R3 → ℝ, Γ.HasDensity ρ ∧ PositiveRegularDensity N ρ ∧ LocallyLipschitz ρ ∧
      ContDiffOn ℝ ∞ ρ (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ x) := by
  classical
  let S := hbound.1.toFinset
  have hS (n : ℕ) : n ∈ S ↔ Γ.blockWeight n ≠ 0 := hbound.1.mem_toFinset
  have hsector (n : ℕ) (hn : Γ.blockWeight n ≠ 0) :
      ∃ d : R3 → ℝ, (n = 0 → d = 0) ∧
        (n ≠ 0 → IsRegularDensity mol n d ∧ ∀ x, 0 < d x) ∧
        ∀ A : Set R3, MeasurableSet A → Γ.sectorParticlesIn n A =
          Γ.blockWeight n * ENNReal.ofReal (∫ x in A, d x) := by
    cases n with
    | zero =>
      refine ⟨0, fun _ => rfl, fun h => (h rfl).elim, fun A hm => ?_⟩
      rw [Γ.sectorParticlesIn_vacuum]
      simp
    | succ n =>
      obtain ⟨s, p, hs, hp, hP, hr⟩ :=
        exists_conditional_sectorMixture hn (fun k hk hnorm => hG k (n + 1) hk hnorm)
      obtain ⟨d, hd, hdp, hA⟩ :=
        exists_positiveRegularContactSectorDensity binding small descent formal none
          (hbound.2 n hn) s p hs hp hP
      refine ⟨d, fun h => (Nat.succ_ne_zero n h).elim, fun _ => ⟨hd, hdp⟩, fun A hm => ?_⟩
      rw [hr A, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (hp k) ((s k).electronsIn_nonneg A)) (hA A hm).summable,
        (hA A hm).tsum_eq]
  choose d hd using fun n : S => hsector n ((hS _).mp n.2)
  let w := fun n : S => Γ.sectorMass n
  have hmean : ∑ n : S, w n * (n : ℕ) = N := by
    change (∑ n : S, Γ.sectorMass (n : ℕ) * ((n : ℕ) : ℝ)) = N
    rw [Finset.sum_coe_sort S (fun n => Γ.sectorMass n * (n : ℝ))]
    exact mean_eq_finset_sectorMass hN S (fun n hn => not_not.mp (mt (hS n).mpr hn))
  let ρ := fun x => ∑ n : S, w n * d n x
  obtain ⟨hρ, hLip, hSmooth, hLap⟩ := finiteContactDensity (mol := mol) (fun n : S => (n : ℕ)) d w
    (fun n => Γ.sectorMass_nonneg n) (fun n => (hd n).1) (fun n => (hd n).2.1) hpos hmean
  refine ⟨ρ, ⟨hρ.integrable, ae_of_all _ fun x => (hρ.positive x).le, fun A hm => ?_⟩,
    hρ, hLip, hSmooth, hLap⟩
  rw [Γ.particlesIn_eq_tsum_sectorParticlesIn,
    tsum_eq_sum (s := S) (fun n hn => Γ.sectorParticlesIn_eq_zero_of_blockWeight_eq_zero n A
      (not_not.mp (mt (hS n).mpr hn))),
    ← Finset.sum_coe_sort S (fun n => Γ.sectorParticlesIn n A)]
  have hI (n : S) : Integrable (d n) := by
    by_cases hz : (n : ℕ) = 0
    · rw [(hd n).1 hz]
      exact integrable_zero _ _ _
    · exact ((hd n).2.1 hz).1.integrable
  have hA0 (n : S) : 0 ≤ ∫ x in A, d n x := by
    apply integral_nonneg
    intro x
    by_cases hz : (n : ℕ) = 0
    · simp [(hd n).1 hz]
    · exact ((hd n).2.1 hz).1.nonneg x
  have he (n : S) :
      Γ.sectorParticlesIn n A = ENNReal.ofReal (w n * ∫ x in A, d n x) := by
    rw [(hd n).2.2 A hm, Γ.blockWeight_eq_ofReal_sectorMass, ENNReal.ofReal_mul (Γ.sectorMass_nonneg n)]
  change (∑ n : S, Γ.sectorParticlesIn n A) = ENNReal.ofReal (∫ x in A, ∑ n : S, w n * d n x)
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset S))
    (fun n _ => mul_nonneg (Γ.sectorMass_nonneg n) (hA0 n)),
    integral_finsetSum (Finset.univ : Finset S) (fun n _ => ((hI n).restrict).const_mul (w n))]
  simp_rw [integral_const_mul]
  rfl

/-- The regular representative agrees almost everywhere with any density of
the original Fock ensemble. -/
theorem exists_regularContactDensity_representative {Γ : FockEnsemble} {mol : Molecule}
    {N : ℝ} {ρ : R3 → ℝ}
    (binding : Binding) (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hN : Γ.HasMean N) (hpos : 0 < N) (hbound : HasBoundSupport Γ mol) (hρ : Γ.HasDensity ρ)
    (hG : ∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
      ∃ s : State mol n, s.IsGround ∧
        ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) :
    ∃ ρ' : R3 → ℝ, ρ' =ᵐ[volume] ρ ∧ PositiveRegularDensity N ρ' ∧ LocallyLipschitz ρ' ∧
      ContDiffOn ℝ ∞ ρ' (Set.range mol.position)ᶜ ∧
      ∃ l, IsWeakLaplacian ρ' l ∧ IsLocallyBounded (fun x => l x + 4 * mol.potential x * ρ' x) := by
  obtain ⟨ρ', hρ', h⟩ := exists_regularContactDensity binding small descent formal none hN hpos hbound hG
  exact ⟨ρ', density_ae_eq hρ hρ', h⟩

end MolecularGround.Fractional.FockEnsemble
