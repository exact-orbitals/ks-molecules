module

public import MolecularGround.Fractional.DensityDescentFromEscape
public import MolecularGround.Analysis.PairLevelAtRate

/-! The two-electron rate argument with complete escape excluded only at a
zero of the pair. -/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace MolecularGround.Fractional

/-- The full-escape exclusion needed for a localized pair whose wave vanishes
at the origin. -/
def NoCompleteEscapeAtPairZero : Prop :=
  ∀ (mol : Molecule), 0 < mol.numNuclei → ∀ (m : ℕ) (E D : ℝ)
    (Ψ : Spins 2 → Config 2 → ℂ) (e : Division 2 m 0) (C : Set (Config m)),
    IsLocalizedEigenvector mol E Ψ → VanishesAt 0 Ψ → ¬ IsEscape Ψ e D C

theorem noCompleteEscapeAtPairZero_of_noCompleteEscape (h : NoCompleteEscape) :
    NoCompleteEscapeAtPairZero := by
  intro mol hmol m E D Ψ e C hw _ he
  exact h mol hmol 2 m E D Ψ e C le_rfl hw he

/-- The spin lift of a vanishing exchange-sector pair also vanishes. -/
theorem spinLift_pair_vanishes {w : Config 2 → ℂ} {ε : ℂ} (hε : ‖ε‖ = 1)
    (hex : ∀ᵐ x, w (permute (Equiv.swap (0 : Fin 2) 1) x) = ε * w x)
    (hz : ∀ j, VanishesWhen j 0 w) : VanishesAt 0 (spinLift le_rfl w) := by
  intro σ j
  classical
  by_cases hσ : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins le_rfl ∘ π
  · have hsign : ‖((Equiv.Perm.sign hσ.choose : ℤ) : ℝ)‖ = 1 := by
      rw [Real.norm_eq_abs, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
    have hs : ∀ᵐ x ∂volume, ‖spinLift le_rfl w σ x‖ = ‖w x‖ := by
      filter_upwards [hex] with x hx
      rw [spinLift, dite_eq_left hσ, norm_smul, hsign, one_mul]
      rcases perm_fin_two_eq hσ.choose⁻¹ with hp | hp
      · rw [hp, permute_one]
      · rw [hp, hx, norm_mul, hε, one_mul]
    have hi (r : ℝ) :
        (∫ x in {x | dist (pos x j) 0 < r}, ‖spinLift le_rfl w σ x‖ ^ 2) =
          ∫ x in {x | dist (pos x j) 0 < r}, ‖w x‖ ^ 2 :=
      setIntegral_congr_ae ((isOpen_lt ((continuous_pos j).dist continuous_const)
        continuous_const).measurableSet) (hs.mono fun _ hx _ => congrArg (· ^ 2) hx)
    simpa only [VanishesWhen, hi] using hz j
  · have hzero : spinLift le_rfl w σ = 0 := by funext x; simp [spinLift, hσ]
    simp [VanishesWhen, hzero]

/-- A nonzero localized pair with a zero has its marginal rate at a negative
one-electron level under the restricted complete-escape exclusion. -/
theorem pair_level_at_rate_of_pairZero (complete : NoCompleteEscapeAtPairZero)
    {mol : Molecule} (hmol : 0 < mol.numNuclei) {L : ℝ}
    {w : Config 2 → ℂ} (hw : IsLocalizedSolution mol L w) (hNZ : ¬ w =ᵐ[volume] 0)
    {ε : ℂ} (hε : ‖ε‖ = 1)
    (hex : ∀ᵐ x, w (permute (Equiv.swap (0 : Fin 2) 1) x) = ε * w x)
    (hz : ∀ j, VanishesWhen j 0 w) :
    ∃ D > 0, marginalRate w = ENNReal.ofReal D ∧
      L + 1 / 2 * D ^ 2 < 0 ∧ ∃ u, IsBoundState mol (L + 1 / 2 * D ^ 2) u := by
  let Ψ := spinLift le_rfl w
  have hΨ : IsLocalizedEigenvector mol L Ψ := spinLift_localized le_rfl hw hNZ
  obtain ⟨m, q, e, D, C, he⟩ := escapeExists weightedIdentity mol 2 L Ψ (by omega) hΨ
  have hcard : m + q = 2 := by simpa using Fintype.card_congr e
  have hm := he.leaving_pos
  have hq0 : q ≠ 0 := by
    intro hq
    subst q
    exact complete mol hmol m L D Ψ e C hΨ (spinLift_pair_vanishes hε hex hz) he
  have hq : q = 1 := by omega
  subst q
  obtain ⟨v, hv, -⟩ := ionAtInfinity_for_descent mol 2 m 1 L D Ψ e C hΨ he
  have hneg := (positiveRemainder_iff_ionEnergy_negative hΨ he).1 Nat.one_pos
  obtain ⟨σ, hσ⟩ := hv.ne_zero
  obtain ⟨u, hu, -⟩ := (hv.solution σ).to_boundState hσ
  refine ⟨D, he.rate_pos, le_antisymm ?_ ?_, hneg, u, hu⟩
  · refine sSup_le fun r hr => ?_
    by_contra! hlt
    have hD : D < r.toReal := by
      have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hr.1).2 hlt
      rwa [ENNReal.toReal_ofReal he.rate_pos.le] at hh
    obtain ⟨τ, hcontra⟩ := he.rate_above r.toReal hD 0
    exact hcontra (spinLift_marginal_mem hex hr.2 τ)
  · apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    have hrfin := ne_top_of_lt hr
    have hlt : r.toReal < D := by
      have hh := (ENNReal.toReal_lt_toReal hrfin ENNReal.ofReal_ne_top).2 hr
      rwa [ENNReal.toReal_ofReal he.rate_pos.le] at hh
    have hmem := he.rate_below r.toReal hlt (distinctSpins le_rfl)
    change MemLp (fun x => Real.exp (r.toReal * ‖x‖) • spinLift _ w (distinctSpins _) x)
      2 volume at hmem
    rw [spinLift_selected] at hmem
    have hm' : MemLp (fun x => Real.exp (r.toReal * ‖pos x 0‖) • w x) 2 volume := by
      refine hmem.mono ((Real.continuous_exp.comp ((continuous_pos (0 : Fin 2)).norm.const_mul
        r.toReal)).aestronglyMeasurable.smul hw.memH1.choose_spec.memLp.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (norm_pos_le x 0) ENNReal.toReal_nonneg)) (norm_nonneg _)
    have hR := marginalRate_le_of_mem ENNReal.toReal_nonneg hm'
    rwa [ENNReal.ofReal_toReal hrfin] at hR

end MolecularGround.Fractional
