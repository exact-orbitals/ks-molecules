module
public import MolecularGround.Analysis.MarginalRate
public import MolecularGround.Analysis.LocalizedSpinLift
public import MolecularGround.Analysis.OneElectronConfig
public import MolecularGround.Joins.Descent
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

lemma perm_fin_two_eq (π : Equiv.Perm (Fin 2)) : π=1 ∨ π=Equiv.swap 0 1 := by
  have h0 : π 0=0 ∨ π 0=1 := by omega
  have h1 : π 1=0 ∨ π 1=1 := by omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · exact False.elim (zero_ne_one (π.injective (h0.trans h1.symm)))
  · left
    ext j
    fin_cases j <;> simp [h0,h1]
  · right
    ext j
    fin_cases j <;> simp [h0,h1]
  · exact False.elim (zero_ne_one (π.injective (h0.trans h1.symm)))

lemma spinLift_marginal_mem {w : Config 2 → ℂ} {ε : ℂ}
    (hex : ∀ᵐ x, w (permute (Equiv.swap (0:Fin 2) 1) x) = ε*w x)
    {t : ℝ} (hw : MemLp (fun x => Real.exp (t*‖pos x 0‖) • w x) 2 volume)
    (σ : Spins 2) :
    MemLp (fun x => Real.exp (t*‖pos x 0‖) • spinLift (by omega : (2:ℕ) ≤ 2) w σ x) 2 volume := by
  classical
  by_cases h : ∃ π : Equiv.Perm (Fin 2), σ = distinctSpins (by omega : (2:ℕ) ≤ 2) ∘ π
  · have hπ := perm_fin_two_eq h.choose⁻¹
    simp only [spinLift,dite_eq_left h]
    rcases hπ with hπ|hπ
    · rw [hπ]
      simp only [permute_one]
      exact (hw.const_smul ((Equiv.Perm.sign h.choose : ℤ) : ℝ)).ae_eq
        (ae_of_all _ fun x => smul_comm _ _ _)
    · rw [hπ]
      refine (((hw.const_mul ε).const_smul ((Equiv.Perm.sign h.choose : ℤ) : ℝ))).ae_eq ?_
      filter_upwards [hex] with x hx
      simp only [Pi.smul_apply,hx]
      rw [mul_smul_comm,smul_comm]
  · simp [spinLift,h]

/-- A nonzero localized pair in an exchange sector has marginal rate set by a negative
one-electron level, using the one-removal escape result. -/
theorem pair_level_at_rate (escape : EscapeExists) (ion : IonAtInfinity)
    (complete : NoCompleteEscape) {mol : Molecule} (hmol : 0 < mol.numNuclei) {L : ℝ}
    {w : Config 2 → ℂ} (hw : IsLocalizedSolution mol L w)
    (hNZ : ¬ w =ᵐ[volume] 0) {ε : ℂ}
    (hex : ∀ᵐ x, w (permute (Equiv.swap (0:Fin 2) 1) x) = ε*w x) :
    ∃ D > 0, marginalRate w = ENNReal.ofReal D ∧
      L+1/2*D^2<0 ∧ ∃ u, IsBoundState mol (L+1/2*D^2) u := by
  let Ψ := spinLift (by omega : (2:ℕ) ≤ 2) w
  have hΨ : IsLocalizedEigenvector mol L Ψ := spinLift_localized (by omega) hw hNZ
  obtain ⟨m,q,e,D,C,hEsc⟩ := escape mol 2 L Ψ (by omega) hΨ
  have hcard : m+q=2 := by simpa using Fintype.card_congr e
  have hm := hEsc.leaving_pos
  have hq0 : q ≠ 0 := by
    intro hz
    subst q
    exact complete mol hmol 2 m L D Ψ e C (by omega) hΨ hEsc
  have hq : q=1 := by omega
  subst q
  obtain ⟨v,hv,-⟩ := ion mol 2 m 1 L D Ψ e C hΨ hEsc
  have hneg := hv.energy_neg escape ion (by omega : 1  ≤  (1:ℕ))
  obtain ⟨σ,hσ⟩ := hv.ne_zero
  obtain ⟨u,hu,-⟩ := (hv.solution σ).to_boundState hσ
  refine ⟨D,hEsc.rate_pos,le_antisymm ?_ ?_,hneg,u,hu⟩
  · refine sSup_le fun r hr => ?_
    by_contra! hlt
    have hD : D < r.toReal := by
      have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hr.1).2 hlt
      rwa [ENNReal.toReal_ofReal hEsc.rate_pos.le] at hh
    obtain ⟨τ,hcontra⟩ := hEsc.rate_above r.toReal hD 0
    exact hcontra (spinLift_marginal_mem hex hr.2 τ)
  · apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    have hrfin : r≠⊤ := ne_top_of_lt hr
    have hlt : r.toReal < D := by
      have hh := (ENNReal.toReal_lt_toReal hrfin ENNReal.ofReal_ne_top).2 hr
      rwa [ENNReal.toReal_ofReal hEsc.rate_pos.le] at hh
    have hmem := hEsc.rate_below r.toReal hlt (distinctSpins (by omega : (2:ℕ) ≤ 2))
    change MemLp (fun x => Real.exp (r.toReal*‖x‖) • spinLift _ w (distinctSpins _) x) 2 volume at hmem
    rw [spinLift_selected] at hmem
    have hm' : MemLp (fun x => Real.exp (r.toReal*‖pos x 0‖) • w x) 2 volume := by
      refine hmem.mono ((Real.continuous_exp.comp ((continuous_pos (0:Fin 2)).norm.const_mul r.toReal)).aestronglyMeasurable.smul
        hw.memH1.choose_spec.memLp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      simp only [norm_smul,Real.norm_eq_abs,Real.abs_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (norm_pos_le x 0) ENNReal.toReal_nonneg)) (norm_nonneg _)
    have hR := marginalRate_le_of_mem ENNReal.toReal_nonneg hm'
    rwa [ENNReal.ofReal_toReal hrfin] at hR

end MolecularGround
