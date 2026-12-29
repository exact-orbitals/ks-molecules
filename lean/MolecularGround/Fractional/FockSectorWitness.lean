module

public import MolecularGround.Fractional.FockDephasingEnergy
public import MolecularGround.Analysis.BoundedGradient

/-!
# Sector form witnesses from finite Fock energy

Finite shifted energy puts every positive-weight number component in its
sector form domain. Positive-norm components can then be normalized.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace MolecularGround.Fractional

private theorem sectorNormSq_congr_ae {n : ℕ} {ψ φ : Spins n → Config n → ℂ}
    (h : ∀ σ, ψ σ =ᵐ[volume] φ σ) : sectorNormSq ψ = sectorNormSq φ := by
  unfold sectorNormSq
  exact Finset.sum_congr rfl fun σ _ => integral_congr_ae ((h σ).mono fun _ hx => by
    dsimp only
    rw [hx])

/-- A finite sector trace has a form-domain witness with the specified wave. -/
theorem exists_sectorState_of_shiftedEnergy_ne_top {mol : Molecule} {shift : ℝ} {n : ℕ}
    {ψ : Spins n → Config n → ℂ} (h : sectorShiftedEnergy mol shift ψ ≠ ⊤) :
    ∃ s : State mol n, ∀ σ, s.ψ σ =ᵐ[volume] ψ σ := by
  by_contra hn
  apply h
  unfold sectorShiftedEnergy
  exact iInf_eq_top.2 fun s => (hn ⟨s.1, s.2⟩).elim

/-- The sector energy does not depend on the choice of weak-gradient witness. -/
theorem sectorState_energy_eq_of_wave_ae {mol : Molecule} {n : ℕ} {s t : State mol n}
    (h : ∀ σ, s.ψ σ =ᵐ[volume] t.ψ σ) : s.energy = t.energy := by
  unfold State.energy
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
  filter_upwards [h σ, ae_all_iff.2 ((s.hasH1Gradient σ).gradient_ae_eq (t.hasH1Gradient σ) (h σ))]
    with x hx hg
  simp only [hx, hg]

/-- Any form witness gives the exact shifted energy of its almost-everywhere wave. -/
theorem sectorShiftedEnergy_eq_of_state {mol : Molecule} {shift : ℝ} {n : ℕ}
    {ψ : Spins n → Config n → ℂ} (s : State mol n) (hs : ∀ σ, s.ψ σ =ᵐ[volume] ψ σ) :
    sectorShiftedEnergy mol shift ψ =
      ENNReal.ofReal (s.energy + shift * (n : ℝ) * sectorNormSq ψ) := by
  unfold sectorShiftedEnergy
  let w : {t : State mol n // ∀ σ, t.ψ σ =ᵐ[volume] ψ σ} := ⟨s, hs⟩
  apply le_antisymm
  · exact iInf_le (fun t : {t : State mol n // ∀ σ, t.ψ σ =ᵐ[volume] ψ σ} =>
      ENNReal.ofReal (t.1.energy + shift * (n : ℝ) * sectorNormSq ψ)) w
  · refine le_iInf fun t => ?_
    rw [sectorState_energy_eq_of_wave_ae (fun σ => (hs σ).trans (t.2 σ).symm)]

namespace FockEnsemble

/-- Every positive-weight entry of a finite shifted trace has finite sector
energy, including its zero-norm components. -/
theorem sectorShiftedEnergy_ne_top_of_shiftedEnergy_ne_top {Γ : FockEnsemble}
    {mol : Molecule} {shift : ℝ} (hΓ : Γ.shiftedEnergy mol shift ≠ ⊤)
    {k : ℕ} (hk : Γ.weight k ≠ 0) (n : ℕ) :
    sectorShiftedEnergy mol shift ((Γ.vector k).wave n) ≠ ⊤ := by
  have hentry : (Γ.weight k : ℝ≥0∞) *
      (∑' j, sectorShiftedEnergy mol shift ((Γ.vector k).wave j)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hΓ
    unfold shiftedEnergy
    exact le_tsum (fun i => (Γ.weight i : ℝ≥0∞) *
      ∑' j, sectorShiftedEnergy mol shift ((Γ.vector i).wave j)) k
  have hsectors := ENNReal.lt_top_of_mul_ne_top_right hentry (ENNReal.coe_ne_zero.mpr hk)
  exact ((le_tsum (fun j => sectorShiftedEnergy mol shift ((Γ.vector k).wave j)) n).trans_lt hsectors).ne

/-- A positive component of a finite trace has a normalized sector state with
the wave of its number component. Its shifted energy is the sector trace. -/
theorem exists_normalizedComponent_from_shiftedEnergy {Γ : FockEnsemble} {mol : Molecule}
    {shift : ℝ} (hΓ : Γ.shiftedEnergy mol shift ≠ ⊤) {k n : ℕ}
    (hk : Γ.weight k ≠ 0) (hn : 0 < sectorNormSq ((Γ.vector k).wave n)) :
    ∃ s : State mol n, s.IsNormalized ∧
      (∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) ∧
      sectorShiftedEnergy mol shift ((Γ.vector k).wave n) =
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
          ENNReal.ofReal (s.energy + shift * (n : ℝ)) := by
  let Ψ := Γ.vector k
  let r := sectorNormSq (Ψ.wave n)
  have hn' : 0 < r := hn
  have hc : 0 < (√r)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn')
  have hRaw := sectorShiftedEnergy_ne_top_of_shiftedEnergy_ne_top hΓ hk n
  have hscale :
      sectorShiftedEnergy mol shift ((Ψ.numberComponent n).wave n) =
        ENNReal.ofReal (((√r)⁻¹) ^ 2) * sectorShiftedEnergy mol shift (Ψ.wave n) := by
    rw [Ψ.numberComponent_wave_same n hn]
    exact sectorShiftedEnergy_smul mol shift (Ψ.wave n) hc
  have hfin : sectorShiftedEnergy mol shift ((Ψ.numberComponent n).wave n) ≠ ⊤ := by
    rw [hscale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRaw
  obtain ⟨s, hs⟩ := exists_sectorState_of_shiftedEnergy_ne_top hfin
  have h1 : sectorNormSq ((Ψ.numberComponent n).wave n) = 1 := by
    exact (Ψ.numberComponent_normSq n n hn).trans (ite_eq_left rfl)
  have hnorm : s.IsNormalized := (sectorNormSq_congr_ae hs).trans h1
  refine ⟨s, hnorm, hs, ?_⟩
  rw [sectorShiftedEnergy_eq_of_state s hs, h1, mul_one] at hscale
  change sectorShiftedEnergy mol shift (Ψ.wave n) =
    ENNReal.ofReal r * ENNReal.ofReal (s.energy + shift * (n : ℝ))
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hn'.le, inv_pow, Real.sq_sqrt hn'.le,
    mul_inv_cancel₀ hn'.ne', ENNReal.ofReal_one, one_mul]

/-- The normalized component witness used by the contact-support argument. -/
theorem exists_normalizedComponent_from_hasEnergy {Γ : FockEnsemble} {mol : Molecule}
    {N E : ℝ} (hΓ : Γ.HasEnergy mol N E) {k n : ℕ} (hk : Γ.weight k ≠ 0)
    (hn : 0 < sectorNormSq ((Γ.vector k).wave n)) :
    ∃ s : State mol n, s.IsNormalized ∧
      ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ := by
  obtain ⟨_, shift, _, _, hE⟩ := hΓ
  have hfin : Γ.shiftedEnergy mol shift ≠ ⊤ := hE ▸ ENNReal.ofReal_ne_top
  obtain ⟨s, hnorm, hs, -⟩ := exists_normalizedComponent_from_shiftedEnergy hfin hk hn
  exact ⟨s, hnorm, hs⟩

/-- A single normalized witness family decomposes the entire shifted trace.
Terms with zero weight or norm vanish regardless of their placeholder state. -/
theorem exists_normalizedComponentFamily {Γ : FockEnsemble} {mol : Molecule} {shift : ℝ}
    (hΓ : Γ.shiftedEnergy mol shift ≠ ⊤) :
    ∃ s : ℕ → (n : ℕ) → State mol n,
      (∀ k n, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        (s k n).IsNormalized ∧ ∀ σ,
          (s k n).ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) ∧
      Γ.shiftedEnergy mol shift = ∑' k, ∑' n, (Γ.weight k : ℝ≥0∞) *
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
          ENNReal.ofReal ((s k n).energy + shift * (n : ℝ)) := by
  have hex (k n : ℕ) : ∃ s : State mol n,
      (Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
        s.IsNormalized ∧ ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) ∧
      (Γ.weight k : ℝ≥0∞) * sectorShiftedEnergy mol shift ((Γ.vector k).wave n) =
        (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
          ENNReal.ofReal (s.energy + shift * (n : ℝ)) := by
    let z : State mol n :=
      ⟨0, 0, fun _ => ⟨MemLp.zero', fun _ => MemLp.zero', fun _ _ _ => by simp⟩,
        fun _ _ => ae_of_all _ fun _ => by simp, fun _ => by simp⟩
    by_cases hk : Γ.weight k = 0
    · exact ⟨z, fun hw _ => (hw hk).elim, by simp [hk]⟩
    by_cases hn : 0 < sectorNormSq ((Γ.vector k).wave n)
    · obtain ⟨s, hs, hae, he⟩ := exists_normalizedComponent_from_shiftedEnergy hΓ hk hn
      exact ⟨s, fun _ _ => ⟨hs, hae⟩, by rw [he, mul_assoc]⟩
    · have hz : sectorNormSq ((Γ.vector k).wave n) = 0 :=
        le_antisymm (not_lt.mp hn) (sectorNormSq_nonneg _)
      have hzero := sectorShiftedEnergy_zero_ae mol shift ((Γ.vector k).wave n)
        (sectorNormSq_zero_ae ((Γ.vector k).memLp n) hz)
      exact ⟨z, fun _ h => (hn h).elim, by rw [hzero, hz, ENNReal.ofReal_zero, mul_zero, zero_mul]⟩
  choose s hs using hex
  refine ⟨s, fun k n => (hs k n).1, ?_⟩
  unfold shiftedEnergy
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => tsum_congr fun n => (hs k n).2

end FockEnsemble

end MolecularGround.Fractional
