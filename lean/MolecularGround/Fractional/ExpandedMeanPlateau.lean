module

public import MolecularGround.Fractional.FockSectorConditioning
public import MolecularGround.Fractional.FockSupportingLowerBound
public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.Proofs.Binding
public import MolecularGround.Proofs.LocalCompactness

/-!
# Fixed means beyond the last strictly bound count

The first count on the constant tail supplies a ground state below the mean.
Mix it with a normalized trial at or above the mean. The constant supporting
line gives the converse, even for ensembles with infinite number support.
-/

open scoped ENNReal

public section

namespace MolecularGround.Fractional

/-- Follow equal predecessors back to a strict drop or the vacuum. -/
private theorem exists_ground_at_earlier_count (mol : Molecule) (m : ℕ) :
    ∃ p ≤ m, ∃ s : State mol p, s.IsNormalized ∧ (s.energy : EReal) = groundEnergy mol m := by
  induction m with
  | zero =>
    obtain ⟨s, hs⟩ := exists_normalizedSectorState mol 0
    refine ⟨0, le_rfl, s, hs, ?_⟩
    rw [groundEnergy_vacuum]
    simp [State.energy, Molecule.coulombEnergy]
  | succ m ih =>
    rcases (groundEnergy_succ_le mol m).lt_or_eq with h | h
    · obtain ⟨s, hs⟩ := (binding localCompactness mol m h).1
      exact ⟨m + 1, le_rfl, s, hs.1, hs.2⟩
    · obtain ⟨p, hp, s, hs, he⟩ := ih
      exact ⟨p, hp.trans (Nat.le_succ m), s, hs, he.trans h.symm⟩

/-- Interpolation preserves the prescribed mean and costs at most the
energy of the upper trial. Its weight can be one. -/
private theorem exists_plateau_mixture {mol : Molecule} {N : ℝ} {p q : ℕ}
    {s : State mol p} {r : State mol q} (hp : (p : ℝ) < N) (hq : N ≤ (q : ℝ))
    (hs : s.IsNormalized) (hr : r.IsNormalized) (he : (s.energy : EReal) = groundEnergy mol q) :
    ∃ (Γ : FockEnsemble) (e : ℝ), Γ.HasEnergy mol N e ∧ e ≤ r.energy := by
  have hd : 0 < (q : ℝ) - p := sub_pos.mpr (hp.trans_le hq)
  let t := (N - p) / ((q : ℝ) - p)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.le) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).2 (sub_le_sub_right hq _)
  have hmean : (1 - t) * p + t * q = N := by
    dsimp [t]
    field_simp [hd.ne']
    ring
  obtain ⟨shift, hshift⟩ := exists_isCoulombShift mol
  have hsp := sectorShiftedEnergy_eq_of_state (shift := shift) s (fun _ => .rfl)
  have hrq := sectorShiftedEnergy_eq_of_state (shift := shift) r (fun _ => .rfl)
  rw [show sectorNormSq s.ψ = 1 from hs, mul_one] at hsp
  rw [show sectorNormSq r.ψ = 1 from hr, mul_one] at hrq
  have hΓ := FockEnsemble.twoContact_hasEnergy s r hs hr t ht₀ ht₁ shift hshift hsp hrq
  rw [hmean] at hΓ
  have htrial : groundEnergy mol q ≤ (r.energy : EReal) :=
    iInf_le (fun u : {u : State mol q // u.IsNormalized} => (u.1.energy : EReal)) ⟨r, hr⟩
  have hle : s.energy ≤ r.energy := EReal.coe_le_coe_iff.1 (he.trans_le htrial)
  refine ⟨_, _, hΓ, ?_⟩
  calc
    _ ≤ (1 - t) * r.energy + t * r.energy :=
      add_le_add (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht₁)) le_rfl
    _ = r.energy := by ring

/-- A number law supported at counts at most `m` has mean at most `m`. -/
private theorem exists_occupied_above {Γ : FockEnsemble} {N : ℝ} {m : ℕ}
    (hΓ : Γ.HasMean N) (hm : (m : ℝ) < N) :
    ∃ n : ℕ, m < n ∧ Γ.blockWeight n ≠ 0 := by
  by_contra h
  have hbound : ENNReal.ofReal N ≤ ENNReal.ofReal (m : ℝ) := by
    rw [← hΓ.2, ENNReal.ofReal_natCast]
    calc
      _ ≤ ∑' n, (m : ℝ≥0∞) * Γ.blockWeight n := by
        refine tsum_le_tsum fun n => ?_
        by_cases hw : Γ.blockWeight n = 0
        · simp [hw]
        have hn : n ≤ m := le_of_not_gt fun hn => h ⟨n, hn, hw⟩
        have hnm : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
          simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hn)
        exact mul_le_mul_of_nonneg_right hnm (by positivity)
      _ = _ := by rw [ENNReal.tsum_mul_left, Γ.tsum_blockWeight, mul_one]
  exact hm.not_ge ((ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m)).1 hbound)

/-- Without a strict drop at or above the mean, the fixed-mean infimum
equals the bottom of the integer energies. It is attained exactly when
some count at or above the mean has a ground state. Every minimizer
occupies such a count at threshold. -/
theorem physical_real_mean_plateau (mol : Molecule) (N : ℝ) (hN : 0 < N)
    (hflat : ¬ ∃ q : ℕ, ⌈N⌉₊ ≤ q ∧ groundEnergy mol q < groundEnergy mol (q - 1)) :
    integerEnergyEnvelope mol N = (⨅ n, groundEnergy mol n) ∧
    (⨅ e : {e : ℝ // ∃ Γ : FockEnsemble, Γ.HasEnergy mol N e}, (e.val : EReal)) =
      integerEnergyEnvelope mol N ∧
    ((∃ Γ : FockEnsemble, Γ.IsGround mol N) ↔
      ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ ∃ r : State mol n, r.IsGround) ∧
    ∀ Γ : FockEnsemble, Γ.IsGround mol N → ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ Γ.blockWeight n ≠ 0 ∧
      groundEnergy mol n = groundEnergy mol (n - 1) ∧ ∃ r : State mol n, r.IsGround := by
  let m := ⌈N⌉₊ - 1
  have hceil : 0 < ⌈N⌉₊ := Nat.ceil_pos.mpr hN
  have hnext : m + 1 = ⌈N⌉₊ := Nat.sub_add_cancel hceil
  have hm : (m : ℝ) < N := Nat.lt_ceil.mp (by omega)
  have htail (n : ℕ) (hn : m ≤ n) : groundEnergy mol n = groundEnergy mol m := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hge : groundEnergy mol n ≤ groundEnergy mol (n + 1) := by
        apply le_of_not_gt
        intro h
        exact hflat ⟨n + 1, by omega, by simpa using h⟩
      exact (le_antisymm (groundEnergy_succ_le mol n) hge).trans ih
  obtain ⟨p, hp, s, hs, he⟩ := exists_ground_at_earlier_count mol m
  have hpN : (p : ℝ) < N := (Nat.cast_le.2 hp).trans_lt hm
  have hhigh (q : ℕ) (hq : ⌈N⌉₊ ≤ q) : (s.energy : EReal) = groundEnergy mol q :=
    he.trans (htail q (by omega)).symm
  have hmin (n : ℕ) : (s.energy : EReal) ≤ groundEnergy mol n := by
    rcases le_total n m with hn | hn
    · exact he.trans_le (groundEnergy_antitone mol hn)
    · exact (he.trans (htail n hn).symm).le
  have hline (n : ℕ) : ((s.energy + 0 * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n := by
    simpa only [zero_mul, add_zero] using hmin n
  have hlower {Γ : FockEnsemble} {e : ℝ} (hΓ : Γ.HasEnergy mol N e) : s.energy ≤ e := by
    simpa only [zero_mul, add_zero] using FockEnsemble.supportingLine_le_energy hΓ hline
  -- A normalized trial at the ceiling rules out any higher lower bound.
  have hgreatest (B : EReal)
      (hB : ∀ (Γ : FockEnsemble) (e : ℝ), Γ.HasEnergy mol N e → B ≤ (e : EReal)) :
      B ≤ (s.energy : EReal) := by
    by_contra! h
    have hq : groundEnergy mol ⌈N⌉₊ < B := by rwa [← hhigh ⌈N⌉₊ le_rfl]
    obtain ⟨⟨r, hr⟩, hlt⟩ := iInf_lt_iff.1 hq
    obtain ⟨Γ, e, hΓ, hle⟩ := exists_plateau_mixture hpN (Nat.le_ceil N) hs hr (hhigh _ le_rfl)
    exact hlt.not_ge ((hB Γ e hΓ).trans (EReal.coe_le_coe_iff.2 hle))
  have henv : integerEnergyEnvelope mol N = (s.energy : EReal) := by
    unfold integerEnergyEnvelope
    apply le_antisymm
    · refine iSup_le fun l => hgreatest _ fun Γ e hΓ => ?_
      exact EReal.coe_le_coe_iff.2 (FockEnsemble.supportingLine_le_energy hΓ l.2)
    · let line : {l : ℝ × ℝ // ∀ n : ℕ,
          ((l.1 + l.2 * (n : ℝ) : ℝ) : EReal) ≤ groundEnergy mol n} := ⟨(s.energy, 0), hline⟩
      calc
        (s.energy : EReal) = ((s.energy + 0 * N : ℝ) : EReal) := by simp
        _ ≤ _ := le_iSup (fun l => ((l.1.1 + l.1.2 * N : ℝ) : EReal)) line
  let value (e : {e : ℝ // ∃ Γ : FockEnsemble, Γ.HasEnergy mol N e}) : EReal := e.val
  have hinf : iInf value = (s.energy : EReal) := by
    apply le_antisymm
    · exact hgreatest _ fun Γ e hΓ => iInf_le value ⟨e, Γ, hΓ⟩
    · refine le_iInf fun e => ?_
      obtain ⟨Γ, hΓ⟩ := e.2
      exact EReal.coe_le_coe_iff.2 (hlower hΓ)
  have hocc (Γ : FockEnsemble) (hΓ : Γ.IsGround mol N) :
      ∃ n : ℕ, ⌈N⌉₊ ≤ n ∧ Γ.blockWeight n ≠ 0 ∧ groundEnergy mol n = groundEnergy mol (n - 1) ∧
        ∃ r : State mol n, r.IsGround := by
    obtain ⟨e, hΓe, hleast⟩ := hΓ
    have hle := hgreatest (e : EReal) fun η f hη => EReal.coe_le_coe_iff.2 (hleast η f hη)
    have heq : e = s.energy := le_antisymm (EReal.coe_le_coe_iff.1 hle) (hlower hΓe)
    obtain ⟨n, hn, hw⟩ := exists_occupied_above hΓe.1 hm
    obtain ⟨k, hk, hkn⟩ := (Γ.blockWeight_ne_zero_iff n).1 hw
    have hat : Γ.HasEnergy mol N (s.energy + 0 * N) := by
      simpa only [heq, zero_mul, add_zero] using hΓe
    obtain ⟨u, hu, hz⟩ := FockEnsemble.exists_zero_componentExcess hat hline
    obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
    have hl (j : ℕ) : s.energy + 0 * (j : ℝ) ≤ E j :=
      EReal.coe_le_coe_iff.1 ((hline j).trans_eq (hE j).symm)
    have hg := Γ.component_ground_of_zero_excess mol E s.energy 0 hE hl u hu hz k n hk hkn
    exact ⟨n, by omega, hw, (htail n hn.le).trans (htail (n - 1) (by omega)).symm, u k n, hg.1⟩
  have hbottom : (s.energy : EReal) = ⨅ n, groundEnergy mol n :=
    le_antisymm (le_iInf hmin) ((iInf_le (groundEnergy mol) m).trans_eq he.symm)
  refine ⟨henv.trans hbottom, hinf.trans henv.symm, ⟨?_, ?_⟩, hocc⟩
  · rintro ⟨Γ, hΓ⟩
    obtain ⟨n, hn, -, -, hr⟩ := hocc Γ hΓ
    exact ⟨n, hn, hr⟩
  · rintro ⟨n, hn, r, hr⟩
    obtain ⟨Γ, e, hΓ, hle⟩ := exists_plateau_mixture hpN (Nat.ceil_le.1 hn) hs hr.1 (hhigh n hn)
    have hrE : r.energy = s.energy := EReal.coe_eq_coe_iff.1 (hr.2.trans (hhigh n hn).symm)
    exact ⟨Γ, e, hΓ, fun _ _ hη => hle.trans (hrE.trans_le (hlower hη))⟩

end MolecularGround.Fractional
