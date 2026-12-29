module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Fractional.Headlines
public import MolecularGround.Fractional.ScreenedFreeFormDuality
public import MolecularGround.Fractional.FockIntegerEnergyInputs
public import MolecularGround.Fractional.FockSupportingLowerBound
public import MolecularGround.Fractional.FockCoulombShift
public import MolecularGround.Fractional.FockSectorConditioning
import all MolecularGround.Fractional.FockAttainmentFromContacts

/-!
# The exposed two- and three-electron sectors of the trimer

The errors in the one-, two- and three-electron expansions are bounded
by a common δ. The high-sector comparison has a uniform positive gap
per electron above the separated atomic baseline.
-/

open MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {mol : Molecule} {D t : ℝ} {g : EquilateralTrimer D}
  {neutral : State mol 3} {ion : State mol 2}

namespace FockEnsemble

lemma trimer_contact (hi : ion.IsNormalized) (hn : neutral.IsNormalized)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (twoContact ion neutral hi hn (1-t) (sub_nonneg.mpr ht')
      (sub_le_self _ ht)).IsTrimerMixture neutral ion t := by
  have step {m : ℕ} (s : State mol m) (hs : s.IsNormalized) :
      (FockVector.ofSectorState s hs).IsSectorState s := by
    constructor
    · rw [FockVector.ofSectorState_wave_same]
      exact fun _ => .rfl
    · intro l hl
      rw [FockVector.ofSectorState_wave_other _ _ (Ne.symm hl)]
      exact fun _ => .rfl
  refine ⟨by simpa [twoContact] using step ion hi,
    by simpa [twoContact] using step neutral hn, fun k => ?_⟩
  simp [twoContact, contactWeight, sub_sub_cancel, Real.toNNReal_of_nonneg ht,
    Real.toNNReal_of_nonneg (sub_nonneg.mpr ht')]
  split_ifs <;> rfl

lemma trimer_density (hi : ion.IsNormalized) (hn : neutral.IsNormalized)
    {ρ₃ ρ₂ : R3 → ℝ} (hd₃ : StateHasDensity neutral ρ₃) (hd₂ : StateHasDensity ion ρ₂)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (twoContact ion neutral hi hn (1-t) (sub_nonneg.mpr ht')
      (sub_le_self _ ht)).HasDensity (fun x => (1-t) * ρ₃ x + t * ρ₂ x) := by
  have ht₁ := sub_nonneg.mpr ht'
  have hρ := (hd₃.1.const_mul (1-t)).add (hd₂.1.const_mul t)
  have he (A : Set R3) (hm : MeasurableSet A) :
      (∫ x in A, (1-t) * ρ₃ x + t * ρ₂ x) =
        (1-t) * neutral.electronsIn A + t * ion.electronsIn A := by
    rw [integral_add (hd₃.1.const_mul _).integrableOn (hd₂.1.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, hd₃.2 A hm, hd₂.2 A hm]
  have h3 (A : Set R3) := mul_nonneg ht₁ (neutral.electronsIn_nonneg A)
  have h2 (A : Set R3) := mul_nonneg ht (ion.electronsIn_nonneg A)
  refine ⟨hρ, ae_nonneg_of_forall_setIntegral_nonneg hρ (fun A hm _ => ?_), fun A hm => ?_⟩
  · exact (add_nonneg (h3 A) (h2 A)).trans_eq (he A hm).symm
  rw [he A hm, ENNReal.ofReal_add (h3 A) (h2 A), ENNReal.ofReal_mul ht₁,
    ENNReal.ofReal_mul ht, add_comm]
  have h := twoContact_observable ion neutral hi hn (1-t) ht₁ (sub_le_self _ ht)
    (fun _ ψ => ENNReal.ofReal (waveParticlesIn ψ A)) (fun _ => by simp [waveParticlesIn])
  rw [sub_sub_cancel] at h
  exact h

lemma trimer_energy (hi : ion.IsNormalized) (hn : neutral.IsNormalized)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (twoContact ion neutral hi hn (1-t) (sub_nonneg.mpr ht')
      (sub_le_self _ ht)).HasEnergy mol (3-t) (t * ion.energy + (1-t) * neutral.energy) := by
  obtain ⟨s,hs⟩ := exists_isCoulombShift mol
  have h2 := sectorShiftedEnergy_eq_of_state (shift := s) ion (fun _ => .rfl)
  have h3 := sectorShiftedEnergy_eq_of_state (shift := s) neutral (fun _ => .rfl)
  rw [show sectorNormSq ion.ψ = 1 from hi, mul_one] at h2
  rw [show sectorNormSq neutral.ψ = 1 from hn, mul_one] at h3
  have h := twoContact_hasEnergy ion neutral hi hn (1-t) (sub_nonneg.mpr ht')
    (sub_le_self _ ht) s hs h2 h3
  rw [sub_sub_cancel, show t * ((2 : ℕ) : ℝ) + (1-t) * ((3 : ℕ) : ℝ) = 3-t by push_cast; ring] at h
  exact h

end FockEnsemble

/-- The signed dissociation estimates needed for the all-count comparison.
The constants δ and c may be chosen for each side length. -/
structure TrimerEnergyBounds (g : EquilateralTrimer D) (neutral : State g.molecule 3)
    (ion : State g.molecule 2) (δ c : ℝ) : Prop where
  error_nonneg : 0 ≤ δ
  error_small : 4 * δ < D⁻¹
  gap : 2 * δ ≤ c
  one : ((-1/2 - 2 * D⁻¹ - δ : ℝ) : EReal) ≤ groundEnergy g.molecule 1
  two : |ion.energy + 1 + 3 * D⁻¹| ≤ δ
  three : |neutral.energy + 3/2 + 3 * D⁻¹| ≤ δ
  large : ∀ n : ℕ, 4 ≤ n →
    ((-(n : ℝ)/2 + c * n : ℝ) : EReal) ≤ groundEnergy g.molecule n

namespace Trimer

def intercept (neutral : State mol 3) (ion : State mol 2) :=
  3 * ion.energy - 2 * neutral.energy

def slope (neutral : State mol 3) (ion : State mol 2) :=
  neutral.energy - ion.energy

def Exposed (neutral : State mol 3) (ion : State mol 2) : Prop :=
  ∀ n : ℕ, n ≠ 2 → n ≠ 3 →
    ((intercept neutral ion + slope neutral ion * n : ℝ) : EReal) < groundEnergy mol n

theorem exposed_of_bounds {δ c : ℝ} {neutral : State g.molecule 3} {ion : State g.molecule 2}
    (h : TrimerEnergyBounds g neutral ion δ c) : Exposed neutral ion := by
  obtain ⟨hd, herr, gap, h1, h2, h3, hn⟩ := h
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2
  obtain ⟨h3l,h3u⟩ := abs_le.mp h3
  intro n hn2 hn3
  unfold intercept slope
  by_cases h0 : n = 0
  · subst n
    rw [groundEnergy_vacuum, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    push_cast
    linarith
  by_cases he : n = 1
  · subst n
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) h1
    push_cast
    linarith
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (hn n (by omega))
  have hb : neutral.energy - ion.energy ≤ -1/2 + c := by linarith
  linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]

lemma Exposed.lower (h : Exposed neutral ion) (hi : ion.IsGround) (hn : neutral.IsGround)
    (n : ℕ) : ((intercept neutral ion + slope neutral ion * n : ℝ) : EReal) ≤ groundEnergy mol n := by
  by_cases h2 : n = 2
  · subst n
    rw [← hi.2, EReal.coe_le_coe_iff]
    unfold intercept slope
    push_cast
    linarith
  by_cases h3 : n = 3
  · subst n
    rw [← hn.2, EReal.coe_le_coe_iff]
    unfold intercept slope
    push_cast
    linarith
  exact (h n h2 h3).le

lemma Exposed.zero_outside (h : Exposed neutral ion) (hi : ion.IsGround) (hn : neutral.IsGround)
    {Γ : FockEnsemble} {N : ℝ}
    (hΓ : Γ.HasEnergy mol N (intercept neutral ion + slope neutral ion * N))
    (n : ℕ) (h2 : n ≠ 2) (h3 : n ≠ 3) : Γ.blockWeight n = 0 := by
  by_contra hb
  obtain ⟨k,hk,hp⟩ := (Γ.blockWeight_ne_zero_iff n).mp hb
  obtain ⟨s,hs,hex⟩ := FockEnsemble.exists_zero_componentExcess hΓ (h.lower hi hn)
  have hz := tsum_eq_zero_iff.mp (tsum_eq_zero_iff.mp hex k) n
  have hm : (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) ≠ 0 :=
    mul_ne_zero (ENNReal.coe_ne_zero.mpr hk) (by simp [hp])
  have he := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hm))
  exact (h n h2 h3).not_ge ((iInf_le _ (⟨s k n,(hs k n hk hp).1⟩ :
    {u : State mol n // u.IsNormalized})).trans (EReal.coe_le_coe_iff.mpr he))

lemma weights_of_support {Γ : FockEnsemble} (hm : Γ.HasMean (3-t))
    (h : ∀ n, n ≠ 2 → n ≠ 3 → Γ.blockWeight n = 0) (n : ℕ) :
    Γ.blockWeight n =
      if n = 2 then ENNReal.ofReal t else if n = 3 then ENNReal.ofReal (1-t) else 0 := by
  have h0 (n : ℕ) (hn : n ∉ ({2,3} : Finset ℕ)) : Γ.blockWeight n = 0 :=
    h n (fun h => hn (by simp [h])) (fun h => hn (by simp [h]))
  have hp := Γ.tsum_blockWeight
  have hv := hm.2
  rw [tsum_eq_sum h0] at hp
  rw [tsum_eq_sum (s := ({2,3} : Finset ℕ)) (fun n hn => by rw [h0 n hn, mul_zero])] at hv
  have hp' : Γ.sectorMass 2 + Γ.sectorMass 3 = 1 := by
    have e := congrArg ENNReal.toReal hp
    simp only [Γ.blockWeight_eq_ofReal_sectorMass, Finset.sum_insert (by decide :
      2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton, ← ENNReal.ofReal_add
      (Γ.sectorMass_nonneg _) (Γ.sectorMass_nonneg _), ENNReal.toReal_ofReal
      (add_nonneg (Γ.sectorMass_nonneg _) (Γ.sectorMass_nonneg _)), ENNReal.toReal_one] at e
    exact e
  have hv' : 2 * Γ.sectorMass 2 + 3 * Γ.sectorMass 3 = 3-t := by
    have e := congrArg ENNReal.toReal hv
    have hne (i : ℕ) : (i : ℝ≥0∞) * Γ.blockWeight i ≠ ∞ := by
      rw [Γ.blockWeight_eq_ofReal_sectorMass]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    rw [Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      ENNReal.toReal_add (hne 2) (hne 3), ENNReal.toReal_ofReal hm.1] at e
    simpa [ENNReal.toReal_mul, Γ.blockWeight_eq_ofReal_sectorMass, ENNReal.toReal_ofReal
      (Γ.sectorMass_nonneg _)] using e
  split_ifs with h2 h3
  · subst n
    rw [Γ.blockWeight_eq_ofReal_sectorMass, show Γ.sectorMass 2 = t by linarith]
  · subst n
    rw [Γ.blockWeight_eq_ofReal_sectorMass, show Γ.sectorMass 3 = 1-t by linarith]
  exact h n h2 h3

lemma Exposed.minimizers (h : Exposed neutral ion) (hi : ion.IsGround) (hn : neutral.IsGround)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (FockEnsemble.twoContact ion neutral hi.1 hn.1 (1-t) (sub_nonneg.mpr ht')
       (sub_le_self _ ht)).IsGround mol (3-t) ∧
    ∀ Γ : FockEnsemble, Γ.IsGround mol (3-t) → ∀ n : ℕ, Γ.blockWeight n =
      if n = 2 then ENNReal.ofReal t else if n = 3 then ENNReal.ofReal (1-t) else 0 := by
  have hE := FockEnsemble.trimer_energy hi.1 hn.1 ht ht'
  rw [show t * ion.energy + (1-t) * neutral.energy =
    intercept neutral ion + slope neutral ion * (3-t) by unfold intercept slope; ring] at hE
  have hl := h.lower hi hn
  refine ⟨⟨_,hE, fun _ _ hf => FockEnsemble.supportingLine_le_energy hf hl⟩, ?_⟩
  rintro Γ ⟨E,hΓ,hmin⟩
  have he := le_antisymm (hmin _ _ hE) (FockEnsemble.supportingLine_le_energy hΓ hl)
  subst E
  exact weights_of_support hΓ.1 (h.zero_outside hi hn hΓ)

end Trimer

/-- The designated pure states give precisely the required countable normal
ensemble, with the ion first. Every minimizer has the same two weights. -/
theorem TrimerEnergyBounds.mixture {δ c : ℝ}
    {neutral : State g.molecule 3} {ion : State g.molecule 2}
    (h : TrimerEnergyBounds g neutral ion δ c)
    (hn : g.IsNeutralMember neutral) (hi : g.IsIonSinglet ion)
    {ρ₃ ρ₂ : R3 → ℝ} (hd₃ : StateHasDensity neutral ρ₃) (hd₂ : StateHasDensity ion ρ₂)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ Γ : FockEnsemble,
      Γ.IsTrimerMixture neutral ion t ∧ Γ.IsGround g.molecule (3-t) ∧
      Γ.HasDensity (fun x => (1-t) * ρ₃ x + t * ρ₂ x) ∧
      (∀ n : ℕ, Γ.blockWeight n = if n = 2 then ENNReal.ofReal t else
        if n = 3 then ENNReal.ofReal (1-t) else 0) ∧
      ∀ Δ : FockEnsemble, Δ.IsGround g.molecule (3-t) → ∀ n, Δ.blockWeight n = Γ.blockWeight n := by
  obtain ⟨hg,hw⟩ := (Trimer.exposed_of_bounds h).minimizers hi.1 hn.1 ht ht'
  refine ⟨_, FockEnsemble.trimer_contact hi.1.1 hn.1.1 ht ht', hg,
    FockEnsemble.trimer_density hi.1.1 hn.1.1 hd₃ hd₂ ht ht', hw _ hg, ?_⟩
  exact fun Δ hΔ n => (hw Δ hΔ n).trans (hw _ hg n).symm

/-- Reduction of the uniform trimer assertion to sector estimates, the
selected physical ground members and their density obstruction. -/
theorem uniform_trimer_of_sector_estimates
    (family : ∃ D₀ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
      ∀ (D : ℝ), D₀ < D → ∀ g : EquilateralTrimer D,
        ∃ (neutral : State g.molecule 3) (ion : State g.molecule 2) (ρ₃ ρ₂ : R3 → ℝ),
          g.IsNeutralMember neutral ∧ g.IsIonSinglet ion ∧
          StateHasDensity neutral ρ₃ ∧ StateHasDensity ion ρ₂ ∧
          (∃ δ c, TrimerEnergyBounds g neutral ion δ c) ∧
          ∀ t : ℝ, 0 < t → t < t₀ →
            ∀ v : R3 → ℝ, Represents (3-t) v (fun x => (1-t) * ρ₃ x + t * ρ₂ x) →
              ¬ InInfinitesimalClass v) :
    UniformTrimerObstruction := by
  refine uniform_trimer_of_class_inclusions ?_ (fun _ h => h.inInfinitesimalClass)
    (fun _ h => h.inInfinitesimalClass)
  obtain ⟨D₀,t₀,ht₀,ht₁,h⟩ := family
  refine ⟨D₀,t₀,ht₀,ht₁,fun D hD g => ?_⟩
  obtain ⟨neutral,ion,ρ₃,ρ₂,hn,hi,hd₃,hd₂,⟨δ,c,hb⟩,hex⟩ := h D hD g
  refine ⟨neutral,ion,ρ₃,ρ₂,hn,hi,hd₃,hd₂,fun t ht hsmall => ?_⟩
  obtain ⟨Γ,hm,hg,hd,hw,_⟩ := hb.mixture hn hi hd₃ hd₂ ht.le (hsmall.trans ht₁).le
  exact ⟨Γ,hm,hg,hd,hw,hex t ht hsmall⟩

end MolecularGround.Fractional
