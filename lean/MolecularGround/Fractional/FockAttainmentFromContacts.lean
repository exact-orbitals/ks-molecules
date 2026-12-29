module

public import MolecularGround.Fractional.FockDephasingEnergy
public import MolecularGround.Fractional.FockContactLine

/-!
# A two-contact Fock ensemble

Normalized Coulomb sector states give single-sector Fock vectors. Their
two-point mixture realizes the interpolation weights of a supporting secant.
-/

open MeasureTheory
open scoped ENNReal NNReal

public noncomputable section

namespace MolecularGround.Fractional

namespace FockVector

private def sectorStateWave {mol : Molecule} {n : ℕ} (s : State mol n) (m : ℕ) :
    Spins m → Config m → ℂ :=
  if h : n = m then h ▸ s.ψ else 0

private theorem sectorStateWave_norm {mol : Molecule} {n : ℕ}
    (s : State mol n) (hs : s.IsNormalized) (m : ℕ) :
    sectorNormSq (sectorStateWave s m) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst m
    have hh : sectorNormSq s.ψ = 1 := hs
    simpa [sectorStateWave] using hh
  · simp [sectorStateWave, h, Ne.symm h, sectorNormSq]

/-- Embed a normalized Coulomb state in its number sector, including vacuum. -/
def ofSectorState {mol : Molecule} {n : ℕ} (s : State mol n) (hs : s.IsNormalized) :
    FockVector where
  wave := sectorStateWave s
  memLp m σ := by
    by_cases h : n = m
    · subst m
      simpa [sectorStateWave] using (s.hasH1Gradient σ).memLp
    · simp [sectorStateWave, h]
  antisymmetric m := by
    by_cases h : n = m
    · subst m
      simpa [sectorStateWave] using s.antisymmetric
    · intro π σ
      exact ae_of_all _ fun _ => by simp [sectorStateWave, h]
  normalized := (hasSum_ite_eq n (1 : ℝ)).congr_fun (sectorStateWave_norm s hs)

theorem ofSectorState_wave_same {mol : Molecule} {n : ℕ} (s : State mol n)
    (hs : s.IsNormalized) : (ofSectorState s hs).wave n = s.ψ := by
  simp [ofSectorState, sectorStateWave]

theorem ofSectorState_wave_other {mol : Molecule} {n m : ℕ} (s : State mol n)
    (hs : s.IsNormalized) (hm : n ≠ m) : (ofSectorState s hs).wave m = 0 := by
  simp [ofSectorState, sectorStateWave, hm]

theorem tsum_sectorObservable_ofSectorState {mol : Molecule} {n : ℕ} (s : State mol n)
    (hs : s.IsNormalized) (O : (m : ℕ) → (Spins m → Config m → ℂ) → ℝ≥0∞)
    (hz : ∀ m, O m 0 = 0) : (∑' m, O m ((ofSectorState s hs).wave m)) = O n s.ψ := by
  rw [tsum_eq_single n]
  · rw [ofSectorState_wave_same]
  · intro m hm
    rw [ofSectorState_wave_other s hs (Ne.symm hm), hz]

end FockVector

namespace FockEnsemble

private def contactWeight (t : ℝ) (k : ℕ) : ℝ≥0 :=
  if k = 0 then (1 - t).toNNReal else if k = 1 then t.toNNReal else 0

/-- A probability mixture of two normalized sector states with weights
`1-t` and `t`. -/
def twoContact {mol : Molecule} {p q : ℕ} (s : State mol p) (r : State mol q)
    (hs : s.IsNormalized) (hr : r.IsNormalized) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    FockEnsemble where
  vector k := if k = 0 then FockVector.ofSectorState s hs else FockVector.ofSectorState r hr
  weight := contactWeight t
  normalized := by
    have h := (hasSum_ite_eq (0 : ℕ) (1 - t)).add (hasSum_ite_eq (1 : ℕ) t)
    rw [sub_add_cancel] at h
    refine h.congr_fun fun k => ?_
    by_cases h₀ : k = 0
    · subst k
      simp [contactWeight, Real.toNNReal_of_nonneg (sub_nonneg.mpr ht₁)]
    · by_cases h₁ : k = 1 <;> simp [contactWeight, h₀, h₁, Real.toNNReal_of_nonneg ht₀]

variable {mol : Molecule} {p q : ℕ} (s : State mol p) (r : State mol q)
  (hs : s.IsNormalized) (hr : r.IsNormalized) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)

/-- An extended nonnegative sector observable gives the two-point average. -/
theorem twoContact_observable
    (O : (m : ℕ) → (Spins m → Config m → ℂ) → ℝ≥0∞) (hz : ∀ m, O m 0 = 0) :
    (∑' k, ((twoContact s r hs hr t ht₀ ht₁).weight k : ℝ≥0∞) *
      ∑' m, O m (((twoContact s r hs hr t ht₀ ht₁).vector k).wave m)) =
      ENNReal.ofReal (1 - t) * O p s.ψ + ENNReal.ofReal t * O q r.ψ := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [twoContact, contactWeight, FockVector.tsum_sectorObservable_ofSectorState, hz, ENNReal.ofReal]
  · intro k hk
    have h₀ : k ≠ 0 := fun h => hk (by simp [h])
    have h₁ : k ≠ 1 := fun h => hk (by simp [h])
    simp [twoContact, contactWeight, h₀, h₁]

private theorem blockMean_eq_sectorObservable (Γ : FockEnsemble) :
    (∑' m : ℕ, (m : ℝ≥0∞) * Γ.blockWeight m) =
      ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' m : ℕ,
        (m : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave m)) := by
  unfold blockWeight
  calc
    _ = ∑' m : ℕ, ∑' k : ℕ, (m : ℝ≥0∞) * ((Γ.weight k : ℝ≥0∞) *
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave m))) := by
      simp only [ENNReal.tsum_mul_left]
    _ = ∑' k : ℕ, ∑' m : ℕ, (m : ℝ≥0∞) * ((Γ.weight k : ℝ≥0∞) *
        ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave m))) := tsum_comm
    _ = _ := by simp only [← ENNReal.tsum_mul_left, mul_left_comm]

/-- The mixture has exactly the interpolated real particle number. -/
theorem twoContact_hasMean :
    (twoContact s r hs hr t ht₀ ht₁).HasMean ((1 - t) * p + t * q) := by
  refine ⟨by positivity, ?_⟩
  rw [blockMean_eq_sectorObservable]
  let O (n : ℕ) (ψ : Spins n → Config n → ℂ) : ℝ≥0∞ :=
    (n : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ψ)
  have hz (n : ℕ) : O n 0 = 0 := by simp [O, sectorNormSq]
  rw [twoContact_observable s r hs hr t ht₀ ht₁ O hz]
  have hp : sectorNormSq s.ψ = 1 := hs
  have hq : sectorNormSq r.ψ = 1 := hr
  simp only [O, hp, hq, ENNReal.ofReal_one, mul_one]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sub_nonneg.mpr ht₁), ENNReal.ofReal_mul ht₀]
  simp

/-- The weighted average gives the finite Coulomb form trace when a valid
shift and the two exact sector values are supplied. -/
theorem twoContact_hasEnergy (shift : ℝ) (hshift : IsCoulombShift mol shift)
    (hsp : sectorShiftedEnergy mol shift s.ψ = ENNReal.ofReal (s.energy + shift * p))
    (hsq : sectorShiftedEnergy mol shift r.ψ = ENNReal.ofReal (r.energy + shift * q)) :
    (twoContact s r hs hr t ht₀ ht₁).HasEnergy mol ((1 - t) * p + t * q)
      ((1 - t) * s.energy + t * r.energy) := by
  let M : ℝ := (1 - t) * p + t * q
  let E := (1 - t) * s.energy + t * r.energy
  have hp : 0 ≤ s.energy + shift * p := by
    simpa only [show sectorNormSq s.ψ = 1 from hs, mul_one] using hshift.2 p s
  have hq : 0 ≤ r.energy + shift * q := by
    simpa only [show sectorNormSq r.ψ = 1 from hr, mul_one] using hshift.2 q r
  have he : E + shift * M = (1 - t) * (s.energy + shift * p) + t * (r.energy + shift * q) := by
    dsimp [E, M]
    ring
  refine ⟨twoContact_hasMean s r hs hr t ht₀ ht₁, shift, hshift, ?_, ?_⟩
  · change 0 ≤ E + shift * M
    rw [he]
    positivity
  · change (twoContact s r hs hr t ht₀ ht₁).shiftedEnergy mol shift = ENNReal.ofReal (E + shift * M)
    have hsumOF : ENNReal.ofReal ((1 - t) * (s.energy + shift * p) + t * (r.energy + shift * q)) =
        ENNReal.ofReal ((1 - t) * (s.energy + shift * p)) +
          ENNReal.ofReal (t * (r.energy + shift * q)) :=
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht₁) hp) (mul_nonneg ht₀ hq)
    unfold shiftedEnergy
    rw [twoContact_observable s r hs hr t ht₀ ht₁ (fun _ ψ => sectorShiftedEnergy mol shift ψ)
      (fun n => sectorShiftedEnergy_zero_ae mol shift (0 : Spins n → Config n → ℂ) (fun _ => .rfl)),
      hsp, hsq, he, hsumOF,
      ENNReal.ofReal_mul (sub_nonneg.mpr ht₁), ENNReal.ofReal_mul ht₀]

end FockEnsemble

/-- Two normalized sector ground states at certified contacts give an
actual normal Fock ensemble whose finite energy realizes the envelope. -/
theorem IsSupportingSecant.exists_fock_at_envelope {mol : Molecule} {E : ℕ → ℝ}
    {N a b : ℝ} {p q : ℕ} (h : IsSupportingSecant E N p q a b)
    (hE : ∀ n : ℕ, (E n : EReal) = groundEnergy mol n)
    {s : State mol p} {r : State mol q} (hs : s.IsGround) (hr : r.IsGround)
    (shift : ℝ) (hshift : IsCoulombShift mol shift)
    (hsp : sectorShiftedEnergy mol shift s.ψ = ENNReal.ofReal (s.energy + shift * p))
    (hsq : sectorShiftedEnergy mol shift r.ψ = ENNReal.ofReal (r.energy + shift * q)) :
    ∃ Γ : FockEnsemble, Γ.HasEnergy mol N (a + b * N) ∧
      ((a + b * N : ℝ) : EReal) = integerEnergyEnvelope mol N := by
  obtain ⟨t, ht₀, ht₁, hmean, henergy⟩ := h.exists_weights
  have hsp' : s.energy = E p := EReal.coe_eq_coe_iff.1 (hs.2.trans (hE p).symm)
  have hsq' : r.energy = E q := EReal.coe_eq_coe_iff.1 (hr.2.trans (hE q).symm)
  have heq : (1 - t) * s.energy + t * r.energy = a + b * N := by rw [hsp', hsq', henergy]
  have hΓ := FockEnsemble.twoContact_hasEnergy s r hs.1 hr.1 t ht₀.le ht₁ shift hshift hsp hsq
  rw [hmean, heq] at hΓ
  exact ⟨_, hΓ, (h.integerEnergyEnvelope_eq hE).symm⟩

end MolecularGround.Fractional
