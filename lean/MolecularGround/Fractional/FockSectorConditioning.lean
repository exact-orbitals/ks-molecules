module

public import MolecularGround.Fractional.FockContactSupport
public import MolecularGround.Fractional.ContactSectorDensity

/-! Conditional masses and regional counts for occupied Fock sectors. -/

open MeasureTheory
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.FockEnsemble

/-- The probability in one sector of one mixture entry. -/
def componentMass (Γ : FockEnsemble) (k n : ℕ) : ℝ :=
  (Γ.weight k : ℝ) * sectorNormSq ((Γ.vector k).wave n)

/-- The finite real mass of a number block. -/
def sectorMass (Γ : FockEnsemble) (n : ℕ) : ℝ :=
  ∑' k, Γ.componentMass k n

theorem componentMass_nonneg (Γ : FockEnsemble) (k n : ℕ) :
    0 ≤ Γ.componentMass k n :=
  mul_nonneg (NNReal.coe_nonneg _) (sectorNormSq_nonneg _)

theorem componentMass_summable (Γ : FockEnsemble) (n : ℕ) :
    Summable (fun k => Γ.componentMass k n) := by
  refine Γ.normalized.summable.of_nonneg_of_le (fun k => Γ.componentMass_nonneg k n) fun k => ?_
  have hnorm : sectorNormSq ((Γ.vector k).wave n) ≤ 1 :=
    le_hasSum (Γ.vector k).normalized n fun j _ => sectorNormSq_nonneg _
  exact mul_le_of_le_one_right (NNReal.coe_nonneg _) hnorm

theorem sectorMass_nonneg (Γ : FockEnsemble) (n : ℕ) : 0 ≤ Γ.sectorMass n :=
  tsum_nonneg fun k => Γ.componentMass_nonneg k n

theorem blockWeight_eq_ofReal_sectorMass (Γ : FockEnsemble) (n : ℕ) :
    Γ.blockWeight n = ENNReal.ofReal (Γ.sectorMass n) := by
  unfold sectorMass blockWeight
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => Γ.componentMass_nonneg k n)
    (Γ.componentMass_summable n)]
  refine tsum_congr fun k => ?_
  rw [componentMass, ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  simp

/-- The number probabilities of the original Fock ensemble sum to one. -/
theorem tsum_blockWeight (Γ : FockEnsemble) : (∑' n, Γ.blockWeight n) = 1 := by
  unfold blockWeight
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have hvec (k : ℕ) : (∑' n, ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n))) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sectorNormSq_nonneg _)
      (Γ.vector k).normalized.summable, (Γ.vector k).normalized.tsum_eq, ENNReal.ofReal_one]
  simp_rw [hvec, mul_one]
  simpa only [ENNReal.ofReal_coe_nnreal, Γ.normalized.tsum_eq, ENNReal.ofReal_one] using
    (ENNReal.ofReal_tsum_of_nonneg (fun k => NNReal.coe_nonneg (Γ.weight k))
      Γ.normalized.summable).symm

theorem sectorMass_pos (Γ : FockEnsemble) {n : ℕ} (hn : Γ.blockWeight n ≠ 0) :
    0 < Γ.sectorMass n := by
  rw [Γ.blockWeight_eq_ofReal_sectorMass, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hn
  exact hn

def waveParticlesIn {n : ℕ} (ψ : Spins n → Config n → ℂ) (A : Set R3) : ℝ :=
  ∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖ψ σ x‖ ^ 2

private theorem waveParticlesIn_eq_zero {n : ℕ} {ψ : Spins n → Config n → ℂ}
    (h : ∀ σ, ψ σ =ᵐ[volume] 0) (A : Set R3) : waveParticlesIn ψ A = 0 := by
  unfold waveParticlesIn
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hzero : (fun x => (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖ψ σ x‖ ^ 2)
      =ᵐ[volume] fun _ => 0 := (h σ).mono fun x hx => by
    change ψ σ x = 0 at hx
    simp [hx]
  rw [integral_congr_ae hzero, integral_zero]

private theorem waveParticlesIn_smul {n : ℕ} (ψ : Spins n → Config n → ℂ) (c : ℝ) (A : Set R3) :
    waveParticlesIn (fun σ x => c • ψ σ x) A = c ^ 2 * waveParticlesIn ψ A := by
  unfold waveParticlesIn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem waveParticlesIn_congr {n : ℕ} {ψ φ : Spins n → Config n → ℂ}
    (h : ∀ σ, ψ σ =ᵐ[volume] φ σ) (A : Set R3) :
    waveParticlesIn ψ A = waveParticlesIn φ A := by
  unfold waveParticlesIn
  exact Finset.sum_congr rfl fun σ _ => integral_congr_ae ((h σ).mono fun _ hx => by dsimp only; rw [hx])

/-- The part of the regional particle count due to number sector `n`. -/
def sectorParticlesIn (Γ : FockEnsemble) (n : ℕ) (A : Set R3) : ℝ≥0∞ :=
  ∑' k, (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal
    (waveParticlesIn ((Γ.vector k).wave n) A)

theorem particlesIn_eq_tsum_sectorParticlesIn (Γ : FockEnsemble) (A : Set R3) :
    Γ.particlesIn A = ∑' n, Γ.sectorParticlesIn n A := by
  unfold particlesIn sectorParticlesIn waveParticlesIn
  simp_rw [← ENNReal.tsum_mul_left]
  exact tsum_comm

/-- A whole-space regional count is the sector mass times its electron count. -/
theorem sectorParticlesIn_univ (Γ : FockEnsemble) (n : ℕ) :
    Γ.sectorParticlesIn n Set.univ = (n : ℝ≥0∞) * Γ.blockWeight n := by
  have hw (ψ : Spins n → Config n → ℂ) :
      waveParticlesIn ψ Set.univ = (n : ℝ) * sectorNormSq ψ := by
    simp only [waveParticlesIn, sectorNormSq, Set.indicator_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, integral_const_mul, Finset.mul_sum]
  unfold sectorParticlesIn blockWeight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hw, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  ac_rfl

/-- The particle count over all of space is the given real mean. -/
theorem particlesIn_univ_of_hasMean {Γ : FockEnsemble} {N : ℝ} (hN : Γ.HasMean N) :
    Γ.particlesIn Set.univ = ENNReal.ofReal N := by
  rw [Γ.particlesIn_eq_tsum_sectorParticlesIn]
  simp_rw [Γ.sectorParticlesIn_univ]
  exact hN.2

theorem sectorParticlesIn_vacuum (Γ : FockEnsemble) (A : Set R3) :
    Γ.sectorParticlesIn 0 A = 0 := by
  simp [sectorParticlesIn, waveParticlesIn]

theorem sectorParticlesIn_eq_zero_of_blockWeight_eq_zero (Γ : FockEnsemble) (n : ℕ) (A : Set R3)
    (hn : Γ.blockWeight n = 0) : Γ.sectorParticlesIn n A = 0 := by
  unfold sectorParticlesIn
  refine tsum_eq_zero_iff.mpr fun k => ?_
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  · have hnorm : sectorNormSq ((Γ.vector k).wave n) = 0 := by
      refine le_antisymm ?_ (sectorNormSq_nonneg _)
      by_contra! hpos
      exact ((Γ.blockWeight_ne_zero_iff n).mpr ⟨k, hk, hpos⟩) hn
    rw [waveParticlesIn_eq_zero (sectorNormSq_zero_ae ((Γ.vector k).memLp n) hnorm), ENNReal.ofReal_zero,
      mul_zero]

private theorem waveParticlesIn_of_normalizedComponent {Γ : FockEnsemble} {mol : Molecule}
    {k n : ℕ} {s : State mol n} (hn : 0 < sectorNormSq ((Γ.vector k).wave n))
    (h : ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ)
    (A : Set R3) :
    waveParticlesIn ((Γ.vector k).wave n) A = sectorNormSq ((Γ.vector k).wave n) * s.electronsIn A := by
  let r := √(sectorNormSq ((Γ.vector k).wave n))
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hae (σ : Spins n) :
      (Γ.vector k).wave n σ =ᵐ[volume] fun x => r • s.ψ σ x := by
    have hw := h σ
    rw [(Γ.vector k).numberComponent_wave_same n hn] at hw
    filter_upwards [hw] with x hx
    change s.ψ σ x = r⁻¹ • (Γ.vector k).wave n σ x at hx
    rw [hx, smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [waveParticlesIn_congr hae, waveParticlesIn_smul, Real.sq_sqrt hn.le]
  rfl

/-- Within an occupied block, the original mixture gives normalized conditional
probabilities. Inactive entries may reuse any one of the occupied states. -/
theorem exists_conditional_sectorMixture {Γ : FockEnsemble} {mol : Molecule} {n : ℕ}
    (hn : Γ.blockWeight n ≠ 0)
    (hG : ∀ k, Γ.weight k ≠ 0 → 0 < sectorNormSq ((Γ.vector k).wave n) →
      ∃ s : State mol n, s.IsGround ∧
        ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector k).numberComponent n).wave n σ) :
    ∃ (s : ℕ → State mol n) (p : ℕ → ℝ),
      (∀ k, (s k).IsGround) ∧ (∀ k, 0 ≤ p k) ∧ HasSum p 1 ∧
      ∀ A : Set R3, Γ.sectorParticlesIn n A =
        Γ.blockWeight n * ∑' k, ENNReal.ofReal (p k * (s k).electronsIn A) := by
  obtain ⟨k, hk, hkn⟩ := (Γ.blockWeight_ne_zero_iff n).mp hn
  obtain ⟨s₀, hs₀, -⟩ := hG k hk hkn
  have hchoose (j : ℕ) : ∃ s : State mol n, s.IsGround ∧
      (Γ.weight j ≠ 0 → 0 < sectorNormSq ((Γ.vector j).wave n) →
        ∀ σ, s.ψ σ =ᵐ[volume] ((Γ.vector j).numberComponent n).wave n σ) := by
    by_cases hj : Γ.weight j ≠ 0 ∧ 0 < sectorNormSq ((Γ.vector j).wave n)
    · obtain ⟨s, hs, hw⟩ := hG j hj.1 hj.2
      exact ⟨s, hs, fun _ _ => hw⟩
    · exact ⟨s₀, hs₀, fun hw hnorm => (hj ⟨hw, hnorm⟩).elim⟩
  choose s hs using hchoose
  let p := fun k => Γ.componentMass k n / Γ.sectorMass n
  have hM := Γ.sectorMass_pos hn
  have hp (k : ℕ) : 0 ≤ p k := div_nonneg (Γ.componentMass_nonneg k n) hM.le
  have hP : HasSum p 1 := by
    have h := (Γ.componentMass_summable n).hasSum.div_const (Γ.sectorMass n)
    rwa [show (∑' k, Γ.componentMass k n) = Γ.sectorMass n from rfl, div_self hM.ne'] at h
  refine ⟨s, p, fun k => (hs k).1, hp, hP, fun A => ?_⟩
  unfold sectorParticlesIn
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hscale : Γ.sectorMass n * p k = Γ.componentMass k n := by
    dsimp only [p]
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  rw [Γ.blockWeight_eq_ofReal_sectorMass, ← ENNReal.ofReal_mul hM.le, ← mul_assoc, hscale,
    componentMass, mul_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  simp only [ENNReal.ofReal_coe_nnreal]
  by_cases hk : Γ.weight k = 0
  · simp [hk]
  by_cases hn : 0 < sectorNormSq ((Γ.vector k).wave n)
  · have hw := waveParticlesIn_of_normalizedComponent hn ((hs k).2 hk hn) A
    rw [hw, ENNReal.ofReal_mul hn.le]
  · have hz : sectorNormSq ((Γ.vector k).wave n) = 0 :=
      le_antisymm (not_lt.mp hn) (sectorNormSq_nonneg _)
    rw [waveParticlesIn_eq_zero (sectorNormSq_zero_ae ((Γ.vector k).memLp n) hz) A]
    simp [hz]

end MolecularGround.Fractional.FockEnsemble
