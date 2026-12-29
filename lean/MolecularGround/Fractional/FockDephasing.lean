module

public import MolecularGround.Fractional.Fock
public import Mathlib.Data.Nat.Pairing

/-!
# Dephasing by particle number

Split each entry into its normalized nonzero number components. A component
of zero norm has zero weight and may reuse its original normalized vector.
-/

open MeasureTheory
open scoped ENNReal NNReal

public noncomputable section

namespace MolecularGround.Fractional

theorem sectorNormSq_nonneg {n : ℕ} (ψ : Spins n → Config n → ℂ) :
    0 ≤ sectorNormSq ψ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem sectorNormSq_smul {n : ℕ} (ψ : Spins n → Config n → ℂ) (c : ℝ) :
    sectorNormSq (fun σ x => c • ψ σ x) = c ^ 2 * sectorNormSq ψ := by
  unfold sectorNormSq
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul, Finset.mul_sum]

theorem sectorNormSq_zero_ae {n : ℕ} {ψ : Spins n → Config n → ℂ}
    (hm : ∀ σ, MemLp (ψ σ) 2 volume) (h : sectorNormSq ψ = 0) (σ : Spins n) :
    ψ σ =ᵐ[volume] 0 := by
  have hσ : ∫ x, ‖ψ σ x‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    rw [← h]
    exact Finset.single_le_sum (f := fun ς => ∫ x, ‖ψ ς x‖ ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ σ)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((hm σ).integrable_norm_pow two_ne_zero)).1 hσ
  exact hzero.mono fun x hx => by simpa using hx

namespace FockVector

private def oneSectorWave (Ψ : FockVector) (n : ℕ) (c : ℝ) (m : ℕ) : Spins m → Config m → ℂ :=
  if h : n = m then h ▸ (fun σ x => c • Ψ.wave n σ x) else 0

private theorem oneSectorWave_memLp (Ψ : FockVector) (n : ℕ) (c : ℝ) (m : ℕ) (σ : Spins m) :
    MemLp (oneSectorWave Ψ n c m σ) 2 volume := by
  by_cases h : n = m
  · subst m
    rw [oneSectorWave, dite_eq_left rfl]
    exact (Ψ.memLp n σ).const_smul c
  · simp [oneSectorWave, h]

private theorem oneSectorWave_antisymmetric (Ψ : FockVector) (n : ℕ) (c : ℝ) (m : ℕ) :
    IsAntisymmetric (oneSectorWave Ψ n c m) := by
  by_cases h : n = m
  · subst m
    intro π σ
    filter_upwards [Ψ.antisymmetric n π σ] with x hx
    rw [oneSectorWave, dite_eq_left rfl]
    simp only [hx, Complex.real_smul]
    ring
  · intro π σ
    exact ae_of_all _ fun x => by simp [oneSectorWave, h]

private theorem oneSectorWave_normSq (Ψ : FockVector) (n : ℕ) (c : ℝ) (m : ℕ) :
    sectorNormSq (oneSectorWave Ψ n c m) =
      if m = n then c ^ 2 * sectorNormSq (Ψ.wave n) else 0 := by
  by_cases h : m = n
  · subst m
    simpa [oneSectorWave] using sectorNormSq_smul (Ψ.wave n) c
  · simp [oneSectorWave, Ne.symm h, h, sectorNormSq]

/-- Normalize the chosen number component when its norm is positive. -/
def numberComponent (Ψ : FockVector) (n : ℕ) : FockVector := by
  by_cases h : 0 < sectorNormSq (Ψ.wave n)
  · let c := (√(sectorNormSq (Ψ.wave n)))⁻¹
    have hc : c ^ 2 * sectorNormSq (Ψ.wave n) = 1 := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
    refine ⟨oneSectorWave Ψ n c, oneSectorWave_memLp Ψ n c,
      oneSectorWave_antisymmetric Ψ n c, ?_⟩
    exact (hasSum_ite_eq n (1 : ℝ)).congr_fun fun m => by rw [oneSectorWave_normSq, hc]
  · exact Ψ

theorem numberComponent_normSq (Ψ : FockVector) (n m : ℕ) (h : 0 < sectorNormSq (Ψ.wave n)) :
    sectorNormSq ((Ψ.numberComponent n).wave m) = if m = n then 1 else 0 := by
  unfold numberComponent
  simp only [dite_eq_left h, oneSectorWave_normSq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem numberComponent_wave_same (Ψ : FockVector) (n : ℕ) (h : 0 < sectorNormSq (Ψ.wave n)) :
    (Ψ.numberComponent n).wave n = fun σ x => (√(sectorNormSq (Ψ.wave n)))⁻¹ • Ψ.wave n σ x := by
  simp only [numberComponent, dite_eq_left h, oneSectorWave, dite_true]

theorem numberComponent_wave_other (Ψ : FockVector) (n m : ℕ)
    (h : 0 < sectorNormSq (Ψ.wave n)) (hm : n ≠ m) : (Ψ.numberComponent n).wave m = 0 := by
  simp only [numberComponent, dite_eq_left h, oneSectorWave, dite_eq_right hm]

end FockVector

namespace FockEnsemble

private def splitWeight (Γ : FockEnsemble) (k n : ℕ) : ℝ≥0 :=
  Γ.weight k * (sectorNormSq ((Γ.vector k).wave n)).toNNReal

private theorem coe_splitWeight (Γ : FockEnsemble) (k n : ℕ) :
    (splitWeight Γ k n : ℝ) = (Γ.weight k : ℝ) * sectorNormSq ((Γ.vector k).wave n) := by
  simp [splitWeight, Real.toNNReal_of_nonneg, sectorNormSq_nonneg]

private theorem coe_splitWeight_ennreal (Γ : FockEnsemble) (k n : ℕ) :
    (splitWeight Γ k n : ℝ≥0∞) =
      (Γ.weight k : ℝ≥0∞) * ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) := by
  simp [splitWeight, ENNReal.ofReal]

/-- Flatten the ensemble index and the number sector into one countable index. -/
def dephase (Γ : FockEnsemble) : FockEnsemble where
  vector i := (Γ.vector (Nat.pairEquiv.symm i).1).numberComponent (Nat.pairEquiv.symm i).2
  weight i := splitWeight Γ (Nat.pairEquiv.symm i).1 (Nat.pairEquiv.symm i).2
  normalized := by
    let w : ℕ × ℕ → ℝ := fun p => splitWeight Γ p.1 p.2
    have hf (k : ℕ) : HasSum (fun n => w (k, n)) (Γ.weight k : ℝ) := by
      have hh := ((Γ.vector k).normalized.mul_left (Γ.weight k : ℝ))
      rw [mul_one] at hh
      exact hh.congr_fun fun n => coe_splitWeight Γ k n
    have hs : Summable w := by
      refine (summable_prod_of_nonneg (f := w) (fun p => NNReal.coe_nonneg (splitWeight Γ p.1 p.2))).2
        ⟨fun k => (hf k).summable, ?_⟩
      have heq : (fun k => ∑' n, w (k,n)) = fun k => (Γ.weight k : ℝ) := funext fun k => (hf k).tsum_eq
      rw [heq]
      exact Γ.normalized.summable
    have hh := hs.hasSum
    rw [(hh.prod_fiberwise hf).unique Γ.normalized] at hh
    exact Nat.pairEquiv.symm.hasSum_iff.mpr hh

/-- Number probabilities are unchanged by the split. -/
theorem dephase_blockWeight (Γ : FockEnsemble) (m : ℕ) :
    Γ.dephase.blockWeight m = Γ.blockWeight m := by
  unfold blockWeight
  rw [← Nat.pairEquiv.tsum_eq, tsum_prod']
  refine tsum_congr fun k => ?_
  simp only [dephase, Equiv.symm_apply_apply]
  have h (n : ℕ) : (splitWeight Γ k n : ℝ≥0∞) *
      ENNReal.ofReal (sectorNormSq (((Γ.vector k).numberComponent n).wave m)) =
        if n = m then (splitWeight Γ k m : ℝ≥0∞) else 0 := by
    by_cases hn : 0 < sectorNormSq ((Γ.vector k).wave n)
    · rw [FockVector.numberComponent_normSq _ _ _ hn]
      by_cases he : n = m
      · subst n
        simp
      · simp [he, Ne.symm he]
    · have hz : sectorNormSq ((Γ.vector k).wave n) = 0 :=
        le_antisymm (not_lt.mp hn) (sectorNormSq_nonneg _)
      by_cases he : n = m
      · subst n
        simp [splitWeight, hz]
      · simp [splitWeight, hz, he]
  rw [tsum_congr h, tsum_ite_eq, coe_splitWeight_ennreal]

theorem dephase_hasMean_iff (Γ : FockEnsemble) (N : ℝ) : Γ.dephase.HasMean N ↔ Γ.HasMean N := by
  simp only [HasMean, dephase_blockWeight]

/-- Dephasing preserves any extended nonnegative diagonal observable that
is quadratic under positive rescaling and vanishes on almost-everywhere
zero sector waves. This permits infinite observable values. -/
theorem dephase_diagonalObservable (Γ : FockEnsemble)
    (O : (n : ℕ) → (Spins n → Config n → ℂ) → ℝ≥0∞)
    (hz : ∀ n ψ, (∀ σ, ψ σ =ᵐ[volume] 0) → O n ψ = 0)
    (hsmul : ∀ n ψ (c : ℝ), 0 < c →
      O n (fun σ x => c • ψ σ x) = ENNReal.ofReal (c ^ 2) * O n ψ) :
    (∑' i, (Γ.dephase.weight i : ℝ≥0∞) * ∑' m, O m ((Γ.dephase.vector i).wave m)) =
      ∑' k, (Γ.weight k : ℝ≥0∞) * ∑' n, O n ((Γ.vector k).wave n) := by
  rw [← Nat.pairEquiv.tsum_eq, tsum_prod']
  refine tsum_congr fun k => ?_
  simp only [dephase, Equiv.symm_apply_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hn : 0 < sectorNormSq ((Γ.vector k).wave n)
  · have hinner (m : ℕ) : O m (((Γ.vector k).numberComponent n).wave m) =
      if m = n then O n (((Γ.vector k).numberComponent n).wave n) else 0 := by
      by_cases hm : m = n
      · subst m
        simp
      · rw [ite_eq_right hm, FockVector.numberComponent_wave_other _ _ _ hn (Ne.symm hm)]
        exact hz _ _ fun _ => .rfl
    rw [tsum_congr hinner, tsum_ite_eq, FockVector.numberComponent_wave_same _ _ hn,
      hsmul _ _ _ (inv_pos.mpr (Real.sqrt_pos.mpr hn)), coe_splitWeight_ennreal]
    have hm : ENNReal.ofReal (sectorNormSq ((Γ.vector k).wave n)) *
        ENNReal.ofReal (((√(sectorNormSq ((Γ.vector k).wave n)))⁻¹) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul hn.le, inv_pow, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one]
    rw [mul_assoc, ← mul_assoc (ENNReal.ofReal (sectorNormSq _)), hm, one_mul]
  · have hn₀ := le_antisymm (not_lt.mp hn) (sectorNormSq_nonneg ((Γ.vector k).wave n))
    have hz₀ := hz n _ (sectorNormSq_zero_ae ((Γ.vector k).memLp n) hn₀)
    rw [coe_splitWeight_ennreal, hn₀, ENNReal.ofReal_zero, hz₀, mul_zero, zero_mul]

theorem dephase_particlesIn (Γ : FockEnsemble) (A : Set R3) :
    Γ.dephase.particlesIn A = Γ.particlesIn A := by
  unfold particlesIn
  apply Γ.dephase_diagonalObservable (fun n ψ => ENNReal.ofReal
    (∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) * ‖ψ σ x‖ ^ 2))
  · intro n ψ hz
    have h (σ : Spins n) : (∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
        ‖ψ σ x‖ ^ 2) = 0 := by
      calc
        _ = ∫ _ : Config n, (0 : ℝ) := by
          refine integral_congr_ae ((hz σ).mono fun x hx => ?_)
          change ψ σ x = 0 at hx
          simp [hx]
        _ = _ := integral_zero _ _
    simp [h]
  · intro n ψ c hc
    rw [← ENNReal.ofReal_mul (sq_nonneg c)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

theorem dephase_hasDensity_iff (Γ : FockEnsemble) (ρ : R3 → ℝ) :
    Γ.dephase.HasDensity ρ ↔ Γ.HasDensity ρ := by
  simp only [HasDensity, dephase_particlesIn]

end FockEnsemble

end MolecularGround.Fractional
