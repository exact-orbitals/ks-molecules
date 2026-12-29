module

public import MolecularGround.Fractional.FockCoulombShift
public import MolecularGround.Fractional.SlaterKinetic

/-!
# Finite integer-sector energies

Normalized Slater trials provide an upper bound in every sector.
The uniform shift provides the corresponding lower bound.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private def trialCenter {n : ℕ} (i : Fin n) : R3 :=
  PiLp.single 2 (0 : Fin 3) (4 * (i.val : ℝ))

private lemma trialCenter_separated {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 + 1 ≤ dist (trialCenter i) (trialCenter j) := by
  rw [dist_eq_norm, trialCenter, trialCenter, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · have hnat : i.val + 1 ≤ j.val := h
    have hreal : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hnat
    linarith [neg_le_abs (4 * (i.val : ℝ) - 4 * (j.val : ℝ))]
  · have hnat : j.val + 1 ≤ i.val := h
    have hreal : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hnat
    linarith [le_abs_self (4 * (i.val : ℝ) - 4 * (j.val : ℝ))]

private def trialBump {n : ℕ} (i : Fin n) : ContDiffBump (trialCenter i) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def trialBumpMass {n : ℕ} (i : Fin n) : ℝ :=
  ∫ x, (trialBump i x) ^ 2

private lemma trialBumpMass_pos {n : ℕ} (i : Fin n) : 0 < trialBumpMass i := by
  have hvalue : trialBump i (trialCenter i) = 1 :=
    (trialBump i).one_of_mem_closedBall (by simp [trialBump])
  have hc : Continuous (fun x => (trialBump i x) ^ 2) := (trialBump i).continuous.pow 2
  have hs : HasCompactSupport (fun x => (trialBump i x) ^ 2) :=
    (trialBump i).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := trialCenter i) hs
    (fun _ => sq_nonneg _) (by rw [hvalue]; norm_num)

private def trialProfile {n : ℕ} (i : Fin n) (x : R3) : ℝ :=
  (Real.sqrt (trialBumpMass i))⁻¹ * trialBump i x

private lemma integral_trialProfile_sq {n : ℕ} (i : Fin n) :
    (∫ x, trialProfile i x ^ 2) = 1 := by
  simp only [trialProfile, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt (trialBumpMass_pos i).le]
  exact inv_mul_cancel₀ (trialBumpMass_pos i).ne'

private def trialOrbital {n : ℕ} (i : Fin n) (s : Fin 2) (x : R3) : ℂ :=
  if s = 0 then (trialProfile i x : ℂ) else 0

private lemma trialOrbital_isTest {n : ℕ} (i : Fin n) (s : Fin 2) : IsTest (trialOrbital i s) := by
  by_cases hs : s = 0
  · have heq : trialOrbital i s = fun x => (trialProfile i x : ℂ) := by
      funext x
      simp [trialOrbital, hs]
    rw [heq]
    refine ⟨?_, ?_⟩
    · change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ trialProfile i)
      exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (trialBump i).contDiff)
    · simpa only [trialProfile, Function.comp_def] using
        (trialBump i).hasCompactSupport.comp_left
          (g := fun t : ℝ => ((Real.sqrt (trialBumpMass i))⁻¹ * t : ℝ)) (by simp) |>.comp_left
            (g := fun t : ℝ => (t : ℂ)) (by simp)
  · have heq : trialOrbital i s = 0 := by ext x; simp [trialOrbital, hs]
    rw [heq]
    exact ⟨contDiff_const, HasCompactSupport.zero⟩

private lemma trialProfile_eq_zero {n : ℕ} {i : Fin n} {x : R3}
    (hx : x ∉ Metric.ball (trialCenter i) 1) : trialProfile i x = 0 := by
  have hz : trialBump i x = 0 := (trialBump i).zero_of_le_dist (by
    simpa only [trialBump, Metric.mem_ball, not_lt] using hx)
  simp [trialProfile, hz]

private def trialSlater (n : ℕ) : SlaterFamily n where
  orbital := trialOrbital
  memLp i s := (trialOrbital_isTest i s).memLp
  orthonormal i j := by
    rw [Fintype.sum_eq_single (0 : Fin 2)]
    · simp only [trialOrbital, ite_true]
      by_cases hij : i = j
      · subst j
        simp only [ite_true, RCLike.inner_apply, Complex.conj_ofReal, ← pow_two,
          ← Complex.ofReal_pow]
        rw [integral_complex_ofReal, integral_trialProfile_sq, Complex.ofReal_one]
      · rw [ite_eq_right hij, ← integral_zero]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hd := Metric.ball_disjoint_ball (trialCenter_separated hij)
        by_cases hx : x ∈ Metric.ball (trialCenter i) 1
        · have hy : x ∉ Metric.ball (trialCenter j) 1 :=
            fun hy => (Set.disjoint_left.mp hd) hx hy
          simp [trialProfile_eq_zero hy]
        · simp [trialProfile_eq_zero hx]
    · intro s hs
      simp [trialOrbital, hs]

/-- Every number sector has a normalized finite-energy Coulomb trial, including the vacuum. -/
theorem exists_normalizedSectorState (mol : Molecule) (n : ℕ) :
    ∃ s : State mol n, s.IsNormalized := by
  let F := trialSlater n
  let D (a : Fin 3) (i : Fin n) (s : Fin 2) := partialDeriv a (trialOrbital i s)
  have hD (i : Fin n) (s : Fin 2) : HasH1Gradient (F.orbital i s) (fun a => D a i s) :=
    (trialOrbital_isTest i s).hasH1Gradient
  have h := F.h1_wave hD
  exact ⟨⟨F.wave, F.gradient D, h, F.antisymmetric, fun σ => (h σ).integrable_coulomb mol⟩,
    F.normalized⟩

/-- The uniform shift bounds the normalized sector energy infimum from below. -/
theorem coe_neg_coulombShift_mul_le_groundEnergy {mol : Molecule} {shift : ℝ}
    (hshift : IsCoulombShift mol shift) (n : ℕ) :
    ((-(shift * (n : ℝ)) : ℝ) : EReal) ≤ groundEnergy mol n := by
  refine le_iInf fun s => EReal.coe_le_coe_iff.mpr ?_
  have hs := hshift.2 n s.1
  rw [show sectorNormSq s.1.ψ = 1 from s.2, mul_one] at hs
  linarith

/-- The same real-valued function represents the energy in every sector. -/
theorem exists_real_integerGroundEnergies (mol : Molecule) :
    ∃ E : ℕ → ℝ, ∀ n, (E n : EReal) = groundEnergy mol n := by
  obtain ⟨shift, hshift⟩ := exists_isCoulombShift mol
  refine ⟨fun n => (groundEnergy mol n).toReal, fun n => ?_⟩
  obtain ⟨s, hs⟩ := exists_normalizedSectorState mol n
  have hhi : groundEnergy mol n ≤ (s.energy : EReal) :=
    iInf_le (fun t : { t : State mol n // t.IsNormalized } => (t.1.energy : EReal)) ⟨s, hs⟩
  exact EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le (coe_neg_coulombShift_mul_le_groundEnergy hshift n)).ne'

/-- The vacuum sector has exactly zero energy. -/
theorem groundEnergy_vacuum (mol : Molecule) : groundEnergy mol 0 = 0 := by
  have hz (s : State mol 0) : s.energy = 0 := by simp [State.energy, Molecule.coulombEnergy]
  obtain ⟨s, hs⟩ := exists_normalizedSectorState mol 0
  refine le_antisymm ?_ (le_iInf fun t => by simp [hz])
  have hhi : groundEnergy mol 0 ≤ (s.energy : EReal) :=
    iInf_le (fun t : { t : State mol 0 // t.IsNormalized } => (t.1.energy : EReal)) ⟨s, hs⟩
  simpa only [hz, EReal.coe_zero] using hhi

end MolecularGround.Fractional
