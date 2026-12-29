module

public import MolecularGround.Fractional.GroundTransfer
public import MolecularGround.Fractional.FockIntegerEnergyInputs

/-!
# Sublinear integer-sector energies

The energy per particle vanishes once each positive slope has a uniform
lower intercept. A finite-rank one-body form lower bound gives such an
intercept by the occupation cap.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

public section

namespace MolecularGround.Fractional

/-- Arbitrarily small linear lower bounds and the upper bound zero imply
vanishing energy per particle. -/
theorem energy_ratio_tendsto_zero {E : ℕ → ℝ}
    (hupper : ∀ n, E n ≤ 0)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, -(ε * n) - C ≤ E n) :
    Tendsto (fun n : ℕ => E n / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨C, hC⟩ := hlower (δ / 2) (by positivity)
  have hc : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  obtain ⟨M, hM⟩ := (hc.eventually (Iio_mem_nhds (show 0 < δ / 2 by positivity))).exists_forall_of_atTop
  refine ⟨max M 1, fun n hn => ?_⟩
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : E n / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hupper n) hn₀.le
  have hlo := div_le_div_of_nonneg_right (hC n) hn₀.le
  have he : (-(δ / 2 * (n : ℝ)) - C) / (n : ℝ) = -(δ / 2) - C / (n : ℝ) := by
    rw [sub_div, neg_div, mul_div_cancel_right₀ _ hn₀.ne']
  rw [he] at hlo
  rw [Real.dist_eq, sub_zero, abs_of_nonpos hu]
  linarith [hM n ((le_max_left _ _).trans hn)]

/-- The finite-rank one-body lower bound contracts against a capped complex
matrix by Bessel's inequality. No finite kinetic trace is assumed. -/
theorem DensityMatrix.energy_ge_finite_rank_lower {N U δ : ℝ} (Y : DensityMatrix ℂ N)
    {v : R3 → ℝ} {ι : Type*} (F : Finset ι) (c : ι → ℝ) (g : ι → R3 → ℂ)
    (hc : ∀ i ∈ F, 0 ≤ c i)
    (hg : ∀ i ∈ F, MemLp (g i) 2 volume)
    (hgn : ∀ i ∈ F, (∫ x, ‖g i x‖ ^ 2) ≤ 1)
    (hform : ∀ f : R3 → ℂ, ∀ u : ℝ, MemLp f 2 volume → HasClosedFormValue v f u →
      -(δ * (∫ x, ‖f x‖ ^ 2)) -
        ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤ u)
    (hY : Y.HasEnergy v U) :
    -(δ * N) - 2 * ∑ i ∈ F, c i ≤ U := by
  obtain ⟨e, he, hE⟩ := hY
  let A (j : ℕ) (i : ι) : ℝ := Y.occupation j *
    ‖∫ x, inner ℂ (Y.orbital j x) (g i x)‖ ^ 2
  have hterm (j : ℕ) :
      -(δ * Y.occupation j) - ∑ i ∈ F, c i * A j i ≤ Y.occupation j * e j := by
    by_cases hj : Y.occupation j = 0
    · simp [A, hj]
    · have h := hform (Y.orbital j) (e j) (Y.memLp j hj) (he j hj)
      rw [Y.integral_norm_sq_orbital hj, mul_one] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Y.occupation_nonneg j))
      apply le_of_eq
      rw [mul_sub, Finset.mul_sum]
      have hm : (∑ i ∈ F, c i * A j i) =
          ∑ i ∈ F, Y.occupation j * (c i * ‖∫ x, inner ℂ (Y.orbital j x) (g i x)‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [A]; ring
      rw [hm]
      ring
  have htrace : Tendsto (fun S : Finset ℕ => ∑ j ∈ S, Y.occupation j) atTop (𝓝 N) := Y.trace
  have hlim := ((htrace.const_mul δ).neg.sub_const (2 * ∑ i ∈ F, c i))
  refine le_of_tendsto_of_tendsto' hlim hE fun S => ?_
  have hB (i : ι) (hi : i ∈ F) : ∑ j ∈ S, A j i ≤ 2 :=
    (Y.sum_norm_integral_inner_sq_le (hg i hi) S).trans (by linarith [hgn i hi])
  have hcost : ∑ i ∈ F, c i * (∑ j ∈ S, A j i) ≤ 2 * ∑ i ∈ F, c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      simpa only [mul_comm 2 (c i)] using mul_le_mul_of_nonneg_left (hB i hi) (hc i hi)
  calc
    _ ≤ -(δ * ∑ j ∈ S, Y.occupation j) - ∑ i ∈ F, c i * (∑ j ∈ S, A j i) := by
      exact sub_le_sub_left hcost _
    _ = ∑ j ∈ S, (-(δ * Y.occupation j) - ∑ i ∈ F, c i * A j i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      congr 1
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j

/-- A finite-rank lower bound on the smooth core passes to every finite
closed-form value by `L²` convergence of the finitely many overlaps. -/
theorem finite_rank_lower_of_core {δ : ℝ} {v : R3 → ℝ} {ι : Type*}
    (F : Finset ι) (c : ι → ℝ) (g : ι → R3 → ℂ) (hg : ∀ i ∈ F, MemLp (g i) 2 volume)
    (hcore : ∀ f : R3 → ℂ, IsTest f → -(δ * (∫ x, ‖f x‖ ^ 2)) -
      ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤ potentialForm v f)
    {f : R3 → ℂ} {U : ℝ} (hf : MemLp f 2 volume) (hU : HasClosedFormValue v f U) :
    -(δ * (∫ x, ‖f x‖ ^ 2)) - ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤ U := by
  obtain ⟨u, hu, hL, hEnergy⟩ := hU
  have huM (k : ℕ) := (hu.1 k).memLp
  have hL₂ : L2Limit Set.univ u f := ⟨huM, hf, hL, by simp, by simp⟩
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huM f hf).2 hL
  have hov (i : ι) (hi : i ∈ F) : Tendsto
      (fun k => c i * ‖∫ x, inner ℂ (u k x) (g i x)‖ ^ 2) atTop
      (𝓝 (c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2)) := by
    have hpair := hLp.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (hg i hi).toLp (g i)))
    rw [inner_eq_integral_of_ae (𝕜 := ℂ) hf.coeFn_toLp (hg i hi).coeFn_toLp] at hpair
    refine (hpair.norm.pow 2 |>.const_mul (c i)).congr fun k => ?_
    rw [inner_eq_integral_of_ae (𝕜 := ℂ) (huM k).coeFn_toLp (hg i hi).coeFn_toLp]
  exact le_of_tendsto_of_tendsto'
    ((hL₂.tendsto_integral_sq.const_mul δ).neg.sub (tendsto_finsetSum F hov)) hEnergy
    (fun k => hcore _ (hu.1 k))

/-- The transfer needed for the integer-energy estimate. A normalized
interacting sector produces a capped spatial matrix whose attractive
one-electron energy is at most the interacting energy. -/
def SectorAttractionTransfer (mol : Molecule) : Prop :=
  ∀ (n : ℕ) (s : State mol n), s.IsNormalized →
    ∃ (Y : DensityMatrix ℂ (n : ℝ)) (U : ℝ),
      Y.HasEnergy (fun x => -mol.potential x) U ∧ U ≤ s.energy

/-- A finite-rank lower bound for the one-electron attraction gives a
uniform lower bound on every integer interacting sector after transfer. -/
theorem groundEnergy_ge_finite_rank_of_transfer {mol : Molecule} {δ : ℝ} {ι : Type*}
    (F : Finset ι) (c : ι → ℝ) (g : ι → R3 → ℂ)
    (hc : ∀ i ∈ F, 0 ≤ c i) (hg : ∀ i ∈ F, MemLp (g i) 2 volume)
    (hgn : ∀ i ∈ F, (∫ x, ‖g i x‖ ^ 2) ≤ 1)
    (hcore : ∀ f : R3 → ℂ, IsTest f → -(δ * (∫ x, ‖f x‖ ^ 2)) -
      ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤
        potentialForm (fun x => -mol.potential x) f)
    (transfer : SectorAttractionTransfer mol) (n : ℕ) :
    ((-(δ * (n : ℝ)) - 2 * ∑ i ∈ F, c i : ℝ) : EReal) ≤ groundEnergy mol n := by
  refine le_iInf fun s => EReal.coe_le_coe_iff.mpr ?_
  obtain ⟨Y, U, hY, hle⟩ := transfer n s.1 s.2
  exact (Y.energy_ge_finite_rank_lower F c g hc hg hgn
    (fun f _ hf hE => finite_rank_lower_of_core F c g hg hcore hf hE) hY).trans hle

/-- The exact scalar premise of Fock attainment follows from a finite-rank
core bound at every positive threshold and the fixed-sector transfer. -/
theorem integerGroundEnergy_ratio_tendsto_of_finiteRank {mol : Molecule}
    (hmono : Antitone (groundEnergy mol)) (transfer : SectorAttractionTransfer mol)
    (hfiniteRank : ∀ δ : ℝ, 0 < δ →
      ∃ (F : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → R3 → ℂ),
        (∀ i ∈ F, 0 ≤ c i) ∧ (∀ i ∈ F, MemLp (g i) 2 volume) ∧
        (∀ i ∈ F, (∫ x, ‖g i x‖ ^ 2) ≤ 1) ∧
        ∀ f : R3 → ℂ, IsTest f → -(δ * (∫ x, ‖f x‖ ^ 2)) -
          ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤
            potentialForm (fun x => -mol.potential x) f) :
    Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
  have hreal (n : ℕ) : (groundEnergy mol n).toReal = E n := by
    rw [← hE, EReal.toReal_coe]
  simp only [hreal]
  apply energy_ratio_tendsto_zero
  · intro n
    apply EReal.coe_le_coe_iff.1
    rw [hE, EReal.coe_zero, ← groundEnergy_vacuum mol]
    exact hmono (Nat.zero_le n)
  · intro δ hδ
    obtain ⟨F, c, g, hc, hg, hgn, hcore⟩ := hfiniteRank δ hδ
    refine ⟨2 * ∑ i ∈ F, c i, fun n => EReal.coe_le_coe_iff.1 ?_⟩
    rw [hE]
    exact groundEnergy_ge_finite_rank_of_transfer F c g hc hg hgn hcore transfer n

end MolecularGround.Fractional
