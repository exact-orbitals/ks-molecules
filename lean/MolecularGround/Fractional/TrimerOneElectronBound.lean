module

public import MolecularGround.Fractional.TrimerPenalizedShift

/-!
# The one-electron side of trimer exposure

A ball of radius R around a nucleus keeps both other nuclei at distance
at least D−R. Choose R = D/M with M fixed after the requested error
coefficient. The localization loss is then of order D⁻².
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R C : ℝ} {g : EquilateralTrimer D}

lemma remote_attraction (g : EquilateralTrimer D) (hD : R < D)
    (i : Fin 3) {x : R3} (hx : dist x (g.position i) < R) :
    atomicPotential (g.position i) x ≤ -g.molecule.potential x + 2/(D-R) := by
  have hle : (∑ j ∈ Finset.univ.erase i, 1 / dist x (g.position j)) ≤
      ∑ _j ∈ Finset.univ.erase i, 1/(D-R) := by
    refine Finset.sum_le_sum fun j hj => one_div_le_one_div_of_le (sub_pos.mpr hD) ?_
    have ht := dist_triangle_left (g.position i) (g.position j) x
    rw [g.equilateral i j (Ne.symm (Finset.mem_erase.mp hj).1)] at ht
    linarith
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  norm_num only [show (3-1 : ℕ) = 2 by decide, Nat.cast_ofNat] at hle
  rw [show 2 * (1/(D-R)) = 2/(D-R) by ring] at hle
  change -(1 / dist x (g.position i)) ≤ -(∑ j, 1 / dist x (g.position j)) + 2/(D-R)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

lemma trimer_shift (g : EquilateralTrimer D) (hR : 13 ≤ R) (hD : R < D) (hC : 0 ≤ C)
    (hcut : ∀ z : R3, ∃ θ : R3 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, dist x z ≤ R/2 → θ x = 0) ∧ (∀ x, R ≤ dist x z → θ x = Real.pi/2) ∧
      ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ R⁻¹ ^ 2 * C) :
    ValidFormShift ℂ (-g.molecule.potential) (1/2 + 2/(D-R) + 3*(R⁻¹ ^ 2 * C/2)) := by
  have hv := (potential_locallyIntegrable g.molecule).neg
  have hr : 0 < R := by linarith
  have hcost : 0 ≤ 2/(D-R) := div_nonneg (by norm_num) (sub_nonneg.mpr hD.le)
  apply complex_shift hv
  intro f hf
  rw [← density_integral hv hf]
  have hcard : (3 : ℝ) = ((Finset.univ : Finset (Fin 3)).card : ℝ) := by simp
  rw [hcard]
  refine localize_sites hv (by positivity) (fun i => hcut (g.position i)) ?_ ?_
    Finset.univ hf (by simp)
  · intro i u hu hz
    refine (atomic_lower (g.position i) u hu).trans (integral_mono
      (density_integrable (atomic_locallyIntegrable _) hu _) (density_integrable hv hu _) ?_)
    intro x
    by_cases hx : R ≤ dist x (g.position i)
    · simp [localDensity,hz x hx]
    have hc := remote_attraction g hD i (lt_of_not_ge hx)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simp only [Pi.neg_apply]; linarith)
      (sq_nonneg _))
  · intro u _ hz
    apply integral_nonneg
    intro x
    apply add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    by_cases hx : ∃ i, dist x (g.position i) ≤ R/2
    · obtain ⟨i,hi⟩ := hx
      simp [hz i x hi]
    push Not at hx
    have h := far_nuclei g hR hx
    have hp := Set.indicator_nonneg (s := exterior g R) (f := fun _ => 1/(2*R))
      (fun _ _ => by positivity) x
    unfold penalizedPotential at h
    exact mul_nonneg (by simp only [Pi.neg_apply]; linarith) (sq_nonneg _)

lemma one_electron_of_shift (g : EquilateralTrimer D) {s : ℝ}
    (h : ValidFormShift ℂ (-g.molecule.potential) s) :
    ((-s : ℝ) : EReal) ≤ groundEnergy g.molecule 1 := by
  refine groundEnergy_lower_of_oneBody (n := 0) (potential_locallyIntegrable g.molecule).neg h
    (ae_of_all _ fun x => ?_)
  simp [Molecule.coulombEnergy]

lemma error_le {M : ℝ} (hM : 1 < M) (hC : 0 ≤ C) (hD : 0 < D) (hd : C * M^3 ≤ D) :
    2/(D-D/M) + 3*((D/M)⁻¹^2 * C/2) ≤ 2/D + (4/(M-1))/D := by
  have hm : 0 < M := by linarith
  have ht : 0 < M-1 := by linarith
  have hd' : 0 < D-D/M := sub_pos.mpr (div_lt_self hD hM)
  have h1 : 2/(D-D/M) = 2/D + (2/(M-1))/D := by field_simp; ring
  have h2 : 3*((D/M)⁻¹^2 * C/2) ≤ (2/(M-1))/D := by
    field_simp
    nlinarith [mul_nonneg hC (sq_nonneg M),show 0 ≤ C*M^3 by positivity]
  rw [h1]
  exact (add_le_add le_rfl h2).trans_eq (by ring)

/-- The error after the two remote monopoles is bounded by ε/D from below,
uniformly in the location and orientation of the trimer. -/
theorem one_electron_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ g : EquilateralTrimer D,
      ((-1/2 - 2/D - ε/D : ℝ) : EReal) ≤ groundEnergy g.molecule 1 := by
  obtain ⟨C,hC,hcut⟩ := exists_angles
  let M := 1 + 4/ε
  have hM : 1 < M := lt_add_of_pos_right _ (by positivity)
  have hm : 0 < M := by linarith
  refine ⟨13*M + C*M^3,by positivity,fun D hD g => ?_⟩
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hr : 13 ≤ D/M := (le_div_iff₀ hm).mpr (by linarith [show 0 ≤ C*M^3 by positivity])
  have h := error_le hM hC hd (show C*M^3 ≤ D by linarith)
  rw [show 4/(M-1) = ε by unfold M; rw [add_sub_cancel_left]; field_simp] at h
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (one_electron_of_shift g
    (trimer_shift g hr (div_lt_self hd hM) hC (hcut (D/M) (by positivity))))
  linarith

/-- Uniform exposure now needs only the two- and three-electron estimates.
The common error 1/(8D) gives a strict margin in the count-one comparison. -/
theorem energyBounds_of_two_three :
    ∃ R : ℝ, 13 ≤ R ∧ ∃ D₀ : ℝ, 128 * R ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∀ (g : EquilateralTrimer D)
        (neutral : State g.molecule 3) (ion : State g.molecule 2),
        |ion.energy + 1 + 3 * D⁻¹| ≤ 1/(8*D) →
        |neutral.energy + 3/2 + 3 * D⁻¹| ≤ 1/(8*D) →
        TrimerEnergyBounds g neutral ion (1/(8*D)) (1/(16*R)) := by
  obtain ⟨R,hR,hshift⟩ := exists_penalized_shift
  obtain ⟨D₁,hD₁,h1⟩ := one_electron_lower (ε := 1/8) (by norm_num)
  refine ⟨R,hR,max (128*R) D₁,le_max_left _ _,fun D hD g neutral ion h2 h3 => ?_⟩
  obtain ⟨hDR,hD'⟩ := max_le_iff.mp hD
  have hp := hD₁.trans_le hD'
  have hr : 0 < R := by linarith
  refine energyBounds_of_penalized_shift hr (hshift D hDR g) (by positivity) ?_ ?_ ?_ h2 h3
  · field_simp
    norm_num
  · field_simp
    linarith
  · rw [show -1/2 - 2 * D⁻¹ - 1/(8*D) = -1/2 - 2/D - (1/8)/D by field_simp]
    exact h1 D hD' g

end MolecularGround.Fractional.Trimer
