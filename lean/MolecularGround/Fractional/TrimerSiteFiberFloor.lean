module

public import MolecularGround.Fractional.TrimerFiberBarrier

/-! Lower bounds from a tagged comparison along the entire route from a site
to the central window. Only an absolute error is required near a site. -/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

def InnerSiteApproximation : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∀ᵐ x, ∀ i, dist x (g.position i) ≤ log D →
        exp (-dist x (g.position i)) / √π - C/D^2 ≤ ‖taggedFiber P.neutral x‖

private lemma component_floor (u : Fin 3 → TaggedSpace 2) (hu : Orthonormal ℝ u)
    (w : Fin 3 → ℝ) (v : TaggedSpace 2)
    (hv : ‖v - ∑ i, (w i / √π) • u i‖ ≤ (1/12) * ∑ i, w i) (i : Fin 3) :
    w i / 4 ≤ ‖v‖ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  let U := ∑ i, (w i / √π) • u i
  have h : w j / √π ≤ ‖U‖ := by
    have hh := real_inner_le_norm (u j) U
    unfold U at *
    rwa [hu.inner_right_sum _ (Finset.mem_univ _),hu.norm_eq_one,one_mul] at hh
  have hp : √π ≤ 2 := by nlinarith [sq_sqrt pi_pos.le,pi_lt_four]
  have hh : w j ≤ 2 * ‖U‖ := ((div_le_iff₀ (sqrt_pos.mpr pi_pos)).mp h).trans
    (by nlinarith [norm_nonneg U])
  have hs : ∑ i, w i ≤ 3 * w j := by
    simpa using Finset.sum_le_card_nsmul Finset.univ w (w j) hj
  have hv' : ‖U‖ - ‖v‖ ≤ 1/12 * ∑ i, w i :=
    (norm_sub_norm_le U v).trans (by rw [norm_sub_rev]; exact hv)
  linarith [hj i (Finset.mem_univ i)]

private lemma eventually_exterior_small {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ j, ‖g.position j‖ ≤ D) →
    ∀ x : R3, ‖x‖ ≤ 12*D → (∀ i, log D ≤ dist x (g.position i)) →
    ∀ κ, C * taggedCorrection g κ x ≤ 1/12 * ∑ i, shiftedSite g κ x i := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (48*C+1)),
    eventually_ge_atTop (312*C+1)] with D hl hD g hg x hx hr κ
  have hp : 0 < D := by linarith
  have hl₀ : 0 < log D := by linarith
  rw [taggedCorrection,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr₀ := hl₀.trans_le (hr i)
  have hi : dist x (g.position i) ≤ 13*D := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg i])
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (radialSiteWeight_pos hr₀).le
  have ha : C * (2/log D) ≤ 1/24 := by
    rw [← mul_div_assoc]; exact (div_le_iff₀ hl₀).mpr (by linarith)
  have hb : C * (1/D^2 * dist x (g.position i)) ≤ 1/24 := by
    rw [one_div,inv_mul_eq_div,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hi hc,mul_le_mul_of_nonneg_right hD hp.le])
  unfold nearestCorrection
  linarith [mul_nonneg hc (one_div_pos.mpr hr₀).le]

theorem TaggedBarrierComparison.eventually_site_floor (h : TaggedBarrierComparison)
    (hin : InnerSiteApproximation) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, (∀ j, ‖g.position j‖ ≤ D) →
    ∀ P : PhysicalPair g, ∀ᵐ x, ‖x‖ ≤ 12*D →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ i,
        exp (-2*dist x (g.position i)) / 128 ≤ P.density t x := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,hb⟩ := hin
  filter_upwards [h,hb,eventually_exterior_small hC,
    eventually_shifted_weights (ε := 1/2) (by norm_num),eventually_ge_atTop (4*B+1),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with D hf hi he hw hd hl g hg P
  have hD : 0 < D := by linarith
  obtain ⟨u,hu,hv⟩ := hf g hg P
  filter_upwards [hv,hi g hg P,taggedFiber_norm P.neutral] with x hh hn hm hx t ht ht' i
  have hf₀ : exp (-dist x (g.position i)) / 8 ≤ ‖taggedFiber P.neutral x‖ := by
    by_cases hr : ∀ j, log D ≤ dist x (g.position j)
    · have hi' : dist x (g.position i) ≤ 13*D := by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hg i])
      have hr' : |shiftedSite g P.neutralRate x i - exp (-dist x (g.position i))| ≤
          (1/2) * exp (-dist x (g.position i)) := (hw g P _ (hl.trans (hr i)) hi').1
      have hv' := component_floor u hu _ _ ((hh hx hr).1.trans (he g hg x hx hr P.neutralRate)) i
      linarith [(abs_le.mp hr').1]
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ
      (fun k => dist x (g.position k)) Finset.univ_nonempty
    have hkl := (hk j (Finset.mem_univ j)).trans hj.le
    have h₁ : 1/D ≤ exp (-dist x (g.position k)) := by
      simpa only [one_div,exp_neg,exp_log hD] using exp_le_exp.mpr (neg_le_neg hkl)
    have h₂ : B/D^2 ≤ 1/D/4 := by
      field_simp
      linarith
    have h₃ : exp (-dist x (g.position k))/2 ≤ exp (-dist x (g.position k))/√π :=
      div_le_div_of_nonneg_left (exp_pos _).le (sqrt_pos.mpr pi_pos)
        (by nlinarith [sq_sqrt pi_pos.le,pi_lt_four])
    linarith [hn k hkl,exp_le_exp.mpr (neg_le_neg (hk i (Finset.mem_univ i))),
      exp_pos (-dist x (g.position k))]
  have hn₀ := pow_le_pow_left₀ (by positivity) hf₀ 2
  rw [hm,div_pow,sq,← exp_add,show -dist x (g.position i) + -dist x (g.position i) =
    -2*dist x (g.position i) by ring] at hn₀
  unfold PhysicalPair.density
  linarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-t by linarith)
    (contactSectorVectorDensity_nonneg P.neutral x),
    mul_nonneg ht (contactSectorVectorDensity_nonneg P.ion x)]

end MolecularGround.Fractional.Trimer
