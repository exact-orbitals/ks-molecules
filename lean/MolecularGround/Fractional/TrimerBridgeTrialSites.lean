module

public import MolecularGround.Fractional.TrimerBridgeTrial

/-! Uniform approximation of the normalized trial by its exact site
vectors on the three site balls. -/

open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- Normalize the exponential trial numerator at every position. -/
def bridgeTrialUnit {D : ℝ} (g : EquilateralTrimer D) (x : R3) : BridgeTrialSpace :=
  ‖bridgeTrialNumerator g x‖⁻¹ • bridgeTrialNumerator g x

theorem norm_bridgeTrialUnit {D : ℝ} (g : EquilateralTrimer D) (x : R3) :
    ‖bridgeTrialUnit g x‖ = 1 := by
  simp only [bridgeTrialUnit, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (bridgeTrialNumerator_ne_zero g x))]

private theorem norm_bridgeTrialSite {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (i : Fin 3) :
    ‖bridgeTrialSite c i‖ = 1 := by
  have h := inner_bridgeTrialSite h0 h1 i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (bridgeTrialSite c i)]

private theorem norm_normalized_sub_unit_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u b : H} (hu : u ≠ 0) (hb : ‖b‖ = 1) {a : ℝ} (ha : 0 < a) :
    ‖‖u‖⁻¹ • u - b‖ ≤ 2 * (‖u - a • b‖ / a) := by
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hfirst : ‖‖u‖⁻¹ • u - a⁻¹ • u‖ ≤ ‖u - a • b‖ / a := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have habs : |‖u‖⁻¹ - a⁻¹| * ‖u‖ = |(‖u‖⁻¹ - a⁻¹) * ‖u‖| := by
      rw [abs_mul, abs_of_nonneg hu₀.le]
    have he : (‖u‖⁻¹ - a⁻¹) * ‖u‖ = (a - ‖u‖) / a := by
      field_simp
    rw [habs, he, abs_div, abs_of_pos ha, abs_sub_comm]
    apply div_le_div_of_nonneg_right _ ha.le
    have h := abs_norm_sub_norm_le u (a • b)
    simpa only [norm_smul, hb, mul_one, Real.norm_of_nonneg ha.le] using h
  have hsecond : ‖a⁻¹ • u - b‖ = ‖u - a • b‖ / a := by
    have he : a⁻¹ • u - b = a⁻¹ • (u - a • b) := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, div_eq_mul_inv, mul_comm]
  calc
    _ ≤ ‖‖u‖⁻¹ • u - a⁻¹ • u‖ + ‖a⁻¹ • u - b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [hsecond]; linarith

/-- On the radius-R ball at site i the vector trial is exponentially
close to its corresponding site vector, with the exact other-site
suppression from the equilateral geometry. -/
theorem norm_bridgeTrialUnit_sub_site_le {D R : ℝ} (g : EquilateralTrimer D)
    (i : Fin 3) {x : R3} (hx : dist x (g.position i) ≤ R) :
    ‖bridgeTrialUnit g x - bridgeTrialSite (49 / 100) i‖ ≤ 4 * Real.exp (2 * R - D) := by
  let a : ℝ := Real.exp (-dist x (g.position i))
  have ha : 0 < a := Real.exp_pos _
  have hb (j : Fin 3) : ‖bridgeTrialSite (49 / 100) j‖ = 1 :=
    norm_bridgeTrialSite (by norm_num) (by norm_num) j
  have hR : bridgeTrialNumerator g x - a • bridgeTrialSite (49 / 100) i =
      ∑ j ∈ Finset.univ.erase i, Real.exp (-dist x (g.position j)) • bridgeTrialSite (49 / 100) j := by
    have he := Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => Real.exp (-dist x (g.position j)) • bridgeTrialSite (49 / 100) j)
      (Finset.mem_univ i)
    unfold bridgeTrialNumerator
    rw [← he]
    change _ + a • _ - a • _ = _
    abel
  have heach (j : Fin 3) (hj : j ∈ Finset.univ.erase i) :
      Real.exp (-dist x (g.position j)) ≤ a * Real.exp (2 * R - D) := by
    have hji := (Finset.mem_erase.mp hj).1
    have ht := dist_triangle (g.position i) x (g.position j)
    rw [g.equilateral i j (Ne.symm hji), dist_comm (g.position i) x] at ht
    dsimp only [a]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiff : ‖bridgeTrialNumerator g x - a • bridgeTrialSite (49 / 100) i‖ ≤
      2 * (a * Real.exp (2 * R - D)) := by
    rw [hR]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖Real.exp (-dist x (g.position j)) • bridgeTrialSite (49 / 100) j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, a * Real.exp (2 * R - D) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_smul, hb j, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact heach j hj
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        norm_num [Fintype.card_fin]
  calc
    _ ≤ 2 * (‖bridgeTrialNumerator g x - a • bridgeTrialSite (49 / 100) i‖ / a) :=
      norm_normalized_sub_unit_le (bridgeTrialNumerator_ne_zero g x) (hb i) ha
    _ ≤ _ := by
      have ht := (div_le_iff₀ ha).2 (show
        ‖bridgeTrialNumerator g x - a • bridgeTrialSite (49 / 100) i‖ ≤
          (2 * Real.exp (2 * R - D)) * a by linarith [hdiff])
      linarith

end MolecularGround.Fractional
