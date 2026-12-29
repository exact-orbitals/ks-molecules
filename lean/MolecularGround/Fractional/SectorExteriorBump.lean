module

public import MolecularGround.Fractional.SectorExteriorTrial

/-! An exterior bump with unit mass and arbitrarily small kinetic energy. -/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private lemma exists_unit_supported_exterior_profile :
    ∃ w : Config 1 → ℝ, IsTest w ∧ (∫ X, w X ^ 2) = 1 ∧
      ∀ X, w X ≠ 0 → ‖X‖ ≤ 1 := by
  let b : ContDiffBump (0 : Config 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let m : ℝ := ∫ X, (b X) ^ 2
  have hval : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hm : 0 < m := by
    have hc : Continuous (fun X => (b X) ^ 2) := b.continuous.pow 2
    have hs : HasCompactSupport (fun X => (b X) ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hs
      (fun _ => sq_nonneg _) (by rw [hval]; norm_num)
  refine ⟨fun X => (Real.sqrt m)⁻¹ * b X, ⟨contDiff_const.mul b.contDiff, ?_⟩, ?_, ?_⟩
  · exact b.hasCompactSupport.comp_left (g := fun t : ℝ => (Real.sqrt m)⁻¹ * t) (by simp)
  · simp only [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hm.le]
    exact inv_mul_cancel₀ hm.ne'
  · intro X hX
    have hs : X ∈ Function.support b := right_ne_zero_of_mul hX
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hs
    exact hs.le

/-- For every radius there are normalized exterior orbitals supported outside
the ball with arbitrarily small kinetic energy. -/
theorem exists_diffuseExteriorOrbital (R ε : ℝ) (hε : 0 < ε) :
    ∃ w : Config 1 → ℝ, IsTest w ∧ (∫ X, w X ^ 2) = 1 ∧
      (1 / 2 * ∑ p, ∫ X, partialDeriv p w X ^ 2) < ε ∧
      ∀ X, w X ≠ 0 → R ≤ ‖pos X 0‖ := by
  obtain ⟨b, hb, hbNorm, hbSupport⟩ := exists_unit_supported_exterior_profile
  let K := 1 / 2 * ∑ p, ∫ X, partialDeriv p b X ^ 2
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  let a := Real.sqrt (ε / (K + 1))
  have hK1 : 0 < K + 1 := by positivity
  have ha : 0 < a := Real.sqrt_pos.2 (div_pos hε hK1)
  have ha2 : a ^ 2 = ε / (K + 1) := Real.sq_sqrt (div_nonneg hε.le hK1.le)
  let c := Real.sqrt (a ^ 3)
  have hc2 : c ^ 2 = a ^ 3 := Real.sq_sqrt (by positivity)
  let F (X : Config 1) := c * b (a • X)
  have hF : IsTest F :=
    ⟨contDiff_const.mul (hb.smooth.comp (contDiff_const_smul _)),
      (hb.compact.comp_smul ha.ne').mul_left⟩
  have hScale (f : Config 1 → ℝ) :
      (∫ X, f (a • X)) = (a ^ 3)⁻¹ * ∫ X, f X := by
    rw [Measure.integral_comp_smul_of_nonneg volume f a (hR := ha.le)]
    simp [finrank_euclideanSpace, Fintype.card_prod, smul_eq_mul]
  have hFnorm : (∫ X, F X ^ 2) = 1 := by
    simp only [F, mul_pow, integral_const_mul]
    rw [hScale (fun X => b X ^ 2), hbNorm, hc2, mul_one, mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  have hFkin (p : Fin 1 × Fin 3) :
      (∫ X, partialDeriv p F X ^ 2) = a ^ 2 * ∫ X, partialDeriv p b X ^ 2 := by
    have hbScale : ContDiff ℝ ∞ (fun X => b (a • X)) :=
      hb.smooth.comp (contDiff_const_smul a)
    have hderiv (X : Config 1) : partialDeriv p F X = c * (a * partialDeriv p b (a • X)) := by
      rw [show F = fun X => c * b (a • X) from rfl, partialDeriv_const_mul hbScale,
        partialDeriv_comp_smul, smul_eq_mul]
    simp_rw [hderiv, mul_pow, integral_const_mul]
    rw [hScale (fun X => partialDeriv p b X ^ 2), hc2]
    have ha3 : a ^ 3 ≠ 0 := pow_ne_zero _ ha.ne'
    field_simp
  let z : Config 1 := PiLp.single 2 (0, 0) (max R 0 + a⁻¹)
  have hz : ‖z‖ = max R 0 + a⁻¹ := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let w (X : Config 1) := F (X - z)
  refine ⟨w, Division.isTest_translate hF z, ?_, ?_, ?_⟩
  · rw [show w = fun X => F (X - z) from rfl]
    exact (integral_sub_right_eq_self (fun X => F X ^ 2) z).trans hFnorm
  · have hkin (p : Fin 1 × Fin 3) :
        (∫ X, partialDeriv p w X ^ 2) = a ^ 2 * ∫ X, partialDeriv p b X ^ 2 := by
      rw [show w = fun X => F (X - z) from rfl, Division.partialDeriv_translate]
      exact (integral_sub_right_eq_self (fun X => partialDeriv p F X ^ 2) z).trans (hFkin p)
    simp_rw [hkin, ← Finset.mul_sum]
    change 1 / 2 * (a ^ 2 * ∑ p, ∫ X, partialDeriv p b X ^ 2) < ε
    rw [mul_left_comm, ← show K = 1 / 2 * _ from rfl, ha2]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
    nlinarith
  · intro X hX
    have harg : ‖a • (X - z)‖ ≤ 1 :=
      hbSupport _ (right_ne_zero_of_mul (show c * b (a • (X - z)) ≠ 0 from hX))
    rw [norm_smul, Real.norm_of_nonneg ha.le] at harg
    have hnear : ‖X - z‖ ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha, mul_comm]
      exact harg
    have hr := norm_sub_le X (X - z)
    rw [sub_sub_cancel, hz] at hr
    have hnorm : ‖pos X 0‖ = ‖X‖ := by
      have he : oneConfig (pos X 0) = X := by
        apply ext_pos
        intro i
        rw [pos_oneConfig, Subsingleton.elim i 0]
      rw [← oneConfig.norm_map, he]
    rw [hnorm]
    linarith [le_max_left R 0]


/-- The adjacent sector energy is bounded by any normalized smooth compact
antisymmetric trial in the current sector. -/
theorem groundEnergy_succ_le_compactTrial {mol : Molecule} {n : ℕ}
    {u : Spins n → Config n → ℂ} (hu : ∀ σ, IsTest (u σ))
    (huNorm : sectorNormSq u = 1) (ha : IsAntisymmetric u) :
    groundEnergy mol (n + 1) ≤
      ((∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) : ℝ) := by
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies mol
  rw [← hE, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcompact : IsCompact (⋃ σ, tsupport (u σ)) :=
    isCompact_iUnion fun σ => (hu σ).compact.isCompact
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  let d : ℝ := 1 + 2 * (n : ℝ) / ε
  have hd : 0 < d := by positivity
  have hde : (n : ℝ) / d < ε / 2 := by
    rw [div_lt_iff₀ hd]
    have h : ε / 2 * d = (n : ℝ) + ε / 2 := by
      dsimp only [d]
      field_simp
      ring
    rw [h]
    linarith
  let A : Set R3 := {x | ‖x‖ ≤ R}
  let B : Set R3 := {x | R + d ≤ ‖x‖}
  have hA : IsClosed A := isClosed_le continuous_norm continuous_const
  have hB : IsClosed B := isClosed_le continuous_const continuous_norm
  have hsep : ∀ a ∈ A, ∀ b ∈ B, d ≤ dist b a := by
    intro a ha b hb
    change ‖a‖ ≤ R at ha
    change R + d ≤ ‖b‖ at hb
    rw [dist_eq_norm]
    have h := norm_add_le (b - a) a
    rw [sub_add_cancel] at h
    linarith
  have huA (σ : Spins n) (x : Config n) (hx : u σ x ≠ 0) (i : Fin n) : pos x i ∈ A := by
    change ‖pos x i‖ ≤ R
    exact (norm_pos_le x i).trans
      (hR x (Set.mem_iUnion.mpr ⟨σ, subset_tsupport _ hx⟩))
  obtain ⟨w, hw, hwNorm, hwkin, hwB⟩ := exists_diffuseExteriorOrbital (R + d) (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hse⟩ := exists_normalizedState_addExterior (mol := mol) hw hu hwNorm huNorm ha hd
    hA hB hsep hwB huA
  have hle : groundEnergy mol (n + 1) ≤ (s.energy : EReal) :=
    iInf_le (fun t : {t : State mol (n + 1) // t.IsNormalized} => (t.1.energy : EReal)) ⟨s, hs⟩
  rw [← hE, EReal.coe_le_coe_iff] at hle
  linarith

end MolecularGround.Fractional
