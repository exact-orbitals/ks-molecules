module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.Multipoles
public import MolecularGround.Analysis.Limits
public import MolecularGround.Analysis.Orders
public import MolecularGround.Analysis.StateSlices
public import MolecularGround.Analysis.NearlyIon
public import MolecularGround.Proofs.Binding
public import MolecularGround.Proofs.LocalCompactness

/-! The exact monopole subtracted in the signed tagged equation. -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem inverseDistance_remainder (x a : R3) (hx : 0 < ‖x‖) (ha : ‖a‖ ≤ ‖x‖ / 2) :
    |1 / ‖x - a‖ - 1 / ‖x‖| ≤ 2 * ‖a‖ / ‖x‖ ^ 2 := by
  have hrev : |‖x‖ - ‖x - a‖| ≤ ‖a‖ := by
    have h := abs_norm_sub_norm_le x (x - a)
    rwa [show x - (x - a) = a by abel] at h
  have hn : ‖x‖ / 2 ≤ ‖x - a‖ := by
    have hu := (abs_le.mp hrev).2
    linarith
  have hP : 0 < ‖x - a‖ := (half_pos hx).trans_le hn
  rw [show 1 / ‖x - a‖ - 1 / ‖x‖ = (‖x‖ - ‖x - a‖) / (‖x - a‖ * ‖x‖) by
    field_simp, abs_div, abs_of_pos (mul_pos hP hx)]
  calc
    _ ≤ ‖a‖ / (‖x - a‖ * ‖x‖) :=
      div_le_div_of_nonneg_right hrev (mul_nonneg hP.le hx.le)
    _ ≤ ‖a‖ / (‖x‖ / 2 * ‖x‖) := div_le_div_of_nonneg_left (norm_nonneg _)
      (by positivity) (mul_le_mul_of_nonneg_right hn hx.le)
    _ = _ := by field_simp

/-- For a single tagged electron with both ionic spectators and all nuclei
inside the half-radius ball, the neutral monopole leaves only a moment-weighted
inverse-square remainder. The complementary spectator region is separate. -/
theorem tagEnergy_nearMonopole {mol : Molecule} (hCharge : totalCharge mol = 3)
    (X : Config 1) (y : Config 2) (hx : 0 < ‖pos X 0‖)
    (hNuc : ∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2)
    (hIon : ∀ j : Fin 2, ‖pos y j‖ ≤ ‖pos X 0‖ / 2) :
    |mol.tagEnergy X y + 1 / ‖pos X 0‖| ≤
      2 * ((∑ j : Fin 2, ‖pos y j‖) + ∑ a, mol.charge a * ‖mol.position a‖) /
        ‖pos X 0‖ ^ 2 := by
  let r := ‖pos X 0‖
  let E := fun a : R3 => 1 / ‖pos X 0 - a‖ - 1 / r
  have hE (a : R3) (ha : ‖a‖ ≤ r / 2) : |E a| ≤ 2 * ‖a‖ / r ^ 2 :=
    inverseDistance_remainder _ _ hx ha
  have hId : mol.tagEnergy X y + 1 / r =
      (∑ j : Fin 2, E (pos y j)) - ∑ a, mol.charge a * E (mol.position a) := by
    simp only [Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lt_self_iff_false, ite_false, add_zero]
    simp only [E, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hCharge' : (∑ a, mol.charge a) = 3 := hCharge
    rw [hCharge']
    ring
  rw [hId]
  calc
    _ ≤ |∑ j : Fin 2, E (pos y j)| + |∑ a, mol.charge a * E (mol.position a)| := abs_sub _ _
    _ ≤ (∑ j : Fin 2, |E (pos y j)|) + ∑ a, |mol.charge a * E (mol.position a)| :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j : Fin 2, 2 * ‖pos y j‖ / r ^ 2) +
        ∑ a, mol.charge a * (2 * ‖mol.position a‖ / r ^ 2) := by
      refine add_le_add (Finset.sum_le_sum fun j _ => hE _ (hIon j)) (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_pos (mol.charge_pos a)]
      exact mul_le_mul_of_nonneg_left (hE _ (hNuc a)) (mol.charge_pos a).le
    _ = _ := by
      change _ = 2 * ((∑ j : Fin 2, ‖pos y j‖) + ∑ a, mol.charge a * ‖mol.position a‖) / r ^ 2
      have h₁ : (∑ j : Fin 2, 2 * ‖pos y j‖ / r ^ 2) =
          (2 / r ^ 2) * ∑ j : Fin 2, ‖pos y j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h₂ : (∑ a, mol.charge a * (2 * ‖mol.position a‖ / r ^ 2)) =
          (2 / r ^ 2) * ∑ a, mol.charge a * ‖mol.position a‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h₁, h₂]
      ring

/-- The finite-moment near-spectator part of the actual signed projected
source is inverse-square in the tag radius. The complementary singular
region does not enter this estimate. -/
theorem integrable_nearProjectedMonopole {mol : Molecule} (hCharge : totalCharge mol = 3)
    (X : Config 1) (hx : 0 < ‖pos X 0‖)
    (hNuc : ∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2)
    {φ : Config 2 → ℝ} {U : Config 2 → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (hU : MemLp U 2 volume)
    (hM : MemLp (fun y => ((∑ j : Fin 2, ‖pos y j‖) +
      ∑ a, mol.charge a * ‖mol.position a‖) * φ y) 2 volume) :
    let S := {y : Config 2 | ∀ j : Fin 2, ‖pos y j‖ ≤ ‖pos X 0‖ / 2}
    let source := fun y => ((mol.tagEnergy X y + 1 / ‖pos X 0‖) * φ y) • U y
    IntegrableOn source S ∧
    ‖∫ y in S, source y‖ ≤
      2 / ‖pos X 0‖ ^ 2 *
        Real.sqrt (∫ y, ‖((∑ j : Fin 2, ‖pos y j‖) +
          ∑ a, mol.charge a * ‖mol.position a‖) * φ y‖ ^ 2) *
        Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
  intro S source
  let M := fun y : Config 2 => (∑ j : Fin 2, ‖pos y j‖) +
    ∑ a, mol.charge a * ‖mol.position a‖
  let C := 2 / ‖pos X 0‖ ^ 2
  let W := fun y : Config 2 => mol.tagEnergy X y + 1 / ‖pos X 0‖
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ j : Fin 2, {y : Config 2 | ‖pos y j‖ ≤ ‖pos X 0‖ / 2} := by
      ext y
      simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun j => measurableSet_le ((continuous_pos j).norm.measurable)
      measurable_const
  have hM₀ (y : Config 2) : 0 ≤ M y :=
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun a _ => mul_nonneg (mol.charge_pos a).le (norm_nonneg _))
  have hW : Measurable W := by
    unfold W Molecule.tagEnergy
    refine Measurable.add (Measurable.add ?_ measurable_const) measurable_const
    refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ measurable_const
    exact Finset.measurable_sum _ fun j _ => measurable_const.div
      (measurable_const.sub (continuous_pos j).measurable).norm
  have hA : MemLp (S.indicator fun y => W y * φ y) 2 volume := by
    apply (hM.const_mul C).mono
    · exact (hW.aestronglyMeasurable.mul hφ).indicator hS
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
        have h := tagEnergy_nearMonopole hCharge X y hx hNuc hy
        have h' : |W y| ≤ C * M y := by
          simpa only [W, C, M, div_mul_eq_mul_div, mul_assoc, mul_comm] using h
        have hnorm : ‖C * (M y * φ y)‖ = C * M y * |φ y| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ C),
            abs_of_nonneg (hM₀ y), mul_assoc]
        change |W y| * |φ y| ≤ ‖C * (M y * φ y)‖
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right h' (abs_nonneg (φ y))
      · rw [indicator_of_notMem hy, norm_zero]
        exact norm_nonneg _
  have hInt : Integrable (fun y => (S.indicator (fun y => W y * φ y) y) • U y) :=
    L2Limit.integrable_smul hA hU
  have hSup : (fun y => (S.indicator (fun y => W y * φ y) y) • U y) = S.indicator source := by
    funext y
    by_cases hy : y ∈ S
    · simp only [indicator_of_mem hy, source, W]
    · simp only [indicator_of_notMem hy, zero_smul]
  rw [hSup] at hInt
  have hSrc := (integrable_indicator_iff hS).mp hInt
  refine ⟨hSrc, ?_⟩
  have hPt : ∀ᵐ y ∂(volume.restrict S), ‖source y‖ ≤ C * (‖M y * φ y‖ * ‖U y‖) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    have h := tagEnergy_nearMonopole hCharge X y hx hNuc hy
    have h' : |W y| ≤ C * M y := by
      simpa only [W, C, M, div_mul_eq_mul_div, mul_assoc, mul_comm] using h
    change ‖(W y * φ y) • U y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hM₀ y)]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' (abs_nonneg (φ y)))
      (norm_nonneg (U y)) using 1
    ring
  have hI := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config 2)))
    Real.HolderConjugate.two_two (f := fun y => ‖M y * φ y‖) (g := fun y => ‖U y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa [M] using hM.norm) (by simpa using hU.norm)
  have hMInt : Integrable (fun y => ‖M y * φ y‖ * ‖U y‖) :=
    L2Limit.integrable_smul hM.norm hU.norm
  calc
    _ ≤ ∫ y in S, ‖source y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in S, C * (‖M y * φ y‖ * ‖U y‖) :=
      integral_mono_ae hSrc.norm (hMInt.const_mul C).integrableOn hPt
    _ ≤ ∫ y, C * (‖M y * φ y‖ * ‖U y‖) :=
      setIntegral_le_integral (hMInt.const_mul C) (ae_of_all _ fun y => by dsimp [C]; positivity)
    _ ≤ _ := by
      rw [integral_const_mul]
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hI
      simpa only [M, C, mul_assoc] using mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ C)

/-- The moment needed by the near-spectator source comes from the same
ionic ground state's pinned binding estimate. -/
theorem ionMonopole_moment {mol : Molecule} {ion : State mol 2} (hIon : ion.IsGround)
    (hStrict : groundEnergy mol 2 < groundEnergy mol 1) (σ : Spins 2) :
    MemLp (fun y => ((∑ j : Fin 2, ‖pos y j‖) +
      ∑ a, mol.charge a * ‖mol.position a‖) * (ion.ψ σ y).re) 2 volume := by
  obtain ⟨κ, hκ, hDecay⟩ := (binding localCompactness mol 1 hStrict).2.2.2
  obtain ⟨C, hC, hPow⟩ := exists_pow_le_exp 1 hκ
  let A := ∑ a, mol.charge a * ‖mol.position a‖
  let M := fun y : Config 2 => (∑ j : Fin 2, ‖pos y j‖) + A
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => mul_nonneg (mol.charge_pos a).le (norm_nonneg _)
  have hContM : Continuous M := (continuous_finsetSum _ fun j _ => (continuous_pos j).norm).add
    continuous_const
  change MemLp (fun y => M y * (ion.ψ σ y).re) 2 volume
  apply ((hDecay ion hIon σ).norm.const_mul (2 * C + A)).mono
  · exact hContM.aestronglyMeasurable.mul
      (Complex.reCLM.comp_memLp' (ion.hasH1Gradient σ).memLp).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    have hM₀ : 0 ≤ M y := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
    have hLe : M y ≤ 2 * ‖y‖ + A := by
      rw [show 2 * ‖y‖ = ∑ _j : Fin 2, ‖y‖ by simp [two_mul]]
      change (∑ j : Fin 2, ‖pos y j‖) + A ≤ _
      exact add_le_add (Finset.sum_le_sum fun j _ => norm_pos_le y j) le_rfl
    have hExp : 1 ≤ Real.exp (κ * ‖y‖) :=
      Real.one_le_exp (mul_nonneg hκ.le (norm_nonneg _))
    have hMom : M y ≤ (2 * C + A) * Real.exp (κ * ‖y‖) := by
      exact hLe.trans (by
        have hP : ‖y‖ ≤ C * Real.exp (κ * ‖y‖) := by
          simpa only [pow_one] using hPow ‖y‖ (norm_nonneg y)
        nlinarith only [hP, mul_le_mul_of_nonneg_left hExp hA])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₀]
    change M y * |(ion.ψ σ y).re| ≤ ‖(2 * C + A) * ‖Real.exp (κ * ‖y‖) • ion.ψ σ y‖‖
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤
      (2 * C + A) * (Real.exp (κ * ‖y‖) * ‖ion.ψ σ y‖))]
    exact (mul_le_mul hMom (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _)

/-- Outside the half-radius spectator set, the exponential moment of the
same ion pays the far part of the signed source. The argument leaves the
Coulomb factor in the carrier `V`, whose square integrability is a separate
Hardy estimate on the tagged slice. -/
theorem farProjectedMonopole {r κ : ℝ} (hκ : 0 < κ)
    {φ : Config 2 → ℝ} {V : Config 2 → ℂ} (hφ : MemLp φ 2 volume)
    (hW : MemLp (fun y => Real.exp (κ * ‖y‖) * φ y) 2 volume) (hV : MemLp V 2 volume) :
    let S := {y : Config 2 | ∃ j : Fin 2, r / 2 < ‖pos y j‖}
    ‖∫ y in S, φ y • V y‖ ≤
      Real.exp (-(κ * (r / 2))) *
        Real.sqrt (∫ y, ‖Real.exp (κ * ‖y‖) * φ y‖ ^ 2) *
        Real.sqrt (∫ y, ‖V y‖ ^ 2) := by
  intro S
  let W := fun y : Config 2 => Real.exp (κ * ‖y‖) * φ y
  let C := Real.exp (-(κ * (r / 2)))
  have hS : MeasurableSet S := by
    have hs : S = ⋃ j : Fin 2, {y : Config 2 | r / 2 < ‖pos y j‖} := by
      ext y
      simp [S]
    rw [hs]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (continuous_pos j).norm.measurable
  have hPt : (fun y => ‖φ y • V y‖) ≤ᵐ[volume.restrict S]
      fun y => C * (‖W y‖ * ‖V y‖) := by
    filter_upwards [ae_restrict_mem hS] with y hy
    obtain ⟨j, hj⟩ := hy
    have hfar : r / 2 ≤ ‖y‖ := hj.le.trans (norm_pos_le y j)
    have hExp : 1 ≤ C * Real.exp (κ * ‖y‖) := by
      change 1 ≤ Real.exp (-(κ * (r / 2))) * Real.exp (κ * ‖y‖)
      rw [← Real.exp_add]
      apply Real.one_le_exp
      linarith [mul_le_mul_of_nonneg_left hfar hκ.le]
    change ‖φ y • V y‖ ≤ C * (‖Real.exp (κ * ‖y‖) * φ y‖ * ‖V y‖)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |φ y| * ‖V y‖ = 1 * (|φ y| * ‖V y‖) := by ring
      _ ≤ (C * Real.exp (κ * ‖y‖)) * (|φ y| * ‖V y‖) :=
        mul_le_mul_of_nonneg_right hExp (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hI := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config 2)))
    Real.HolderConjugate.two_two (f := fun y => ‖W y‖) (g := fun y => ‖V y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa [W] using hW.norm) (by simpa using hV.norm)
  have hMInt : Integrable (fun y => ‖W y‖ * ‖V y‖) :=
    L2Limit.integrable_smul hW.norm hV.norm
  calc
    _ ≤ ∫ y in S, ‖φ y • V y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in S, C * (‖W y‖ * ‖V y‖) :=
      integral_mono_ae (L2Limit.integrable_smul hφ hV).norm.integrableOn
        (hMInt.const_mul C).integrableOn hPt
    _ ≤ ∫ y, C * (‖W y‖ * ‖V y‖) :=
      setIntegral_le_integral (hMInt.const_mul C) (ae_of_all _ fun y => by dsimp [C]; positivity)
    _ ≤ _ := by
      rw [integral_const_mul]
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hI
      simpa only [W, C, mul_assoc] using mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ C)

/-- The residual Coulomb multiplier on a tagged fiber, controlled by Hardy
in its two actual spectator coordinates. The bound is independent of the
centers of the translated singular terms. -/
theorem tagMonopole_hardy {mol : Molecule} (hCharge : totalCharge mol = 3)
    (X : Config 1) (hx : 0 < ‖pos X 0‖)
    (hNuc : ∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2)
    {U : Config 2 → ℂ} {g : Fin 2 × Fin 3 → Config 2 → ℂ} (hU : HasH1Gradient U g) :
    let r := ‖pos X 0‖
    let V := fun y => (mol.tagEnergy X y + 1 / r) • U y
    MemLp V 2 volume ∧
    (∫ y, ‖V y‖ ^ 2) ≤
       12 * (∑ j : Fin 2, ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2) +
         3 * (7 / r) ^ 2 * (∫ y, ‖U y‖ ^ 2) := by
  intro r V
  let R := fun j : Fin 2 => fun y => ‖pos y j - pos X 0‖⁻¹ • U y
  let c := 1 / r - ∑ a, mol.charge a * (1 / ‖pos X 0 - mol.position a‖)
  have hR (j : Fin 2) : MemLp (R j) 2 volume ∧
      (∫ y, ‖R j y‖ ^ 2) ≤ 4 * ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2 := by
    simpa only [R, posL_apply] using hU.hardy (isRelative_posL j) (pos X 0)
  have hRep (y : Config 2) : V y = R 0 y + R 1 y + c • U y := by
    simp only [V, Molecule.tagEnergy, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lt_self_iff_false, ite_false, add_zero, Fin.sum_univ_two, R, c, one_div]
    rw [norm_sub_rev (pos X 0) (pos y 0), norm_sub_rev (pos X 0) (pos y 1)]
    module
  have hc : |c| ≤ 7 / r := by
    have hN (a : Fin mol.numNuclei) : r / 2 ≤ ‖pos X 0 - mol.position a‖ := by
      have h := norm_sub_norm_le (pos X 0) (mol.position a)
      have ha := hNuc a
      change ‖mol.position a‖ ≤ r / 2 at ha
      change r - ‖mol.position a‖ ≤ ‖pos X 0 - mol.position a‖ at h
      linarith
    have hSum : (∑ a, mol.charge a * (1 / ‖pos X 0 - mol.position a‖)) ≤ 3 * (2 / r) := by
      have hEq : (∑ a, mol.charge a * (2 / r)) = 3 * (2 / r) := by
        rw [← Finset.sum_mul]
        congr 1
      rw [← hEq]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mol.charge_pos a).le
      have h := one_div_le_one_div_of_le (half_pos hx) (hN a)
      exact h.trans_eq (by dsimp [r]; field_simp [hx.ne'])
    have h0 : 0 ≤ ∑ a, mol.charge a * (1 / ‖pos X 0 - mol.position a‖) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (mol.charge_pos a).le (by positivity)
    calc
      _ ≤ |1 / r| + |∑ a, mol.charge a * (1 / ‖pos X 0 - mol.position a‖)| := abs_sub _ _
      _ ≤ 1 / r + 3 * (2 / r) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1 / r), abs_of_nonneg h0]
        exact add_le_add le_rfl hSum
      _ = _ := by ring
  have hV : MemLp V 2 volume := by
    have hLp := ((hR 0).1.add (hR 1).1).add (hU.memLp.const_smul c)
    exact hLp.ae_eq (ae_of_all _ fun y => (hRep y).symm)
  refine ⟨hV, ?_⟩
  have hBound (y : Config 2) : ‖V y‖ ^ 2 ≤
      3 * (‖R 0 y‖ ^ 2 + ‖R 1 y‖ ^ 2 + (7 / r) ^ 2 * ‖U y‖ ^ 2) := by
    have hTri : ‖V y‖ ≤ ‖R 0 y‖ + ‖R 1 y‖ + (7 / r) * ‖U y‖ := by
      rw [hRep]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
        (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    refine hSq.trans ?_
    nlinarith [sq_nonneg (‖R 0 y‖ - ‖R 1 y‖),
      sq_nonneg (‖R 1 y‖ - (7 / r) * ‖U y‖), sq_nonneg (‖R 0 y‖ - (7 / r) * ‖U y‖)]
  have h₀ := (hR 0).1.integrable_norm_pow two_ne_zero
  have h₁ := (hR 1).1.integrable_norm_pow two_ne_zero
  have h₂ := (hU.memLp.integrable_norm_pow two_ne_zero).const_mul ((7 / r) ^ 2)
  have h := integral_mono (hV.integrable_norm_pow two_ne_zero)
    (((h₀.add h₁).add h₂).const_mul 3) hBound
  simp only [Pi.add_apply] at h
  have hAdd : (∫ y, ‖R 0 y‖ ^ 2 + ‖R 1 y‖ ^ 2 + (7 / r) ^ 2 * ‖U y‖ ^ 2) =
      (∫ y, ‖R 0 y‖ ^ 2 + ‖R 1 y‖ ^ 2) + ∫ y, (7 / r) ^ 2 * ‖U y‖ ^ 2 := by
    simpa only [Pi.add_apply] using integral_add (h₀.add h₁) h₂
  rw [integral_const_mul, hAdd, integral_add h₀ h₁, integral_const_mul] at h
  rw [Fin.sum_univ_two]
  exact h.trans (by linarith only [(hR 0).2, (hR 1).2])

/-- Full monopole-removed projection for each spin component of the
same actual ionic state. Near spectators use its finite first moment;
far spectators use its exponential decay and the tagged fiber's Hardy norm. -/
theorem ionicProjectedMonopole_bound {mol : Molecule} (hCharge : totalCharge mol = 3)
    {ion : State mol 2} (hIon : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1) :
    ∃ κ > 0, ∀ σ : Spins 2, ∃ M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧
      ∀ (X : Config 1), 0 < ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      ∀ (U : Config 2 → ℂ) (g : Fin 2 × Fin 3 → Config 2 → ℂ), HasH1Gradient U g →
      let r := ‖pos X 0‖
      ‖∫ y, ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / r)) • U y‖ ≤
        (2 / r ^ 2) * M * Real.sqrt (∫ y, ‖U y‖ ^ 2) +
          Real.exp (-(κ * (r / 2))) * T *
            Real.sqrt (12 * (∑ j : Fin 2, ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2) +
              3 * (7 / r) ^ 2 * (∫ y, ‖U y‖ ^ 2)) := by
  obtain ⟨κ, hκ, hDecay⟩ := (binding localCompactness mol 1 hStrict).2.2.2
  refine ⟨κ, hκ, fun σ => ?_⟩
  let φ : Config 2 → ℝ := fun y => (ion.ψ σ y).re
  let L : Config 2 → ℝ := fun y =>
    ((∑ j : Fin 2, ‖pos y j‖) + ∑ a, mol.charge a * ‖mol.position a‖) * φ y
  have hφ : MemLp φ 2 volume := Complex.reCLM.comp_memLp' (ion.hasH1Gradient σ).memLp
  have hExp : MemLp (fun y => Real.exp (κ * ‖y‖) * φ y) 2 volume := by
    refine (Complex.reCLM.comp_memLp' (hDecay ion hIon σ)).ae_eq (ae_of_all _ fun y => ?_)
    change Complex.reCLM (Real.exp (κ * ‖y‖) • ion.ψ σ y) = _
    rw [map_smul]
    rfl
  have hMoment : MemLp L 2 volume := ionMonopole_moment hIon hStrict σ
  refine ⟨Real.sqrt (∫ y, ‖L y‖ ^ 2), Real.sqrt (∫ y, ‖Real.exp (κ * ‖y‖) * φ y‖ ^ 2),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro X hx hNuc U g hU
  let r := ‖pos X 0‖
  let S := {y : Config 2 | ∀ j : Fin 2, ‖pos y j‖ ≤ r / 2}
  let V := fun y => (mol.tagEnergy X y + 1 / r) • U y
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ j : Fin 2, {y : Config 2 | ‖pos y j‖ ≤ r / 2} := by ext y; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun j => measurableSet_le ((continuous_pos j).norm.measurable)
      measurable_const
  have hSc : Sᶜ = {y : Config 2 | ∃ j : Fin 2, r / 2 < ‖pos y j‖} := by
    classical
    ext y
    change (¬ ∀ j : Fin 2, ‖pos y j‖ ≤ r / 2) ↔ ∃ j : Fin 2, r / 2 < ‖pos y j‖
    simp only [not_forall, not_le]
  have hH := tagMonopole_hardy hCharge X hx hNuc hU
  have hNear := (integrable_nearProjectedMonopole hCharge X hx hNuc hφ.aestronglyMeasurable
    hU.memLp hMoment).2
  have hFar := farProjectedMonopole (r := r) hκ hφ hExp hH.1
  have hNear' : ‖∫ y in S, φ y • V y‖ ≤
      (2 / r ^ 2) * Real.sqrt (∫ y, ‖L y‖ ^ 2) * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
    simpa only [V, smul_smul, mul_comm (φ _)] using hNear
  rw [← hSc] at hFar
  change ‖∫ y, (φ y * (mol.tagEnergy X y + 1 / r)) • U y‖ ≤ _
  have hFun : (fun y => (φ y * (mol.tagEnergy X y + 1 / r)) • U y) =
      fun y => φ y • V y := by
    funext y
    exact (smul_smul (φ y) (mol.tagEnergy X y + 1 / r) (U y)).symm
  rw [hFun]
  rw [← integral_add_compl hS (L2Limit.integrable_smul hφ hH.1)]
  apply (norm_add_le _ _).trans
  refine add_le_add hNear' (hFar.trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH.2) (by positivity)

/-- One spin component of the actual tagged neutral wave in a common
radial gauge. The up tag and the `√3` normalization agree with the signed
ground-source projection. -/
def normalizedUpGroundFiber {mol : Molecule} (e : Division 3 1 2) (neutral : State mol 3)
    (w : Config 1 → ℝ) (σ : Spins 2) (X : Config 1) (y : Config 2) : ℂ :=
  (Real.sqrt 3 / w X) • neutral.ψ (e.joinSpin (fun _ => 0, σ)) (e.join X y)

/-- The same normalized fiber's weak spectator gradient. -/
def normalizedUpGroundFiberGradient {mol : Molecule} (e : Division 3 1 2)
    (neutral : State mol 3) (w : Config 1 → ℝ) (σ : Spins 2) (X : Config 1)
    (p : Fin 2 × Fin 3) (y : Config 2) : ℂ :=
  (Real.sqrt 3 / w X) • neutral.grad (e.joinSpin (fun _ => 0, σ)) (e (.inr p.1), p.2)
    (e.join X y)

/-- The full source bound on almost every actual normalized tagged slice.
The neutral spectator norms in its right side are the ones still needed
from the quantitative exterior analysis. -/
theorem actualUpGroundFiberMonopole_bound {mol : Molecule} (hCharge : totalCharge mol = 3)
    (e : Division 3 1 2) (neutral : State mol 3) (w : Config 1 → ℝ)
    {ion : State mol 2} (hIon : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1) :
    ∃ κ > 0, ∀ σ : Spins 2, ∃ M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧
      ∀ᵐ X : Config 1, 0 < ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      let r := ‖pos X 0‖
      let U := normalizedUpGroundFiber e neutral w σ X
      let g := normalizedUpGroundFiberGradient e neutral w σ X
      ‖∫ y, ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / r)) • U y‖ ≤
        (2 / r ^ 2) * M * Real.sqrt (∫ y, ‖U y‖ ^ 2) +
          Real.exp (-(κ * (r / 2))) * T *
            Real.sqrt (12 * (∑ j : Fin 2, ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2) +
              3 * (7 / r) ^ 2 * (∫ y, ‖U y‖ ^ 2)) := by
  obtain ⟨κ, hκ, hBounds⟩ := ionicProjectedMonopole_bound hCharge hIon hStrict
  refine ⟨κ, hκ, fun σ => ?_⟩
  obtain ⟨M, T, hM, hT, hB⟩ := hBounds σ
  refine ⟨M, T, hM, hT, ?_⟩
  filter_upwards [(neutral.hasH1Gradient (e.joinSpin (fun _ => 0, σ))).slice e] with X hX
  intro hr hR
  exact hB X hr hR _ _ (hX.const_smul (Real.sqrt 3 / w X))

end MolecularGround.Fractional.ReciprocalCrossing
