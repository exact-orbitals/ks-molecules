module

public import MolecularGround.Fractional.TrimerUniformIonHardy
public import MolecularGround.Fractional.TrimerIonProjectedSource
public import MolecularGround.Fractional.SectorLocalizedCore

/-! Uniform ionic source bounds in the neutral trimer exterior. -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem equilateral_charge {D : ℝ} (g : EquilateralTrimer D) :
    totalCharge g.molecule = 3 := by
  unfold totalCharge
  simp only [EquilateralTrimer.molecule, Finset.sum_const, nsmul_eq_mul, mul_one]
  change ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3
  have h : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  exact_mod_cast h

private theorem firstMoment_sum_bound {D C : ℝ} (_hD : 1 ≤ D) (_hC : 0 ≤ C)
    {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround) (σ : Spins 2)
    (hMom : ∀ j : Fin 2,
      let u := fun y => ‖pos y j‖ • ion.ψ σ y
      MemLp u 2 volume ∧ (∫ y, ‖u y‖ ^ 2) ≤ C * D ^ 2) :
    let M := fun y => (‖pos y 0‖ + ‖pos y 1‖ + 3 * D) • ion.ψ σ y
    MemLp M 2 volume ∧ (∫ y, ‖M y‖ ^ 2) ≤ (3 * (2 * C + 9)) * D ^ 2 := by
  let f := fun y : Config 2 => ‖pos y 0‖ • ion.ψ σ y
  let g := fun y : Config 2 => ‖pos y 1‖ • ion.ψ σ y
  let h := fun y : Config 2 => (3 * D) • ion.ψ σ y
  let M := fun y : Config 2 => (‖pos y 0‖ + ‖pos y 1‖ + 3 * D) • ion.ψ σ y
  have hf : MemLp f 2 volume := (hMom 0).1
  have hg : MemLp g 2 volume := (hMom 1).1
  have hh : MemLp h 2 volume := (ion.hasH1Gradient σ).memLp.const_smul (3 * D)
  have hEq (y : Config 2) : M y = f y + g y + h y := by simp only [M, f, g, h, add_smul]
  have hM : MemLp M 2 volume := ((hf.add hg).add hh).ae_eq (ae_of_all _ fun y => (hEq y).symm)
  have hψ : (∫ y, ‖ion.ψ σ y‖ ^ 2) ≤ 1 := by
    calc
      _ ≤ ion.normSq := Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ σ)
      _ = _ := hi.1
  have hh' : (∫ y, ‖h y‖ ^ 2) ≤ 9 * D ^ 2 := by
    simp only [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have H := mul_le_mul_of_nonneg_left hψ (sq_nonneg (3*D))
    nlinarith only [H]
  refine ⟨hM, ?_⟩
  have A := hf.integrable_norm_pow two_ne_zero
  have B := hg.integrable_norm_pow two_ne_zero
  have Z := hh.integrable_norm_pow two_ne_zero
  have H := integral_mono (hM.integrable_norm_pow two_ne_zero)
    (((A.add B).add Z).const_mul 3) fun y => by
    have hT : ‖M y‖ ≤ ‖f y‖ + ‖g y‖ + ‖h y‖ := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans ?_
    simp only [Pi.add_apply]
    nlinarith only [sq_nonneg (‖f y‖ - ‖g y‖), sq_nonneg (‖f y‖ - ‖h y‖),
      sq_nonneg (‖g y‖ - ‖h y‖)]
  simp only [integral_const_mul, Pi.add_apply] at H
  have AB : Integrable (fun y => ‖f y‖ ^ 2 + ‖g y‖ ^ 2) := A.add B
  rw [integral_add AB Z, integral_add A B] at H
  change (∫ y, ‖M y‖ ^ 2) ≤ _
  have F : (∫ y, ‖f y‖ ^ 2) ≤ C * D ^ 2 := (hMom 0).2
  have G : (∫ y, ‖g y‖ ^ 2) ≤ C * D ^ 2 := (hMom 1).2
  nlinarith only [H, F, G, hh']

/-- The same actual ion has a full monopole-removed spectator multiplier
of norm at most `C * D / r²`. Both constants and radial domain are uniform
over equilateral geometries inside the radius-D ball. -/
theorem equilateralIon_uniformMonopoleL2 :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧
      ∀ D ≥ D₀, ∀ (mol : EquilateralTrimer D), (∀ k, ‖mol.position k‖ ≤ D) →
      ∀ (ion : State mol.molecule 2), ion.IsGround → ∀ (σ : Spins 2) (X : Config 1),
      24 * D + 1548 ≤ ‖pos X 0‖ →
      let r := ‖pos X 0‖
      let V := fun y => (mol.molecule.tagEnergy X y + 1 / r) • ion.ψ σ y
      MemLp V 2 volume ∧ Real.sqrt (∫ y, ‖V y‖ ^ 2) ≤ C * D / r ^ 2 := by
  obtain ⟨Dm, M₀, hDm, hM₀, hFirst⟩ := equilateralIon_uniform_firstMoment
  obtain ⟨Df, a, H, hDf, ha, hH, hFar⟩ := equilateralIon_uniform_farHardy
  obtain ⟨P, hP, hp⟩ := exists_pow_le_exp 2 ha
  let K := 3 * (2 * M₀ + 9)
  let C := Real.sqrt (4 * K + (H * P) ^ 2)
  refine ⟨max Dm Df, C, hDm.trans (le_max_left _ _), Real.sqrt_nonneg _,
    fun D hD mol hNuc ion hi σ X hR => ?_⟩
  have hD1 := hDm.trans ((le_max_left Dm Df).trans hD)
  let r := ‖pos X 0‖
  have hr : 0 < r := by dsimp [r]; linarith only [hD1, hR]
  let S := {y : Config 2 | ∃ j : Fin 2, r / 2 < ‖pos y j‖}
  let A := fun y : Config 2 => mol.molecule.tagEnergy X y + 1 / r
  let V := fun y => A y • ion.ψ σ y
  let Z := S.indicator V
  let M := fun y : Config 2 => (‖pos y 0‖ + ‖pos y 1‖ + 3 * D) • ion.ψ σ y
  have hQ := equilateral_charge mol
  have hN (k : Fin mol.molecule.numNuclei) : ‖mol.molecule.position k‖ ≤ r / 2 := by
    have h := hNuc k
    change ‖mol.position k‖ ≤ _
    linarith only [h, hR, hD1]
  have hN' : (∑ k, mol.molecule.charge k * ‖mol.molecule.position k‖) ≤ 3 * D := by
    calc
      _ ≤ ∑ k, mol.molecule.charge k * D := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hNuc k) (mol.molecule.charge_pos k).le
      _ = _ := by rw [← Finset.sum_mul, show (∑ k, mol.molecule.charge k) = 3 from hQ]
  have hV : MemLp V 2 volume := (tagMonopole_hardy hQ X hr hN (ion.hasH1Gradient σ)).1
  obtain ⟨hZ, hTail⟩ := hFar D ((le_max_right _ _).trans hD) mol hNuc ion hi σ X hR
  obtain ⟨hM, hMoment⟩ := firstMoment_sum_bound hD1 hM₀ hi σ
    (fun j => hFirst D ((le_max_left _ _).trans hD) mol hNuc ion hi j σ)
  have hPoint (y : Config 2) : (r ^ 2) ^ 2 * ‖V y‖ ^ 2 ≤
      4 * ‖M y‖ ^ 2 + (r ^ 2) ^ 2 * ‖Z y‖ ^ 2 := by
    by_cases hy : y ∈ S
    · rw [show Z y = V y from Set.indicator_of_mem hy _]
      exact le_add_of_nonneg_left (by positivity)
    · have hY (j : Fin 2) : ‖pos y j‖ ≤ r / 2 := le_of_not_gt fun hj => hy ⟨j, hj⟩
      have hNuc := tagEnergy_nearMonopole hQ X y hr hN hY
      change |A y| ≤ 2 * ((∑ j : Fin 2, ‖pos y j‖) +
        ∑ k, mol.molecule.charge k * ‖mol.molecule.position k‖) / r ^ 2 at hNuc
      have hA := (le_div_iff₀ (sq_pos_of_pos hr)).mp hNuc
      rw [Fin.sum_univ_two] at hA
      have hM0 : 0 ≤ ‖pos y 0‖ + ‖pos y 1‖ + 3 * D := by positivity
      have h := mul_le_mul_of_nonneg_right
        (show r ^ 2 * |A y| ≤ 2 * (‖pos y 0‖ + ‖pos y 1‖ + 3 * D) by
          linarith only [hA, hN']) (norm_nonneg (ion.ψ σ y))
      have h' : r ^ 2 * ‖V y‖ ≤ 2 * ‖M y‖ := by
        simpa only [V, M, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0, mul_assoc] using h
      have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2 * ‖V y‖) h' 2
      rw [mul_pow, mul_pow] at hSq
      norm_num only at hSq
      exact hSq.trans (le_add_of_nonneg_right
        (show 0 ≤ (r ^ 2) ^ 2 * ‖Z y‖ ^ 2 by positivity))
  have hInt := integral_mono ((hV.integrable_norm_pow two_ne_zero).const_mul ((r ^ 2) ^ 2))
    (((hM.integrable_norm_pow two_ne_zero).const_mul 4).add
      ((hZ.integrable_norm_pow two_ne_zero).const_mul ((r ^ 2) ^ 2))) hPoint
  simp only [Pi.add_apply, integral_const_mul] at hInt
  rw [integral_add ((hM.integrable_norm_pow two_ne_zero).const_mul 4)
    ((hZ.integrable_norm_pow two_ne_zero).const_mul ((r ^ 2) ^ 2)),
    integral_const_mul, integral_const_mul] at hInt
  have hExp : r ^ 2 * Real.exp (-a * r) ≤ P := by
    rw [neg_mul]
    have H := mul_le_mul_of_nonneg_right (hp r hr.le) (Real.exp_pos (-(a*r))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at H
    exact H
  have hTail' : r ^ 2 * Real.sqrt (∫ y, ‖Z y‖ ^ 2) ≤ H * P := by
    calc
      _ ≤ r ^ 2 * (H * Real.exp (-a * r)) := mul_le_mul_of_nonneg_left hTail (sq_nonneg _)
      _ = H * (r ^ 2 * Real.exp (-a * r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hH
  have hTailSq : (r ^ 2) ^ 2 * (∫ y, ‖Z y‖ ^ 2) ≤ (H * P) ^ 2 := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2 * Real.sqrt (∫ y, ‖Z y‖ ^ 2)) hTail' 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at H
  have hAll : (r ^ 2) ^ 2 * (∫ y, ‖V y‖ ^ 2) ≤ (4 * K + (H * P) ^ 2) * D ^ 2 := by
    refine hInt.trans ?_
    have hLean : (H * P) ^ 2 ≤ (H * P) ^ 2 * D ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hD1)
    nlinarith only [hMoment, hTailSq, hLean, show K = 3 * (2 * M₀ + 9) from rfl]
  refine ⟨hV, (le_div_iff₀ (sq_pos_of_pos hr)).mpr ?_⟩
  have h := Real.sqrt_le_sqrt hAll
  rw [Real.sqrt_mul (sq_nonneg (r ^ 2)), Real.sqrt_sq (sq_nonneg _),
    Real.sqrt_mul (by positivity : 0 ≤ 4 * K + (H * P) ^ 2),
    Real.sqrt_sq (zero_le_one.trans hD1)] at h
  exact (mul_comm _ _).le.trans h

private theorem realPart_projection_bound {V U : Config 2 → ℂ}
    (hV : MemLp V 2 volume) (hU : MemLp U 2 volume) :
    ‖∫ y, (V y).re • U y‖ ≤ Real.sqrt (∫ y, ‖V y‖ ^ 2) * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
  have hR : MemLp (fun y => (V y).re) 2 volume := Complex.reCLM.comp_memLp' hV
  have hVU : Integrable fun y => ‖V y‖ * ‖U y‖ := L2Limit.integrable_smul hV.norm hU.norm
  have hRU := (L2Limit.integrable_smul hR hU).norm
  have hI := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config 2)))
    Real.HolderConjugate.two_two (f := fun y => ‖V y‖) (g := fun y => ‖U y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using hV.norm) (by simpa using hU.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hI
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hRU hVU fun y => ?_).trans hI)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

/-- The source of the exact weak equation for the actual projected up-tag
wave has size `C * D / r²` times the spin-summed normalized neutral L² mass.
The common gauge and the ion are the ones in the projected weak equation. -/
theorem equilateralIon_uniformNormalizedSource :
    ∃ D₀ C : ℝ, 1 ≤ D₀ ∧ 0 ≤ C ∧
      ∀ D ≥ D₀, ∀ (mol : EquilateralTrimer D), (∀ k, ‖mol.position k‖ ≤ D) →
      ∀ (e : Division 3 1 2) (neutral : State mol.molecule 3) (ion : State mol.molecule 2),
      ion.IsGround → ∀ w : Config 1 → ℝ,
      ∀ᵐ X : Config 1, 24 * D + 1548 ≤ ‖pos X 0‖ →
        ‖normalizedProjectedUpSource e neutral ion w X‖ ≤
          (C * D / ‖pos X 0‖ ^ 2) *
            ∑ σ : Spins 2, Real.sqrt (∫ y, ‖normalizedUpGroundFiber e neutral w σ X y‖ ^ 2) := by
  classical
  obtain ⟨D₀, C, hD₀, hC, hMul⟩ := equilateralIon_uniformMonopoleL2
  refine ⟨D₀, 2 * C, hD₀, by positivity, fun D hD mol hNuc e neutral ion hi w => ?_⟩
  have hQ := equilateral_charge mol
  have hBind : groundEnergy mol.molecule 2 < groundEnergy mol.molecule 1 :=
    groundEnergy_strictBinding mol.molecule 1 (by
      change ((1 : ℕ) : ℝ) < totalCharge mol.molecule
      rw [hQ]
      norm_num)
  have hSlice : ∀ᵐ X : Config 1, ∀ σ : Spins 2,
      MemLp (normalizedUpGroundFiber e neutral w σ X) 2 volume := by
    rw [ae_all_iff]
    intro σ
    filter_upwards [(neutral.hasH1Gradient (e.joinSpin (fun _ => 0, σ))).slice e]
      with X hX
    exact hX.memLp.const_smul (Real.sqrt 3 / w X)
  filter_upwards [normalizedProjectedUpSource_eq hQ e neutral w hi hBind, hSlice]
    with X hEq hX
  intro hR
  have hD1 := hD₀.trans hD
  have hr : 1 ≤ ‖pos X 0‖ := by linarith only [hD1, hR]
  have hN (k : Fin mol.molecule.numNuclei) : ‖mol.molecule.position k‖ ≤ ‖pos X 0‖ / 2 := by
    have h := hNuc k
    change ‖mol.position k‖ ≤ _
    linarith only [h, hR, hD1]
  rw [hEq hr hN]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  let U := normalizedUpGroundFiber e neutral w σ X
  let V := fun y => (mol.molecule.tagEnergy X y + 1 / ‖pos X 0‖) • ion.ψ σ y
  have hV := hMul D hD mol hNuc ion hi σ X hR
  have hBound := (realPart_projection_bound hV.1 (hX σ)).trans
    (mul_le_mul_of_nonneg_right hV.2 (Real.sqrt_nonneg (∫ y, ‖U y‖ ^ 2)))
  have hPoint (y : Config 2) :
      (V y).re = (ion.ψ σ y).re * (mol.molecule.tagEnergy X y + 1 / ‖pos X 0‖) := by
    unfold V
    rw [Complex.real_smul]
    rw [Complex.mul_re]
    simp
    ring
  change ‖(2 : ℝ) • ∫ y, ((ion.ψ σ y).re *
    (mol.molecule.tagEnergy X y + 1 / ‖pos X 0‖)) • U y‖ ≤ _
  simp only [← hPoint, norm_smul (2 : ℝ), Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq (by ring)

end MolecularGround.Fractional.ReciprocalCrossing
