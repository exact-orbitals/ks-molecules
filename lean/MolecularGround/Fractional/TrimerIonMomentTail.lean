module

public import MolecularGround.Fractional.TrimerTaggedMonopole
public import MolecularGround.Fractional.TrimerTaggedRate
public import MolecularGround.Analysis.StretchedSolution
public import MolecularGround.Analysis.Mixture
public import MolecularGround.Analysis.WeightedInequality

/-! The far projected monopole bound with the Hardy derivative on the actual ionic state. -/

open MeasureTheory Set
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The actual bound ion admits a smooth exponential weight in H¹.
One exponent works for every spin component of this same state. -/
theorem ionWeightedH1 {mol : Molecule} {ion : State mol 2}
    (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1) :
    ∃ b > 0, ∀ σ : Spins 2, ∃ g, HasH1Gradient
      (fun y => Real.exp (b * roundLength y) • ion.ψ σ y) g := by
  have h := binding localCompactness mol 1 hStrict
  obtain ⟨b, hb, hDecay⟩ := h.2.2.2
  let F : Config 2 → ℝ := fun y => b * roundLength y
  have hF : ContDiff ℝ ∞ F := contDiff_mul_roundLength b
  have hD (y : Config 2) : ∑ i, partialDeriv i F y ^ 2 ≤ b ^ 2 := by
    simp only [F, partialDeriv_mul_roundLength, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg b) (sum_partialDeriv_roundLength_sq_le y)
  obtain ⟨C, -, hE⟩ := exists_weighted_energy_solution mol 2 ion.energy (b ^ 2)
  refine ⟨b, hb, fun σ => ?_⟩
  let g := ion.grad σ
  have hg : IsH2Solution mol ion.energy (ion.ψ σ) g :=
    (ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      ion.equation hi.2.le hi.excess_eq_zero σ hη
  have hL : MemLp (fun y => Real.exp (F y) • ion.ψ σ y) 2 volume := by
    refine ((hDecay ion hi σ).const_smul (Real.exp b)).mono
      ((Real.continuous_exp.comp hF.continuous).aestronglyMeasurable.smul
        (ion.hasH1Gradient σ).memLp.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Pi.smul_apply, smul_smul, ← Real.exp_add, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by
        dsimp only [F]
        nlinarith only [mul_le_mul_of_nonneg_left (roundLength_le y) hb.le])) (norm_nonneg _)
  exact ⟨_, (hE (ion.ψ σ) g hg F hF hD hL).1⟩

/-- Translated Hardy on the exponentially weighted ion yields an inverse-square
bound in the full spectator L² norm of the monopole removed Coulomb multiplier.
The constant is fixed for the chosen molecule and ion before varying the tag. -/
theorem ionMonopole_mulL2 {mol : Molecule} (hCharge : totalCharge mol = 3)
    {ion : State mol 2} (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1)
    (σ : Spins 2) :
    ∃ C ≥ 0, ∀ X : Config 1, 1 ≤ ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      let r := ‖pos X 0‖
      let V := fun y => (ion.ψ σ y).re * (mol.tagEnergy X y + 1 / r)
      MemLp V 2 volume ∧ Real.sqrt (∫ y, ‖V y‖ ^ 2) ≤ C / r ^ 2 := by
  obtain ⟨b, hb, hW⟩ := ionWeightedH1 hi hStrict
  obtain ⟨g, hg⟩ := hW σ
  obtain ⟨P, hP, hPow⟩ := exists_pow_le_exp 2 (half_pos hb)
  let W : Config 2 → ℂ := fun y => Real.exp (b * roundLength y) • ion.ψ σ y
  let M : Config 2 → ℝ := fun y => ((∑ j : Fin 2, ‖pos y j‖) +
    ∑ a, mol.charge a * ‖mol.position a‖) * (ion.ψ σ y).re
  let H : ℝ := 12 * (∑ j : Fin 2, ∑ i : Fin 3, ∫ y, ‖g (j, i) y‖ ^ 2) +
    3 * 7 ^ 2 * (∫ y, ‖W y‖ ^ 2)
  let C : ℝ := Real.sqrt (2 * (4 * (∫ y, ‖M y‖ ^ 2) + P ^ 2 * H))
  have hM : MemLp M 2 volume := ionMonopole_moment hi hStrict σ
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨C, Real.sqrt_nonneg _, fun X hr hNuc => ?_⟩
  let r := ‖pos X 0‖
  let A : Config 2 → ℝ := fun y => mol.tagEnergy X y + 1 / r
  let V : Config 2 → ℝ := fun y => (ion.ψ σ y).re * A y
  let Z : Config 2 → ℂ := fun y => A y • W y
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hA := tagMonopole_hardy hCharge X hr₀ hNuc hg
  have hZ : MemLp Z 2 volume := hA.1
  have hZsq : (∫ y, ‖Z y‖ ^ 2) ≤ H := by
    refine hA.2.trans ?_
    dsimp only [H]
    gcongr
    exact div_le_self (by norm_num) hr
  have hBound (y : Config 2) : r ^ 2 * ‖V y‖ ≤ 2 * ‖M y‖ + P * ‖Z y‖ := by
    by_cases hs : ∀ j : Fin 2, ‖pos y j‖ ≤ r / 2
    · have hB : |A y| ≤ 2 * ((∑ j : Fin 2, ‖pos y j‖) +
          ∑ a, mol.charge a * ‖mol.position a‖) / r ^ 2 :=
        tagEnergy_nearMonopole hCharge X y hr₀ hNuc hs
      have hm : 0 ≤ (∑ j : Fin 2, ‖pos y j‖) + ∑ a, mol.charge a * ‖mol.position a‖ := by
        exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.sum_nonneg fun a _ => mul_nonneg (mol.charge_pos a).le (norm_nonneg _))
      have hB' := (le_div_iff₀ (sq_pos_of_pos hr₀)).mp hB
      dsimp only [V, M]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
      nlinarith only [mul_le_mul_of_nonneg_left hB' (abs_nonneg (ion.ψ σ y).re),
        mul_nonneg hP (norm_nonneg (Z y))]
    · push Not at hs
      obtain ⟨j, hJ⟩ := hs
      have hrad : r / 2 ≤ roundLength y :=
        hJ.le.trans ((norm_pos_le y j).trans (norm_le_roundLength y))
      have hp : r ^ 2 ≤ P * Real.exp (b * roundLength y) := by
        have hp' := hPow r hr₀.le
        rw [show b / 2 * r = b * (r / 2) by ring] at hp'
        exact hp'.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrad hb.le)) hP)
      calc
        _ ≤ r ^ 2 * (‖ion.ψ σ y‖ * |A y|) := by
          dsimp only [V]
          rw [Real.norm_eq_abs, abs_mul]
          gcongr
          exact Complex.abs_re_le_norm _
        _ ≤ (P * Real.exp (b * roundLength y)) * (‖ion.ψ σ y‖ * |A y|) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = P * ‖Z y‖ := by
          simp only [Z, W, norm_smul, Real.norm_eq_abs, Real.abs_exp]
          ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hMaj : MemLp (fun y => (2 * ‖M y‖ + P * ‖Z y‖) / r ^ 2) 2 volume := by
    have hL := ((hM.norm.const_mul 2).add (hZ.norm.const_mul P)).const_mul (r ^ 2)⁻¹
    refine hL.ae_eq (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply, div_eq_mul_inv]
    ring
  have hV : MemLp V 2 volume := by
    have hMeas : Measurable A := by
      unfold A Molecule.tagEnergy
      refine Measurable.add (Measurable.add ?_ measurable_const) measurable_const
      refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ measurable_const
      exact Finset.measurable_sum _ fun j _ => measurable_const.div
        (measurable_const.sub (continuous_pos j).measurable).norm
    refine hMaj.mono ((Complex.reCLM.comp_memLp' (ion.hasH1Gradient σ).memLp).aestronglyMeasurable.mul
      hMeas.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    change ‖V y‖ ≤ ‖(2 * ‖M y‖ + P * ‖Z y‖) / r ^ 2‖
    have hN : 0 ≤ (2 * ‖M y‖ + P * ‖Z y‖) / r ^ 2 :=
      div_nonneg (add_nonneg (by positivity) (mul_nonneg hP (norm_nonneg _))) (sq_nonneg r)
    rw [Real.norm_of_nonneg hN]
    exact (le_div_iff₀ (sq_pos_of_pos hr₀)).mpr ((mul_comm _ _).le.trans (hBound y))
  refine ⟨hV, ?_⟩
  have hI := (hV.integrable_norm_pow two_ne_zero).const_mul ((r ^ 2) ^ 2)
  have hI' := (((hM.integrable_norm_pow two_ne_zero).const_mul 4).add
    ((hZ.integrable_norm_pow two_ne_zero).const_mul (P ^ 2))).const_mul 2
  have hIneq := integral_mono hI hI' (fun y => by
    simp only [Pi.add_apply]
    have H₁ := pow_le_pow_left₀ (by positivity : 0 ≤ r ^ 2 * ‖V y‖) (hBound y) 2
    rw [mul_pow] at H₁
    exact H₁.trans (by nlinarith only [sq_nonneg (2 * ‖M y‖ - P * ‖Z y‖)]))
  simp only [integral_const_mul, Pi.add_apply] at hIneq
  rw [integral_add ((hM.integrable_norm_pow two_ne_zero).const_mul 4)
    ((hZ.integrable_norm_pow two_ne_zero).const_mul (P ^ 2)), integral_const_mul,
    integral_const_mul] at hIneq
  have hB : (r ^ 2) ^ 2 * (∫ y, ‖V y‖ ^ 2) ≤
      2 * (4 * (∫ y, ‖M y‖ ^ 2) + P ^ 2 * H) :=
    hIneq.trans (by gcongr)
  apply (le_div_iff₀ (sq_pos_of_pos hr₀)).mpr
  have hS := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_mul (by positivity : 0 ≤ (r ^ 2) ^ 2), Real.sqrt_sq (by positivity)] at hS
  rw [mul_comm]
  exact hS

/-- The same ion bounds the signed projection against any L² neutral
tagged slice. In particular the neutral spectator gradient can be omitted. -/
theorem ionMonopole_projectionL2 {mol : Molecule} (hCharge : totalCharge mol = 3)
    {ion : State mol 2} (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1)
    (σ : Spins 2) :
    ∃ C ≥ 0, ∀ X : Config 1, 1 ≤ ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      ∀ U : Config 2 → ℂ, MemLp U 2 volume →
      let r := ‖pos X 0‖
      ‖∫ y, ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / r)) • U y‖ ≤
        C / r ^ 2 * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
  obtain ⟨C, hC, hB⟩ := ionMonopole_mulL2 hCharge hi hStrict σ
  refine ⟨C, hC, fun X hr hNuc U hU => ?_⟩
  obtain ⟨hV, hVbound⟩ := hB X hr hNuc
  let V : Config 2 → ℝ := fun y => (ion.ψ σ y).re * (mol.tagEnergy X y + 1 / ‖pos X 0‖)
  have hI := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config 2)))
    Real.HolderConjugate.two_two (f := fun y => ‖V y‖) (g := fun y => ‖U y‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) (by simpa [V] using hV.norm)
    (by simpa using hU.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hI
  change ‖∫ y, V y • U y‖ ≤ _
  calc
    _ ≤ ∫ y, ‖V y • U y‖ := norm_integral_le_integral_norm _
    _ ≤ Real.sqrt (∫ y, ‖V y‖ ^ 2) * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
      simpa only [norm_smul] using hI
    _ ≤ _ := mul_le_mul_of_nonneg_right hVbound (Real.sqrt_nonneg _)

/-- Source comparison on the real ionic projection of the actual normalized
up-tag wave, with only its normalized mass on the right. -/
theorem actualUpGroundFiberMonopole_massBound {mol : Molecule} (hCharge : totalCharge mol = 3)
    (e : Division 3 1 2) (neutral : State mol 3) (w : Config 1 → ℝ)
    {ion : State mol 2} (hi : ion.IsGround) (hStrict : groundEnergy mol 2 < groundEnergy mol 1)
    (σ : Spins 2) :
    ∃ C ≥ 0, ∀ᵐ X : Config 1, 1 ≤ ‖pos X 0‖ →
      (∀ a, ‖mol.position a‖ ≤ ‖pos X 0‖ / 2) →
      let r := ‖pos X 0‖
      let U := normalizedUpGroundFiber e neutral w σ X
      ‖∫ y, ((ion.ψ σ y).re * (mol.tagEnergy X y + 1 / r)) • U y‖ ≤
        C / r ^ 2 * Real.sqrt (∫ y, ‖U y‖ ^ 2) := by
  obtain ⟨C, hC, hB⟩ := ionMonopole_projectionL2 hCharge hi hStrict σ
  refine ⟨C, hC, ?_⟩
  filter_upwards [(neutral.hasH1Gradient (e.joinSpin (fun _ => 0, σ))).slice e] with X hX
  intro hr hNuc
  exact hB X hr hNuc _ (hX.memLp.const_smul (Real.sqrt 3 / w X))

end MolecularGround.Fractional.ReciprocalCrossing
