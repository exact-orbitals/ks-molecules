module

public import MolecularGround.Analysis.Interaction
public import MolecularGround.Analysis.FarWeight
public import MolecularGround.Analysis.NearlyIon

/-!
# The equation of the electrons that stay

Let `U = e^F v` with the weight `F = D|X| + f(X)`, where the derivatives of `f` are small, and let
`v` live where the electrons that leave are far away. Then `U` solves the equation of the electrons
that stay, with the energy `E + ½D²`, up to the source of `v`, the derivatives of `U` in the
positions `X`, and a small multiple of `U` (`exists_far_residual`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

lemma measurable_coulombEnergy (mol : Molecule) :
    Measurable (mol.coulombEnergy : Config n → ℝ) := by
  have h1 : ∀ j : Fin n, Measurable fun x : Config n => pos x j := fun j =>
    (continuous_pos j).measurable
  refine (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ =>
    measurable_const.div ((h1 j).dist measurable_const)).neg.add
      (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_)
  split_ifs
  · exact measurable_const.div ((h1 j).dist (h1 k))
  · exact measurable_const

/-- The first two derivatives of the weight far away. -/
lemma exists_farWeight_deriv (m : ℕ) {D : ℝ} (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f g : Config m → ℝ) (δ : ℝ) (X : Config m), 1 ≤ ‖X‖ → 0 ≤ δ → δ ≤ 1 →
      ContDiffOn ℝ ∞ f {0}ᶜ → ContDiff ℝ ∞ g → g =ᶠ[𝓝 X] radialWeight D 0 f →
      (∀ j ∈ Finset.Icc 1 4, ‖iteratedFDeriv ℝ j f X‖ ≤ δ * ‖X‖ ^ (1 - j : ℤ)) →
      ‖∇ g X‖ ≤ D + 1 ∧ |‖∇ g X‖ ^ 2 - D ^ 2| ≤ C * δ ∧ |Δ g X| ≤ C / ‖X‖ := by
  obtain ⟨C, hC, hb⟩ := exists_radialWeight_bound m D 0
  refine ⟨2 * D + 1 + Fintype.card (Fin m × Fin 3) * C, by positivity,
    fun f g δ X hX hδ0 hδ hf hg hfg hj => ?_⟩
  have hr0 : 0 < ‖X‖ := by linarith
  set N : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  -- The gradient.
  have h1 : ‖iteratedFDeriv ℝ 1 f X‖ ≤ δ := by simpa using hj 1 (by simp)
  have h2 : ‖fderiv ℝ g X - (D * ‖X‖⁻¹) • innerSL ℝ X‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ0 fun w => ?_
    have h3 := abs_fderiv_radialWeight_sub_le (D := D) (κ := 0) hr0 hf h1 w
    rw [abs_zero, zero_div, add_zero, ← hfg.fderiv_eq] at h3
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq (congrArg _ ?_)) h3
    simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have h3 : ‖(D * ‖X‖⁻¹) • innerSL ℝ X‖ = D := by
    rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ hr0.ne', mul_one]
  have h4 : |‖∇ g X‖ - D| ≤ δ := by
    have h5 := abs_norm_sub_norm_le (fderiv ℝ g X) ((D * ‖X‖⁻¹) • innerSL ℝ X)
    rw [h3] at h5
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact h5.trans h2
  have h5 := abs_le.1 h4
  have h6 := norm_nonneg (∇ g X)
  refine ⟨by linarith, ?_, ?_⟩
  · have h7 : ‖∇ g X‖ ^ 2 - D ^ 2 = (‖∇ g X‖ + D) * (‖∇ g X‖ - D) := by ring
    rw [h7, abs_mul, abs_of_nonneg (by linarith)]
    refine (mul_le_mul (by linarith : ‖∇ g X‖ + D ≤ 2 * D + 1) h4 (abs_nonneg _)
      (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ hδ0)
    have : 0 ≤ N * C := by positivity
    linarith
  · have h7 := hb f δ X hX hδ hf 2 (by simp) (hj 2 (by simp))
    rw [← (hfg.iteratedFDeriv ℝ 2).self_of_nhds] at h7
    refine (abs_laplacian_le_norm hg X).trans
      ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_)
    have h8 : ‖X‖ ^ (1 - (2 : ℕ) : ℤ) = 1 / ‖X‖ := by
      rw [show (1 - (2 : ℕ) : ℤ) = -1 by norm_num, zpow_neg_one, one_div]
    rw [h8, ← mul_assoc, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    rw [← hN]
    linarith

/-- The algebra of the residual. -/
lemma residual_eq (mol : Molecule) (e : Division n m q) (E D : ℝ) {F : Config n → ℝ}
    (hF : ContDiff ℝ ∞ F) (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ)
    (x : Config n) :
    e.residual mol (E + 1 / 2 * D ^ 2) (fun x => Real.exp (F x) • v x)
        (fun x => Real.exp (F x) • lv x +
          (2 : ℝ) • ∑ i, partialDeriv i (fun x => Real.exp (F x)) x • dv i x +
            Δ (fun x => Real.exp (F x)) x • v x) x =
      Real.exp (F x) • mol.shifted E v lv x -
        ∑ i, partialDeriv i F x • weightedGradient F v dv i x +
        (1 / 2 * (∑ i, partialDeriv i F x ^ 2 - D ^ 2) - 1 / 2 * Δ F x -
          (mol.coulombEnergy x - mol.coulombEnergy (e.staying x))) • Real.exp (F x) • v x := by
  have h1 : ∑ i, partialDeriv i F x • weightedGradient F v dv i x =
      (∑ i, partialDeriv i (fun x => Real.exp (F x)) x • dv i x) +
        ((∑ i, partialDeriv i F x ^ 2) * Real.exp (F x)) • v x := by
    rw [Finset.sum_mul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [weightedGradient, partialDeriv_exp (hF.differentiable (by simp) x)]
    module
  rw [h1, Division.residual, Molecule.shifted, laplacian_exp hF]
  module

/-- **The equation of the electrons that stay.** -/
theorem exists_far_residual (mol : Molecule) (e : Division n m q) {c a D : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) (hD : 0 ≤ D) : ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E δ R : ℝ) (f g : Config m → ℝ) (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ),
      0 < δ → δ ≤ 1 → R₀ ≤ R → ContDiffOn ℝ ∞ f {0}ᶜ → ContDiff ℝ ∞ g →
      (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D 0 f) → HasH2Laplacian v dv lv →
      (∀ x ∉ farRegion e c a δ R f, v x = 0) →
      MemLp (fun x => Real.exp (g (e.leaving x)) • v x) 2 volume →
      MemLp (fun x => Real.exp (g (e.leaving x)) • mol.shifted E v lv x) 2 volume →
      ∃ lU, HasH2Laplacian (fun x => Real.exp (g (e.leaving x)) • v x)
          (weightedGradient (fun x => g (e.leaving x)) v dv) lU ∧
        MemLp (e.residual mol (E + 1 / 2 * D ^ 2)
          (fun x => Real.exp (g (e.leaving x)) • v x) lU) 2 volume ∧
        ∫ x, ‖e.residual mol (E + 1 / 2 * D ^ 2)
          (fun x => Real.exp (g (e.leaving x)) • v x) lU x‖ ^ 2 ≤
          C * ((∫ x, ‖Real.exp (g (e.leaving x)) • mol.shifted E v lv x‖ ^ 2) +
            (∑ p : Fin m × Fin 3,
              ∫ x, ‖weightedGradient (fun x => g (e.leaving x)) v dv (e (.inl p.1), p.2) x‖ ^ 2) +
            (δ + 1 / R) * ∫ x, ‖Real.exp (g (e.leaving x)) • v x‖ ^ 2) := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hint⟩ := exists_interaction_le mol e hc ha
  obtain ⟨C₂, hC₂, hder⟩ := exists_farWeight_deriv m hD
  set N : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set B : ℝ := 2 * C₂ + C₁ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max 1 R₁, le_max_left _ _, 3 + 3 * (N * (D + 1) ^ 2) + 6 * B ^ 2, by positivity,
    fun E δ R f g v lv dv hδ0 hδ hR hf hg hfg h hv hU hS => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  set s := farRegion e c a δ R f with hs
  have hsc : IsClosed s := isClosed_farRegion e c a δ hR0 hf
  set F : Config n → ℝ := fun x => g (e.leaving x) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_leaving hg
  set U : Config n → ℂ := fun x => Real.exp (F x) • v x with hUdef
  -- The derivatives of the weight.
  have hsum : ∀ x, ∑ i, partialDeriv i F x ^ 2 = ‖∇ g (e.leaving x)‖ ^ 2 := by
    intro x
    rw [e.sum_coordinates, ← sum_partialDeriv_sq]
    simp only [hF, e.partialDeriv_leaving_inl hg, e.partialDeriv_leaving_inr hg]
    simp
  have hreg : ∀ x ∈ s, 1 ≤ ‖e.leaving x‖ ∧ ‖∇ g (e.leaving x)‖ ≤ D + 1 ∧
      |‖∇ g (e.leaving x)‖ ^ 2 - D ^ 2| ≤ C₂ * δ ∧ |Δ F x| ≤ C₂ / R ∧
      |mol.coulombEnergy x - mol.coulombEnergy (e.staying x)| ≤ C₁ / R := by
    intro x hx
    have h1 : 1 ≤ ‖e.leaving x‖ := hR1.trans hx.1
    obtain ⟨h2, h3, h4⟩ := hder f g δ _ h1 hδ0.le hδ hf hg (hfg _ hx.1) hx.2.2.2.2
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [e.laplacian_leaving hg]
      exact h4.trans (div_le_div_of_nonneg_left hC₂ hR0 hx.1)
    · exact (hint x (((le_max_right _ _).trans hR).trans hx.1) hx.2.1 hx.2.2.1 hx.2.2.2.1).trans
        (div_le_div_of_nonneg_left hC₁ hR0 hx.1)
  have hpart : ∀ x ∈ s, ∀ i, |partialDeriv i F x| ≤ D + 1 := by
    intro x hx i
    have h1 : partialDeriv i F x ^ 2 ≤ (D + 1) ^ 2 := by
      refine (Finset.single_le_sum (f := fun i => partialDeriv i F x ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans ?_
      rw [hsum]
      exact pow_le_pow_left₀ (norm_nonneg _) (hreg x hx).2.1 2
    exact abs_le_of_sq_le_sq h1 (by linarith)
  have hU0 : ∀ x ∉ s, U x = 0 := fun x hx => by simp only [hUdef, hv x hx, smul_zero]
  have hz := ae_weightedGradient_eq_zero F h.hasH1Gradient hsc hv
  have hz' := ae_shifted_eq_zero (mol := mol) (E := E) h hsc hv
  -- The function is in `H¹`.
  obtain ⟨_, _, hen⟩ := exists_weighted_energy mol n E ((D + 1) ^ 2)
  obtain ⟨hH, -⟩ := hen v lv dv h F hFs (fun x hx => by
    rw [hsum]
    exact pow_le_pow_left₀ (norm_nonneg _) (hreg x (by_contra fun h => hx (hv x h))).2.1 2) hU hS
  -- The function is in `H²`.
  have hda : ∀ i x, Real.exp (F x) • dv i x + partialDeriv i (fun x => Real.exp (F x)) x • v x =
      weightedGradient F v dv i x := fun i x => by
    rw [partialDeriv_exp (hFs.differentiable (by simp) x), weightedGradient, smul_add, smul_smul]
  set lU : Config n → ℂ := fun x => Real.exp (F x) • lv x +
    (2 : ℝ) • ∑ i, partialDeriv i (fun x => Real.exp (F x)) x • dv i x +
      Δ (fun x => Real.exp (F x)) x • v x with hlU
  have hres := residual_eq mol e E D hFs v lv dv
  have kG : ∀ i, MemLp (fun x => partialDeriv i F x • weightedGradient F v dv i x) 2 volume := by
    intro i
    refine ((hH.memLp_gradient i).const_smul (D + 1)).mono
      ((contDiff_partialDeriv hFs i).continuous.aestronglyMeasurable.smul
        (hH.memLp_gradient i).aestronglyMeasurable) ?_
    filter_upwards [hz] with x hx
    rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
    by_cases hxs : x ∈ s
    · exact mul_le_mul_of_nonneg_right (hpart x hxs i) (norm_nonneg _)
    · rw [hx hxs i, norm_zero, mul_zero, mul_zero]
  have hbdd : ∀ {b : Config n → ℝ} {K : ℝ}, Measurable b → 0 ≤ K → (∀ x ∈ s, |b x| ≤ K) →
      MemLp (fun x => b x • U x) 2 volume := by
    intro b K hb hK hbK
    refine (hU.const_smul K).mono (hb.aestronglyMeasurable.smul hU.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    change ‖b x • U x‖ ≤ ‖K • U x‖
    rw [norm_smul (b x), norm_smul K, Real.norm_eq_abs, Real.norm_of_nonneg hK]
    by_cases hxs : x ∈ s
    · exact mul_le_mul_of_nonneg_right (hbK x hxs) (norm_nonneg _)
    · rw [hU0 x hxs, norm_zero, mul_zero, mul_zero]
  have mW : Measurable fun x : Config n =>
      mol.coulombEnergy x - mol.coulombEnergy (e.staying x) :=
    (measurable_coulombEnergy mol).sub
      ((measurable_coulombEnergy mol).comp e.continuous_staying.measurable)
  set coef : Config n → ℝ := fun x => 1 / 2 * (∑ i, partialDeriv i F x ^ 2 - D ^ 2) -
    1 / 2 * Δ F x - (mol.coulombEnergy x - mol.coulombEnergy (e.staying x)) with hcoef
  have mcoef : Measurable coef := by
    have h1 : Continuous fun x => ∑ i, partialDeriv i F x ^ 2 :=
      continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hFs i).continuous.pow 2
    exact ((((h1.sub continuous_const).const_mul _).sub
      ((contDiff_laplacian hFs).continuous.const_mul _)).measurable).sub mW
  have hδR : 0 ≤ δ + 1 / R := by positivity
  have hcoefb : ∀ x ∈ s, |coef x| ≤ B * (δ + 1 / R) := by
    intro x hx
    obtain ⟨-, -, h1, h2, h3⟩ := hreg x hx
    rw [← hsum] at h1
    have h4 : 0 ≤ C₂ / R := by positivity
    have h5 : 0 ≤ C₁ * δ := by positivity
    have h6 : 0 ≤ C₂ * δ := by positivity
    have h7 : B * (δ + 1 / R) = 2 * (C₂ * δ) + C₁ * δ + 2 * (C₂ / R) + C₁ / R := by
      rw [hB]
      ring
    rw [h7]
    simp only [hcoef]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  have kc : MemLp (fun x => coef x • U x) 2 volume := hbdd mcoef (by positivity) hcoefb
  have kP : MemLp (fun x => (mol.coulombEnergy x - mol.coulombEnergy (e.staying x)) • U x) 2
      volume := hbdd mW (by positivity) fun x hx => (hreg x hx).2.2.2.2
  have kR : MemLp (e.residual mol (E + 1 / 2 * D ^ 2) U lU) 2 volume := by
    refine ((hS.sub (memLp_finsetSum Finset.univ fun i _ => kG i)).add kc).ae_eq
      (ae_of_all _ fun x => ?_)
    exact (hres x).symm
  have kl : MemLp lU 2 volume := by
    have h1 := (((hH.memLp_coulombEnergy_smul (mol := mol)).sub kP).sub
      (hU.const_smul (E + 1 / 2 * D ^ 2))).sub kR
    refine (h1.const_smul (2 : ℝ)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, Division.residual, hUdef]
    module
  have hH2 : HasH2Laplacian U (weightedGradient F v dv) lU := by
    have h1 := h.smul_of_memLp (a := fun x => Real.exp (F x)) (Real.contDiff_exp.comp hFs) hU
      (fun i => by simpa only [hda] using hH.memLp_gradient i) kl
    simpa only [hda] using h1
  refine ⟨lU, hH2, kR, ?_⟩
  -- The bound.
  have iG : ∀ p : Fin m × Fin 3, Integrable fun x =>
      ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 := fun p =>
    (hH.memLp_gradient _).integrable_norm_pow two_ne_zero
  have iS := hS.integrable_norm_pow two_ne_zero
  have iU := hU.integrable_norm_pow two_ne_zero
  have main : ∀ᵐ x, ‖e.residual mol (E + 1 / 2 * D ^ 2) U lU x‖ ^ 2 ≤
      3 * ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2 + 3 * (N * (D + 1) ^ 2) *
        (∑ p : Fin m × Fin 3, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2) +
        6 * B ^ 2 * (δ + 1 / R) * ‖U x‖ ^ 2 := by
    filter_upwards [hz, hz'] with x h1 h2
    have h3 : e.residual mol (E + 1 / 2 * D ^ 2) U lU x = _ := hres x
    by_cases hx : x ∈ s
    swap
    · rw [h3, h2 hx, hv x hx]
      simp [h1 hx, hU0 x hx]
    have h4 : ∑ i, partialDeriv i F x • weightedGradient F v dv i x =
        ∑ p : Fin m × Fin 3, partialDeriv (e (.inl p.1), p.2) F x •
          weightedGradient F v dv (e (.inl p.1), p.2) x := by
      rw [e.sum_coordinates]
      simp only [hF, e.partialDeriv_leaving_inr hg, zero_smul, Finset.sum_const_zero, add_zero]
    have h5 : ‖∑ i, partialDeriv i F x • weightedGradient F v dv i x‖ ^ 2 ≤
        N * (D + 1) ^ 2 *
          ∑ p : Fin m × Fin 3, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 := by
      rw [h4]
      refine (sq_norm_sum_le _).trans ?_
      rw [← hN, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hpart x hx _) 2)
        (sq_nonneg _)
    have h6 : ‖coef x • U x‖ ^ 2 ≤ 2 * B ^ 2 * (δ + 1 / R) * ‖U x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h7 := pow_le_pow_left₀ (abs_nonneg _) (hcoefb x hx) 2
      have h8 : 1 / R ≤ 1 := (div_le_one hR0).2 hR1
      have h9 : (δ + 1 / R) ^ 2 ≤ 2 * (δ + 1 / R) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg B)]
    have h7 : ∀ a b c : ℂ, ‖a - b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
      intro a b c
      have h8 := (norm_add_le (a - b) c).trans (add_le_add_left (norm_sub_le a b) _)
      have h9 := pow_le_pow_left₀ (norm_nonneg _) h8 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
    have h8 := h7 (Real.exp (F x) • mol.shifted E v lv x)
      (∑ i, partialDeriv i F x • weightedGradient F v dv i x) (coef x • U x)
    rw [h3]
    refine h8.trans ?_
    linarith
  have iSG := integrable_finsetSum Finset.univ fun (p : Fin m × Fin 3) _ => iG p
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (((iS.const_mul 3).add
    (iSG.const_mul (3 * (N * (D + 1) ^ 2)))).add (iU.const_mul (6 * B ^ 2 * (δ + 1 / R))))
      main).trans ?_
  refine (le_of_eq ((integral_add ((iS.const_mul 3).add
    (iSG.const_mul (3 * (N * (D + 1) ^ 2)))) (iU.const_mul (6 * B ^ 2 * (δ + 1 / R)))).trans
      (congrArg₂ (· + ·) (integral_add (iS.const_mul 3)
        (iSG.const_mul (3 * (N * (D + 1) ^ 2)))) rfl))).trans ?_
  simp only [integral_const_mul]
  rw [integral_finsetSum _ fun p _ => iG p]
  have j1 : 0 ≤ ∫ x, ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have j2 : 0 ≤ ∑ p : Fin m × Fin 3,
      ∫ x, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => integral_nonneg fun _ => sq_nonneg _
  have j3 : 0 ≤ (δ + 1 / R) * ∫ x, ‖U x‖ ^ 2 :=
    mul_nonneg hδR (integral_nonneg fun _ => sq_nonneg _)
  have j4 : 0 ≤ 3 * (N * (D + 1) ^ 2) := by positivity
  have j5 : 0 ≤ 6 * B ^ 2 := by positivity
  generalize (∫ x, ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2) = I1 at *
  generalize (∑ p : Fin m × Fin 3,
    ∫ x, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2) = I2 at *
  rw [mul_assoc (6 * B ^ 2)]
  generalize ((δ + 1 / R) * ∫ x, ‖U x‖ ^ 2) = I3 at *
  generalize 3 * (N * (D + 1) ^ 2) = k1 at *
  generalize 6 * B ^ 2 = k2 at *
  nlinarith [mul_nonneg j4 j1, mul_nonneg j4 j3, mul_nonneg j5 j1, mul_nonneg j5 j2]

end MolecularGround
