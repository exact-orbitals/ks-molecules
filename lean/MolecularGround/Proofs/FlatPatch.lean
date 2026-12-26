module

public import MolecularGround.Proofs.PatchEstimates
public import MolecularGround.Analysis.FlatComponents
public import MolecularGround.Analysis.FlatDerivativeBounds

/-!
# The flat estimate over a cone

Let `v` live over a compact set of directions, at distances `|X| ≥ R`, and where the electrons that
stay are nearer than `a|X|`. The weight is `exp(D|X| + f(X))`, where `f` is the exponent of the flat
estimate. The estimates for one patch, the components along the solutions of the equation of the
electrons that stay, and the flat estimate for each component bound `v` with this weight by
`(H_n - E) v` (`exists_flat_cone_estimate`). The interaction with the electrons that leave is
`O(1/|X|)`, and a large power of `|X|` in the weight absorbs it.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The derivatives of the exponent are small if `B/R` and `σ` are small. -/
lemma exists_flatExponent_deriv_le {η : Config m → ℝ} (hη : IsFlatAngularWeight η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B σ R : ℝ, 0 ≤ B → 0 ≤ σ → 0 < R → ∀ j ∈ Finset.Icc 1 4,
      ∀ X : Config m, R ≤ ‖X‖ → ‖iteratedFDeriv ℝ j (flatExponent 0 B σ R η) X‖ ≤
        C * (B / R + σ) * ‖X‖ ^ (1 - j : ℤ) := by
  choose! C hC h using fun (j : ℕ) (hj : j ≠ 0) => flatExponent_derivative_le hη j hj
  have hC' : ∀ j ∈ Finset.Icc 1 4, 0 ≤ C j := fun j hj =>
    hC j (by have := (Finset.mem_Icc.1 hj).1; lia)
  refine ⟨∑ j ∈ Finset.Icc 1 4, C j, Finset.sum_nonneg hC', fun B σ R hB hσ hR j hj X hX => ?_⟩
  have h1 := h j (by have := (Finset.mem_Icc.1 hj).1; lia) 0 B σ R hB hσ hR X hX
  rw [abs_zero, zero_add] at h1
  have h2 : ‖X‖ ^ (1 - (j : ℝ)) = ‖X‖ ^ (1 - j : ℤ) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum hC' hj) (by positivity)) (zpow_nonneg (norm_nonneg _) _))

private lemma flat_cone_algebra {M S V G T A K C c Φ B W ε : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hΦ : 0 ≤ Φ) (hB : 0 < B)
    (hBK : 8 * K * Φ * (W ^ 2 + 1) / c ≤ B) (hε : ε ≤ 1 / (16 * (K * C + 1)))
    (h1 : M ≤ K * (A + T + G) + 1 / (4 * (C + 1)) * V) (h2 : V ≤ C * (M + S))
    (h3 : G ≤ C * (ε * M + S)) (h4 : T ≤ C * (ε * M + S))
    (h5 : c * B * A ≤ Φ * (2 * S + 2 * W ^ 2 * M)) : M ≤ (3 + 8 * (K * C)) * S := by
  have hP : 0 ≤ K * C := mul_nonneg hK hC
  -- The components.
  have a1 : K * A ≤ 1 / 4 * (S + M) := by
    have b1 : 8 * K * Φ * (W ^ 2 + 1) ≤ c * B := by
      rw [div_le_iff₀ hc] at hBK
      linarith
    have b2 : 0 < c * B := mul_pos hc hB
    refine le_of_mul_le_mul_left ?_ b2
    have b3 := mul_le_mul_of_nonneg_left h5 hK
    have b4 := mul_le_mul_of_nonneg_right b1 (add_nonneg hS hM)
    have b5 : 0 ≤ K * Φ := mul_nonneg hK hΦ
    have b6 : 0 ≤ K * Φ * (W ^ 2 * S) := by positivity
    have b7 : 0 ≤ K * Φ * M := by positivity
    nlinarith
  -- The residual and the slow derivatives.
  have a2 : K * (C * (ε * M + S)) ≤ 1 / 16 * M + K * C * S := by
    have b1 : K * C * ε ≤ 1 / 16 := by
      refine (mul_le_mul_of_nonneg_left hε hP).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right b1 hM]
  have a3 := mul_le_mul_of_nonneg_left h3 hK
  have a4 := mul_le_mul_of_nonneg_left h4 hK
  have a5 : 1 / (4 * (C + 1)) * V ≤ 1 / 4 * (M + S) := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hM hS)
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith [mul_nonneg hP hS]

/-- **The flat estimate over a cone.** -/
theorem exists_flat_cone_estimate (hS : StayingEstimate) (hV : SlowVariation)
    (hLC : LocalCompactness) (mol : Molecule) (e : Division n m q) (E : ℝ) {D : ℝ}
    {𝒞 K : Set (Config m)} (hm : 1 ≤ m) (hD : 0 < D) (h𝒞 : IsDirectionCone 𝒞) (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) {lam : ℝ} (hlam : 0 < lam) {κ : Type*} [Fintype κ] {φ : κ → Config q → ℝ}
    (hφ : IsSolutionBasis mol (E + 1 / 2 * D ^ 2) φ) :
    ∃ a > 0, ∀ η : Config m → ℝ, IsFlatAngularWeight η →
      ∃ B > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ σ₀ > 0, ∀ σ ∈ Set.Ioc 0 σ₀, ∃ R₀ ≥ 1, ∀ R ≥ R₀,
      ∀ (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian v dv lv →
      HasCompactSupport v → (∀ x, v x ≠ 0 → e.leaving x ∈ coneOver K ∧ R ≤ ‖e.leaving x‖ ∧
        ‖e.staying x‖ ≤ a * ‖e.leaving x‖) →
      ∫ x, ‖Real.exp (e.exponent D (flatExponent 0 B σ R η) x) • v x‖ ^ 2 ≤
        C * ∫ x, ‖(‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R η) x +
          lam * ‖e.staying x‖)) • mol.shifted E v lv x‖ ^ 2 := by
  obtain ⟨β, hβ, a₁, ha₁, δ₀, hδ₀, R₁, hR₁, C₁, hC₁, hpatch⟩ :=
    exists_patch_estimates hS hV mol e E hm hD h𝒞 hK hK𝒞 hlam
  obtain ⟨c₁, hc₁, hsep⟩ := exists_separation h𝒞 hK hK𝒞
  obtain ⟨R₂, hR₂, C₂, hC₂, hint⟩ := exists_interaction_le mol e (a := c₁ / 2) hc₁ (by linarith)
  obtain ⟨K₁, hK₁, hcomp⟩ := e.exists_component_bound hφ hLC hβ
    (τ := 1 / (4 * (C₁ + 1))) (by positivity)
  refine ⟨min a₁ (c₁ / 2), by positivity, fun η hη => ?_⟩
  obtain ⟨c₀, hc₀, B₀, hB₀, hflat⟩ := e.exists_flat_component_le hm hD hη
  obtain ⟨C₃, hC₃, hder⟩ := exists_flatExponent_deriv_le hη
  set Φ : ℝ := ∑ j, ∫ y, ‖φ j y‖ ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hP : 0 ≤ K₁ * C₁ := mul_nonneg hK₁ hC₁
  set B : ℝ := B₀ + 8 * K₁ * Φ * (C₂ ^ 2 + 1) / c₀ with hB
  have hB1 : 0 ≤ 8 * K₁ * Φ * (C₂ ^ 2 + 1) / c₀ := by positivity
  have hB0 : 0 < B := by linarith
  obtain ⟨σ₁, hσ₁, hflat⟩ := hflat B (by linarith)
  set δ : ℝ := min δ₀ (1 / (32 * (K₁ * C₁ + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨B, hB0, 3 + 8 * (K₁ * C₁), by positivity,
    min σ₁ (δ / (2 * (C₃ + 1))), by positivity, fun σ hσ => ?_⟩
  obtain ⟨R₃, hR₃, hflat⟩ := hflat σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  refine ⟨max 1 (max R₁ (max R₂ (max R₃ (32 * (K₁ * C₁ + 1) + 2 * (C₃ + 1) * B / δ)))),
    le_max_left _ _, fun R hR v lv dv hv hvc hvs => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨hR1, hRR₁, hRR₂, hRR₃, hRP⟩ := hR
  have hR0 : 0 < R := by linarith
  have hq0 : 0 ≤ 2 * (C₃ + 1) * B / δ := by positivity
  set f : Config m → ℝ := flatExponent 0 B σ R η with hf
  have hvR : ∀ x, v x ≠ 0 → R ≤ ‖e.leaving x‖ := fun x hx => (hvs x hx).2.1
  obtain ⟨hFc, hsR⟩ := e.continuousOn_flatExponent hη D B σ hR0 hvR
  have hv2 := hv.hasH1Gradient.memLp
  have hv0 : ∀ x ∉ tsupport v, v x = 0 := fun x => image_eq_zero_of_notMem_tsupport
  -- The function lives in one patch.
  have hp : IsWeightedPatch e K a₁ δ R f v lv dv := by
    refine ⟨flatExponent_smooth hη hR0, fun j hj X _ hX => ?_, hv, fun x hx => ?_⟩
    · refine (hder B σ R hB0.le hσ.1.le hR0 j hj X hX).trans
        (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (norm_nonneg _) _))
      have h1 : B / R ≤ δ / (2 * (C₃ + 1)) := by
        rw [div_le_div_iff₀ hR0 (by positivity)]
        have h2 : 2 * (C₃ + 1) * B / δ ≤ R := by linarith
        rw [div_le_iff₀ hδ0] at h2
        linarith
      have h2 : σ ≤ δ / (2 * (C₃ + 1)) := hσ.2.trans (min_le_right _ _)
      calc C₃ * (B / R + σ) ≤ (C₃ + 1) * (δ / (2 * (C₃ + 1)) + δ / (2 * (C₃ + 1))) :=
            mul_le_mul (by linarith) (add_le_add h1 h2)
              (add_nonneg (by positivity) hσ.1.le) (by positivity)
        _ = δ := by field_simp; ring
    · obtain ⟨h1, h2, h3⟩ := hvs x hx
      exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩
  -- The function `(H_n - E) v` with weights.
  set F : Config n → ℝ := e.exponent D f with hF
  set S : Config n → ℂ := mol.shifted E v lv with hSdef
  have hS2 : MemLp S 2 volume := hv.memLp_shifted
  have hS0 : ∀ᵐ x, x ∉ tsupport v → S x = 0 := ae_shifted_eq_zero hv (isClosed_tsupport v) hv0
  have cX : ContinuousOn (fun x => ‖e.leaving x‖) (tsupport v) :=
    e.continuous_leaving.norm.continuousOn
  have cE : ContinuousOn (fun x => Real.exp (F x)) (tsupport v) :=
    Real.continuous_exp.comp_continuousOn hFc
  have cEl : ContinuousOn (fun x => Real.exp (F x + lam * ‖e.staying x‖)) (tsupport v) :=
    Real.continuous_exp.comp_continuousOn
      (hFc.add (continuous_const.mul e.continuous_staying.norm).continuousOn)
  have cs : ContinuousOn (fun x => √‖e.leaving x‖ * Real.exp (F x)) (tsupport v) :=
    (Real.continuous_sqrt.comp_continuousOn cX).mul cE
  set I : ℝ := ∫ x, ‖(‖e.leaving x‖ * Real.exp (F x + lam * ‖e.staying x‖)) • S x‖ ^ 2 with hI
  have hle : ∀ x, Real.exp (F x) ≤ Real.exp (F x + lam * ‖e.staying x‖) := fun x =>
    Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))
  have hdom : ∀ w : Config n → ℝ, ContinuousOn w (tsupport v) → (∀ x, 0 ≤ w x) →
      (∀ x ∈ tsupport v, w x ≤ ‖e.leaving x‖ * Real.exp (F x + lam * ‖e.staying x‖)) →
      MemLp (fun x => w x • S x) 2 volume ∧ ∫ x, ‖w x • S x‖ ^ 2 ≤ I := by
    intro w hw hw0 hwle
    have h1 := memLp_smul_of_isCompact hvc.isCompact hw hS2 hS0
    refine ⟨h1, integral_mono_ae (h1.integrable_norm_pow two_ne_zero)
      ((memLp_smul_of_isCompact hvc.isCompact (cX.mul cEl) hS2 hS0).integrable_norm_pow
        two_ne_zero) ?_⟩
    filter_upwards [hS0] with x hx
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases hxs : x ∈ tsupport v
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw0 x), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hwle x hxs) (norm_nonneg _)
    · simp [hx hxs]
  have h1X : ∀ x ∈ tsupport v, 1 ≤ ‖e.leaving x‖ := fun x hx => hR1.trans (hsR x hx)
  obtain ⟨k1, b1⟩ := hdom _ cEl (fun _ => (Real.exp_pos _).le) fun x hx =>
    le_mul_of_one_le_left (Real.exp_pos _).le (h1X x hx)
  obtain ⟨k2, b2⟩ := hdom _ cs
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) fun x hx => by
    refine mul_le_mul ?_ (hle x) (Real.exp_pos _).le (norm_nonneg _)
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, by nlinarith [h1X x hx]⟩
  obtain ⟨k3, b3⟩ := hdom _ (cX.mul cE)
    (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun x _ =>
      mul_le_mul_of_nonneg_left (hle x) (norm_nonneg _)
  -- The estimates for one patch and the components.
  obtain ⟨G, lU, hU, kβ, bV, bG, kT, bT⟩ := hpatch δ ⟨hδ0, min_le_left _ _⟩ R hRR₁ f v lv dv hp
    (memLp_smul_of_isCompact hvc.isCompact cEl hv2 (ae_of_all _ hv0))
    (memLp_smul_of_isCompact hvc.isCompact cs hv2 (ae_of_all _ hv0)) k1 k2 I b1 b2
  have h1 := hcomp _ _ _ hU kβ kT
  set M : ℝ := ∫ x, ‖Real.exp (F x) • v x‖ ^ 2 with hM
  have kU : MemLp (fun x => Real.exp (F x) • v x) 2 volume := hU.hasH1Gradient.memLp
  -- The source of the equation of a component.
  set Q : Config n → ℂ := fun x => (‖e.leaving x‖ * Real.exp (F x)) •
    (e.residual mol (E + 1 / 2 * D ^ 2) v lv x + (D ^ 2 / 2) • v x) with hQ
  have hQle : ∀ x, ‖Q x‖ ^ 2 ≤ 2 * ‖(‖e.leaving x‖ * Real.exp (F x)) • S x‖ ^ 2 +
      2 * C₂ ^ 2 * ‖Real.exp (F x) • v x‖ ^ 2 := by
    intro x
    have h2 : Q x = (‖e.leaving x‖ * Real.exp (F x)) • S x -
        (‖e.leaving x‖ * (mol.coulombEnergy x - mol.coulombEnergy (e.staying x))) •
          Real.exp (F x) • v x := by
      simp only [hQ, hSdef, Molecule.shifted, Division.residual]
      module
    have h3 : ‖(‖e.leaving x‖ * (mol.coulombEnergy x - mol.coulombEnergy (e.staying x))) •
        Real.exp (F x) • v x‖ ≤ C₂ * ‖Real.exp (F x) • v x‖ := by
      by_cases hx : v x = 0
      · simp [hx]
      obtain ⟨h4, h5, h6⟩ := hvs x hx
      have h7 := hint x (hRR₂.trans h5) (h6.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (norm_nonneg _))) (hsep _ h4).1 (hsep _ h4).2
      have h8 : 0 < ‖e.leaving x‖ := hR0.trans_le h5
      rw [le_div_iff₀ h8] at h7
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]
      exact h7
    rw [h2]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add_right h3 _)) 2).trans ?_
    nlinarith [sq_nonneg (‖(‖e.leaving x‖ * Real.exp (F x)) • S x‖ -
      C₂ * ‖Real.exp (F x) • v x‖)]
  have hQ2 : MemLp Q 2 volume := by
    refine memLp_smul_of_isCompact hvc.isCompact (cX.mul cE)
      ((e.memLp_residual hv).add (hv2.const_smul (D ^ 2 / 2))) ?_
    filter_upwards [ae_shifted_eq_zero (mol := mol) (E := 0) hv (isClosed_tsupport v) hv0]
      with x hx hxs
    have h4 := hx hxs
    simp only [Molecule.shifted, hv0 x hxs, smul_zero, add_zero] at h4
    simp only [Division.residual, hv0 x hxs, smul_zero, add_zero, h4]
  have bQ : ∫ x, ‖Q x‖ ^ 2 ≤ 2 * I + 2 * C₂ ^ 2 * M := by
    have i1 := (k3.integrable_norm_pow two_ne_zero).const_mul 2
    have i2 := (kU.integrable_norm_pow two_ne_zero).const_mul (2 * C₂ ^ 2)
    refine (integral_mono (hQ2.integrable_norm_pow two_ne_zero) (i1.add i2) hQle).trans ?_
    refine (integral_add i1 i2).le.trans ?_
    rw [integral_const_mul, integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left b3 zero_le_two) _
  -- The flat estimate for all components.
  have h2 : c₀ * B * ∑ j, ∫ X, ‖e.realComponent (φ j) (fun x => Real.exp (F x) • v x) X‖ ^ 2 ≤
      Φ * (2 * I + 2 * C₂ ^ 2 * M) := by
    rw [Finset.mul_sum, hΦ, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨dφ, lφ, h3, h4⟩ := hφ.memH2 j
    refine (hflat R hRR₃ mol _ _ _ _ v lv dv h3 h4 hv hvc hvR).trans ?_
    exact (e.memLp_realComponent (hφ.memLp j) hQ2).2.2.trans
      (mul_le_mul_of_nonneg_left bQ (integral_nonneg fun _ => sq_nonneg _))
  have hε : δ + 1 / R ≤ 1 / (16 * (K₁ * C₁ + 1)) := by
    have h3 : 1 / R ≤ 1 / (32 * (K₁ * C₁ + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : δ ≤ 1 / (32 * (K₁ * C₁ + 1)) := min_le_right _ _
    refine (add_le_add h4 h3).trans (le_of_eq ?_)
    field_simp
    norm_num
  exact flat_cone_algebra (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) hK₁ hC₁ hc₀ hΦ0 hB0 (by linarith) hε h1 bV bG bT h2

end MolecularGround
