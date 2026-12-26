module

public import MolecularGround.Statements.Removal
public import MolecularGround.Analysis.FarResidual

/-!
# The estimates for one patch

For a function `v` that lives where the electrons of `X` are far away, let `U = e^F v` with the
weight `F = D|X| + f(X)`, and let `S = e^F (H_n - E) v`. The two estimates with weights and
the equation of the electrons that stay give bounds of `U` with an exponential weight in the
electrons that stay, of the gradient of `U` in `X`, and of the residual of `U`, by the norm of `U`
and the norms of `S` with weights (`exists_patch_estimates`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

lemma IsWeightedPatch.mono {e : Division n m q} {K : Set (Config m)} {a a' δ δ' R : ℝ}
    {f : Config m → ℝ} {v lv : Config n → ℂ} {dv : Fin n × Fin 3 → Config n → ℂ}
    (h : IsWeightedPatch e K a δ R f v lv dv) (ha : a ≤ a') (hδ : δ ≤ δ') :
    IsWeightedPatch e K a' δ' R f v lv dv where
  smooth := h.smooth
  deriv_le j hj X hX hR := (h.deriv_le j hj X hX hR).trans
    (mul_le_mul_of_nonneg_right hδ (zpow_nonneg (norm_nonneg _) _))
  memH2 := h.memH2
  support x hx := ⟨(h.support x hx).1, (h.support x hx).2.1, (h.support x hx).2.2.trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩

/-- A bound of norms in `L²` as a bound of integrals. -/
lemma integral_sq_le_of_eLpNorm_le {f g h : Config n → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) {C : NNReal}
    (H : eLpNorm f 2 volume ≤ C * (eLpNorm g 2 volume + eLpNorm h 2 volume)) :
    ∫ x, ‖f x‖ ^ 2 ≤ 2 * C ^ 2 * ((∫ x, ‖g x‖ ^ 2) + ∫ x, ‖h x‖ ^ 2) := by
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨hg.eLpNorm_ne_top, hh.eLpNorm_ne_top⟩)) H
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hg.eLpNorm_ne_top hh.eLpNorm_ne_top,
    ENNReal.coe_toReal] at h1
  rw [← toReal_eLpNorm_sq hf, ← toReal_eLpNorm_sq hg, ← toReal_eLpNorm_sq hh]
  have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  refine h2.trans ?_
  rw [mul_pow]
  nlinarith [mul_nonneg (sq_nonneg (C : ℝ))
    (sq_nonneg ((eLpNorm g 2 volume).toReal - (eLpNorm h 2 volume).toReal))]

/-- **The estimates for one patch.** -/
theorem exists_patch_estimates (hS : StayingEstimate) (hV : SlowVariation) (mol : Molecule)
    (e : Division n m q) (E : ℝ) {D : ℝ} {𝒞 K : Set (Config m)} (hm : 1 ≤ m) (hD : 0 < D)
    (h𝒞 : IsDirectionCone 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {lam : ℝ} (hlam : 0 < lam) :
    ∃ β > 0, ∃ a > 0, ∃ δ₀ > 0, ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc 0 δ₀, ∀ R ≥ R₀,
      ∀ f v lv dv, IsWeightedPatch e K a δ R f v lv dv →
      MemLp (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) • v x) 2 volume →
      MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) • v x) 2 volume →
      MemLp (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
        mol.shifted E v lv x) 2 volume →
      MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
        mol.shifted E v lv x) 2 volume →
      ∀ B : ℝ, ∫ x, ‖Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
        mol.shifted E v lv x‖ ^ 2 ≤ B →
      ∫ x, ‖(√‖e.leaving x‖ * Real.exp (e.exponent D f x)) • mol.shifted E v lv x‖ ^ 2 ≤ B →
      ∃ G lU, HasH2Laplacian (fun x => Real.exp (e.exponent D f x) • v x) G lU ∧
        MemLp (fun x => Real.exp (β * ‖e.staying x‖) • Real.exp (e.exponent D f x) • v x) 2
          volume ∧
        ∫ x, ‖Real.exp (β * ‖e.staying x‖) • Real.exp (e.exponent D f x) • v x‖ ^ 2 ≤
          C * ((∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) + B) ∧
        ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2 ≤
          C * ((δ + 1 / R) * (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) + B) ∧
        MemLp (e.residual mol (E + 1 / 2 * D ^ 2)
          (fun x => Real.exp (e.exponent D f x) • v x) lU) 2 volume ∧
        ∫ x, ‖e.residual mol (E + 1 / 2 * D ^ 2)
          (fun x => Real.exp (e.exponent D f x) • v x) lU x‖ ^ 2 ≤
          C * ((δ + 1 / R) * (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) + B) := by
  obtain ⟨β, hβ, a₁, ha₁, δ₁, hδ₁, R₁, hR₁, C₁, h1⟩ :=
    hS mol n m q e D (E + 1 / 2 * D ^ 2) 𝒞 K hm hD h𝒞 hK hK𝒞 lam hlam
  obtain ⟨a₂, ha₂, δ₂, hδ₂, R₂, hR₂, C₂, h2⟩ :=
    hV mol n m q e D (E + 1 / 2 * D ^ 2) 𝒞 K hm hD h𝒞 hK hK𝒞
  simp only [add_sub_cancel_right] at h1 h2
  obtain ⟨c, hc, hsupp⟩ := exists_support_subset_farRegion e h𝒞 hK hK𝒞
  obtain ⟨R₃, hR₃, C₃, hC₃, h3⟩ := exists_far_residual mol e (a := c / 2) hc (by linarith) hD.le
  refine ⟨β, hβ, min a₁ (min a₂ (c / 2)), by positivity, min 1 (min δ₁ δ₂), by positivity,
    max R₃ (max R₁ R₂), hR₃.trans (le_max_left _ _),
    2 * (C₁ : ℝ) ^ 2 + |C₂| + C₃ * (2 + |C₂|), by positivity,
    fun δ hδ R hR f v lv dv hv kv kv' kS kS' B hB hB' => ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδ₁' : δ ≤ δ₁ := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂' : δ ≤ δ₂ := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR3 : R₃ ≤ R := (le_max_left _ _).trans hR
  have hR1' : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR2' : R₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 : 0 < R := by linarith
  have hv1 := hv.mono (min_le_left _ _) hδ₁'
  have hv2 := hv.mono ((min_le_right _ _).trans (min_le_left _ _)) le_rfl
  have hv3 := hv.mono ((min_le_right _ _).trans (min_le_right _ _)) le_rfl
  set s := farRegion e c (c / 2) δ R f with hs
  have hsc : IsClosed s := isClosed_farRegion e c _ δ hR0 hv.smooth
  have hv0 : ∀ x ∉ s, v x = 0 := hsupp _ δ R f v lv dv hv3
  have hz' := ae_shifted_eq_zero (mol := mol) (E := E) hv.memH2 hsc hv0
  -- A smooth weight.
  obtain ⟨g, hg, hfg⟩ := exists_radialWeight_extension hv.smooth D 0 hR0
  set F : Config n → ℝ := fun x => g (e.leaving x) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_leaving hg
  have w0 : ∀ x ∈ s, F =ᶠ[𝓝 x] e.exponent D f := by
    intro x hx
    filter_upwards [(e.continuous_leaving.tendsto _).eventually (hfg _ hx.1)] with y hy
    change g (e.leaving y) = _
    rw [hy, radialWeight, zero_mul, add_zero, Division.exponent]
  have eU : (fun x => Real.exp (F x) • v x) = fun x => Real.exp (e.exponent D f x) • v x := by
    funext x
    by_cases hx : x ∈ s
    · rw [(w0 x hx).self_of_nhds]
    · rw [hv0 x hx, smul_zero, smul_zero]
  have eS : ∀ᵐ x, Real.exp (F x) • mol.shifted E v lv x =
      Real.exp (e.exponent D f x) • mol.shifted E v lv x := by
    filter_upwards [hz'] with x hx
    by_cases hxs : x ∈ s
    · rw [(w0 x hxs).self_of_nhds]
    · rw [hx hxs, smul_zero, smul_zero]
  have eG : ∀ i, weightedGradient F v dv i =ᵐ[volume] weightedGradient (e.exponent D f) v dv i := by
    intro i
    filter_upwards [ae_weightedGradient_eq_zero F hv.memH2.hasH1Gradient hsc hv0,
      ae_weightedGradient_eq_zero (e.exponent D f) hv.memH2.hasH1Gradient hsc hv0] with x h4 h5
    by_cases hxs : x ∈ s
    · exact weightedGradient_congr (w0 x hxs) i
    · rw [h4 hxs, h5 hxs]
  -- The functions without the weight in the electrons that stay.
  have hle : ∀ x (z : ℂ), ‖Real.exp (e.exponent D f x) • z‖ ≤
      ‖Real.exp (e.exponent D f x + lam * ‖e.staying x‖) • z‖ := by
    intro x z
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity)))
      (norm_nonneg _)
  have mF : AEStronglyMeasurable (fun x => Real.exp (F x)) volume :=
    (Real.continuous_exp.comp hFs.continuous).aestronglyMeasurable
  have kU : MemLp (fun x => Real.exp (F x) • v x) 2 volume := by
    refine kv.mono (mF.smul hv.memH2.hasH1Gradient.memLp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [congrFun eU x]
    exact hle x _
  have kU' : MemLp (fun x => Real.exp (e.exponent D f x) • v x) 2 volume := eU ▸ kU
  have kT : MemLp (fun x => Real.exp (F x) • mol.shifted E v lv x) 2 volume := by
    refine kS.mono (mF.smul (hv.memH2.memLp_shifted (E := E)).aestronglyMeasurable) ?_
    filter_upwards [eS] with x hx
    rw [hx]
    exact hle x _
  have hT : ∫ x, ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2 ≤ B := by
    refine le_trans (integral_mono_ae (kT.integrable_norm_pow two_ne_zero)
      (kS.integrable_norm_pow two_ne_zero) ?_) hB
    filter_upwards [eS] with x hx
    simp only [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle x _) 2
  -- The three estimates.
  have h4 := h1 R hR1' f v lv dv hv1 kv
  have h5 := h2 δ ⟨hδ.1, hδ₂'⟩ R hR2' f v lv dv hv2 kv'
  obtain ⟨lU, hU2, kR, h6⟩ := h3 E δ R f g v lv dv hδ.1 hδ1 hR3 hv.smooth hg hfg hv.memH2 hv0 kU kT
  have eR : e.residual mol (E + 1 / 2 * D ^ 2) (fun x => Real.exp (g (e.leaving x)) • v x) lU =
      e.residual mol (E + 1 / 2 * D ^ 2) (fun x => Real.exp (e.exponent D f x) • v x) lU :=
    congrArg (fun U => e.residual mol (E + 1 / 2 * D ^ 2) U lU) eU
  set I := ∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hB
  have hδR : 0 ≤ δ + 1 / R := by
    have := hδ.1
    positivity
  have eI : ∫ x, ‖Real.exp (g (e.leaving x)) • v x‖ ^ 2 = I :=
    congrArg (fun U : Config n → ℂ => ∫ x, ‖U x‖ ^ 2) eU
  have hslow : ∑ p : Fin m × Fin 3, ∫ x, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      |C₂| * ((δ + 1 / R) * I + B) := by
    have kG := fun i => hU2.hasH1Gradient.memLp_gradient i
    have h7 : ∀ p : Fin m × Fin 3, eLpNorm (weightedGradient (e.exponent D f) v dv
        (e (.inl p.1), p.2)) 2 volume ^ 2 =
        ENNReal.ofReal (∫ x, ‖weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2) := by
      intro p
      rw [← eLpNorm_congr_ae (eG _), eLpNorm_sq_eq_ofReal (kG _)]
    rw [Finset.sum_congr rfl fun p _ => h7 p, eLpNorm_sq_eq_ofReal kU', eLpNorm_sq_eq_ofReal kS',
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _,
      ← ENNReal.ofReal_mul' (integral_nonneg fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul' (integral_nonneg fun _ => sq_nonneg _)] at h5
    have h8 : C₂ * (δ + 1 / R) * I ≤ |C₂| * (δ + 1 / R) * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hδR) hI0
    have h9 : C₂ * ∫ x, ‖(√‖e.leaving x‖ * Real.exp (e.exponent D f x)) •
        mol.shifted E v lv x‖ ^ 2 ≤ |C₂| * B :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hB' (abs_nonneg _))
    have h10 := h5.trans (add_le_add (ENNReal.ofReal_le_ofReal h8) (ENNReal.ofReal_le_ofReal h9))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h10
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h10).trans (le_of_eq (by ring))
  have eβ : (fun x => Real.exp (e.exponent D f x + β * ‖e.staying x‖) • v x) =
      fun x => Real.exp (β * ‖e.staying x‖) • Real.exp (e.exponent D f x) • v x := by
    funext x
    rw [smul_smul, ← Real.exp_add, add_comm]
  have kβ : MemLp (fun x => Real.exp (e.exponent D f x + β * ‖e.staying x‖) • v x) 2 volume :=
    lt_of_le_of_lt h4 (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 kU'.eLpNorm_ne_top,
        lt_top_iff_ne_top.2 kS.eLpNorm_ne_top⟩))
  have h7 := integral_sq_le_of_eLpNorm_le kβ kU' kS h4
  have j1 : 0 ≤ |C₂| := abs_nonneg _
  have j2 : 0 ≤ (C₁ : ℝ) ^ 2 := by positivity
  have j3 : 0 ≤ C₃ * (2 + |C₂|) := by positivity
  have j4 : 0 ≤ (δ + 1 / R) * I := by positivity
  rw [eU] at hU2
  rw [eI, eR] at h6
  rw [eR] at kR
  refine ⟨_, lU, hU2, ?_, ?_, hslow.trans ?_, kR, h6.trans ?_⟩
  · simp only [← congrFun eβ]
    exact kβ
  · simp only [← congrFun eβ]
    refine h7.trans ?_
    have h8 : (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) +
      ∫ x, ‖Real.exp (e.exponent D f x + lam * ‖e.staying x‖) • mol.shifted E v lv x‖ ^ 2 ≤
        I + B := add_le_add le_rfl hB
    refine (mul_le_mul_of_nonneg_left h8 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h8 : (∫ x, ‖Real.exp (g (e.leaving x)) • mol.shifted E v lv x‖ ^ 2) +
        (∑ p : Fin m × Fin 3, ∫ x, ‖weightedGradient (fun x => g (e.leaving x)) v dv
          (e (.inl p.1), p.2) x‖ ^ 2) + (δ + 1 / R) * I ≤
        (2 + |C₂|) * ((δ + 1 / R) * I + B) := by
      have := add_le_add (add_le_add hT hslow) (le_refl ((δ + 1 / R) * I))
      refine this.trans ?_
      nlinarith
    refine (mul_le_mul_of_nonneg_left h8 hC₃).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end MolecularGround
