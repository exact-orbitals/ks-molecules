module

public import MolecularGround.Analysis.FarWeight

/-!
# The derivative along the radius

The terms of the weighted inequality for the weight `D|X| + f(X) + κ log |X|` in the far region
(`exists_far_potential`), and, for the weight `D|X|`, an estimate of the derivative of `e^{D|X|} v`
in the direction of `X`: it is `O(1/|X|)` in `L²` up to the source (`exists_radial_estimate`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The density in real and imaginary parts. -/
lemma weightedDensity_eq {mol : Molecule} {F : Config n → ℝ} (hF : ContDiff ℝ ∞ F)
    {v : Config n → ℂ} {dv : Fin n × Fin 3 → Config n → ℂ} {x : Config n} :
    weightedDensity mol F v dv x = secondAlong F x (reV fun i => weightedGradient F v dv i x) +
      secondAlong F x (imV fun i => weightedGradient F v dv i x) +
      (weightPotential F x - fderiv ℝ mol.coulombEnergy x (∇ F x)) *
        ‖Real.exp (F x) • v x‖ ^ 2 := by
  rw [weightedDensity, hessianForm_eq hF, sub_mul]
  rfl

/-- **The derivatives of the weight and the potential in the far region.** -/
lemma exists_far_potential (mol : Molecule) (e : Division n m q) {c a D : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) (hD : 0 ≤ D) (κ : ℝ) : ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ≥ 0, δ ≤ 1 →
    ∀ R ≥ R₀, ∀ f g : Config m → ℝ, ContDiffOn ℝ ∞ f {0}ᶜ → ContDiff ℝ ∞ g →
    (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D κ f) →
    ∀ᵐ x, x ∈ farRegion e c a δ R f →
      (∀ w, |fderiv ℝ (fun y => g (e.leaving y)) x w -
        D * (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖)| ≤
          (δ + |κ| / ‖e.leaving x‖) * ‖e.leaving w‖) ∧
      (∀ w, D * ((‖e.leaving w‖ ^ 2 - (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖) ^ 2) /
        ‖e.leaving x‖) - (δ + |κ| / ‖e.leaving x‖) / ‖e.leaving x‖ * ‖e.leaving w‖ ^ 2 ≤
          secondAlong (fun y => g (e.leaving y)) x w) ∧
      |Δ (fun y => g (e.leaving y)) x| ≤ C / ‖e.leaving x‖ ∧
      -(C * (δ + 1 / ‖e.leaving x‖) / ‖e.leaving x‖) ≤
        weightPotential (fun y => g (e.leaving y)) x -
          fderiv ℝ mol.coulombEnergy x (∇ (fun y => g (e.leaving y)) x) := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_farWeight_bound m D κ
  obtain ⟨R₁, hR₁, C₂, hC₂, hforce⟩ := farForce_le mol e hc ha
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set C₃ := (1 + |κ|) * C₁ ^ 2 + 1 / 4 * (N ^ 2 * C₁) + C₂ * C₁ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨max 1 R₁, le_max_left _ _, N * C₁ + C₃, by positivity,
    fun δ hδ0 hδ1 R hR f g hf hg hfg => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₁ ≤ R := (le_max_right _ _).trans hR
  set F : Config n → ℝ := fun y => g (e.leaving y) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_leaving hg
  filter_upwards [ae_fderiv_coulombEnergy mol F] with x hW hx
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  have hd := hx.2.2.2.2
  have hbx := hb n q e c a δ R f g hδ1 hR1 hf hg hfg x hx
  set X := e.leaving x with hX
  set r := ‖X‖ with hr
  have hr1 : 1 ≤ r := hR1.trans hrR
  have hr0 : 0 < r := by linarith
  -- The derivatives.
  have b1 : ‖∇ F x‖ ≤ C₁ := by
    rw [norm_gradient_eq]
    simpa using hbx 1 (by simp)
  have b2 : |Δ F x| ≤ N * C₁ / r := by
    refine (abs_laplacian_le_norm hFs x).trans ?_
    have h1 := hbx 2 (by simp)
    have h2 : r ^ (1 - (2 : ℕ) : ℤ) = r⁻¹ := by norm_num
    rw [h2] at h1
    rw [mul_div_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 hN0
  have b4 : |Δ (Δ F) x| ≤ N ^ 2 * C₁ / r ^ 2 := by
    refine (abs_bilaplacian_le_norm hFs x).trans ?_
    have h1 := hbx 4 (by simp)
    have h2 : r ^ (1 - (4 : ℕ) : ℤ) ≤ (r ^ 2)⁻¹ := by
      have h3 : (1 - (4 : ℕ) : ℤ) = -(3 : ℕ) := by norm_num
      rw [h3, zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hr1 (by norm_num))
    rw [mul_div_assoc, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC₁)) (by positivity)
  set ε := δ + |κ| / r with hε
  have hε0 : 0 ≤ ε := by positivity
  have d2 : ∀ w : Config n, D * ((‖e.leaving w‖ ^ 2 - (⟪X, e.leaving w⟫_ℝ / r) ^ 2) / r) -
      ε / r * ‖e.leaving w‖ ^ 2 ≤ secondAlong F x w := by
    intro w
    rw [hF, secondAlong_leaving hg, secondAlong_congr (hfg _ hrR)]
    refine le_trans (le_of_eq ?_) (le_secondAlong_radialWeight (D := D) (κ := κ) (δ := δ) hr0 hf
      (by simpa using hd 2 (by simp)) (e.leaving w))
    rw [hε, add_div, div_div, ← pow_two]
  have d1 : ∀ w : Config n, |fderiv ℝ F x w - D * (⟪X, e.leaving w⟫_ℝ / r)| ≤
      ε * ‖e.leaving w‖ := by
    intro w
    rw [hF, fderiv_leaving hg, (hfg _ hrR).fderiv_eq]
    exact abs_fderiv_radialWeight_sub_le (D := D) (κ := κ) (δ := δ) hr0 hf
      (by simpa using hd 1 (by simp)) (e.leaving w)
  -- The potential.
  have p1 : -(ε / r * C₁ ^ 2) ≤ secondAlong F x (∇ F x) := by
    refine le_trans ?_ (d2 _)
    have h1 : ‖e.leaving (∇ F x)‖ ^ 2 ≤ C₁ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_leaving_le e _).trans b1) 2
    have h2 : (⟪X, e.leaving (∇ F x)⟫_ℝ / r) ^ 2 ≤ ‖e.leaving (∇ F x)‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [mul_comm]
      exact abs_real_inner_le_norm _ _
    have h3 : 0 ≤ D * ((‖e.leaving (∇ F x)‖ ^ 2 - (⟪X, e.leaving (∇ F x)⟫_ℝ / r) ^ 2) / r) :=
      mul_nonneg hD (div_nonneg (by linarith) hr0.le)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / r)
    linarith
  have hstay : e.staying (∇ F x) = 0 := staying_gradient_leaving hg x
  have p2 : fderiv ℝ mol.coulombEnergy x (∇ F x) ≤ C₂ * C₁ / r ^ 2 := by
    rw [hW]
    have h0 : ∀ i, pos (∇ F x) (e (.inr i)) = 0 := fun i => by
      rw [← e.pos_staying, hstay, pos_zero]
    have h1 : stayingForce mol e F x = 0 := by simp [stayingForce, hstay, pos_zero]
    have h2 := hforce δ R hR2 f x hx F C₁ b1 fun i k _ => by simp [pairForce, h0]
    rwa [h1, add_zero] at h2
  refine ⟨d1, d2, b2.trans (div_le_div_of_nonneg_right (by linarith) hr0.le), ?_⟩
  rw [weightPotential_eq hFs]
  have h1 := (abs_le.1 b4).2
  have hκr : ε ≤ (1 + |κ|) * (δ + 1 / r) := by
    have h2 : 0 ≤ 1 / r := by positivity
    have h3 : 0 ≤ |κ| * δ := by positivity
    rw [hε, div_eq_mul_one_div |κ| r]
    nlinarith
  have h2 : ε / r * C₁ ^ 2 ≤ (1 + |κ|) * (δ + 1 / r) / r * C₁ ^ 2 := by gcongr
  have h3 : (1 / 4 * (N ^ 2 * C₁) + C₂ * C₁) * (1 / r ^ 2) ≤
      (1 / 4 * (N ^ 2 * C₁) + C₂ * C₁) * ((δ + 1 / r) / r) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [pow_two, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith) hr0.le
  have h4 : C₃ * (δ + 1 / r) / r ≤ (N * C₁ + C₃) * (δ + 1 / r) / r := by
    gcongr
    linarith [mul_nonneg hN0 hC₁]
  have h5 : C₃ * (δ + 1 / r) / r = (1 + |κ|) * (δ + 1 / r) / r * C₁ ^ 2 +
      (1 / 4 * (N ^ 2 * C₁) + C₂ * C₁) * ((δ + 1 / r) / r) := by
    rw [hC₃]
    ring
  have h6 : (1 / 4 * (N ^ 2 * C₁) + C₂ * C₁) * (1 / r ^ 2) =
      1 / 4 * (N ^ 2 * C₁ / r ^ 2) + C₂ * C₁ / r ^ 2 := by ring
  linarith

/-- The square of the derivative along the radius. -/
lemma exists_radial_pointwise (mol : Molecule) (e : Division n m q) {c a D : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) (hD : 0 < D) : ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R ≥ R₀, ∀ g : Config m → ℝ, ContDiff ℝ ∞ g →
    (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D 0 0) →
    ∀ (v : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ), ∀ᵐ x, x ∈ farRegion e c a 0 R 0 →
      D ^ 2 / 2 * ‖∑ p : Fin m × Fin 3, (e.leaving x p / ‖e.leaving x‖) •
        weightedGradient (fun y => g (e.leaving y)) v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      ‖weightedDrift (fun y => g (e.leaving y)) v dv x‖ ^ 2 +
        weightedDensity mol (fun y => g (e.leaving y)) v dv x +
        C / ‖e.leaving x‖ ^ 2 * ‖Real.exp (g (e.leaving x)) • v x‖ ^ 2 := by
  obtain ⟨R₀, hR₀, C, hC, hpt⟩ := exists_far_potential mol e hc ha hD.le 0
  refine ⟨R₀, hR₀, C + C ^ 2, by positivity, fun R hR g hg hfg v dv => ?_⟩
  set F : Config n → ℝ := fun y => g (e.leaving y) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_leaving hg
  filter_upwards [hpt 0 le_rfl zero_le_one R hR 0 g contDiffOn_const hg hfg] with x h0 hx
  obtain ⟨d1, d2, b2, p3⟩ := h0 hx
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  set X := e.leaving x with hX
  set r := ‖X‖ with hr
  have hr0 : 0 < r := by linarith
  simp only [abs_zero, zero_div, add_zero, zero_mul, sub_zero, zero_add] at d1 d2 p3
  have key : ∀ (w : Config n) (t : ℝ), D ^ 2 / 2 * (⟪X, e.leaving w⟫_ℝ / r) ^ 2 ≤
      (fderiv ℝ F x w + 1 / 2 * Δ F x * t) ^ 2 + secondAlong F x w + C ^ 2 / r ^ 2 * t ^ 2 := by
    intro w t
    have h1 : fderiv ℝ F x w = D * (⟪X, e.leaving w⟫_ℝ / r) :=
      sub_eq_zero.1 (abs_nonpos_iff.1 (d1 w))
    have h2 : 0 ≤ secondAlong F x w := by
      refine le_trans (mul_nonneg hD.le (div_nonneg (sub_nonneg.2 ?_) hr0.le)) (d2 w)
      rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs, mul_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have h3 : (1 / 2 * Δ F x * t) ^ 2 ≤ 1 / 4 * (C ^ 2 / r ^ 2 * t ^ 2) := by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) b2 2
      rw [sq_abs, div_pow] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg t)
      linarith
    have h6 : 0 ≤ C ^ 2 / r ^ 2 * t ^ 2 := by positivity
    have h7 : D ^ 2 / 2 * (⟪X, e.leaving w⟫_ℝ / r) ^ 2 = fderiv ℝ F x w ^ 2 / 2 := by
      rw [h1]
      ring
    rw [h7]
    linarith [sq_nonneg (fderiv ℝ F x w + 2 * (1 / 2 * Δ F x * t))]
  set z : Fin n × Fin 3 → ℂ := fun i => weightedGradient F v dv i x with hz
  set u : ℂ := Real.exp (F x) • v x with hu
  have k1 := key (reV z) u.re
  have k2 := key (imV z) u.im
  have k3 := mul_le_mul_of_nonneg_right p3 (sq_nonneg ‖u‖)
  have k4 : ‖∑ p : Fin m × Fin 3, (X p / r) • z (e (.inl p.1), p.2)‖ ^ 2 =
      (⟪X, e.leaving (reV z)⟫_ℝ / r) ^ 2 + (⟪X, e.leaving (imV z)⟫_ℝ / r) ^ 2 := by
    rw [norm_sq_eq_re_im, Complex.re_sum, Complex.im_sum, PiLp.inner_apply, PiLp.inner_apply,
      Finset.sum_div, Finset.sum_div]
    congr 2 <;> refine Finset.sum_congr rfl fun p _ => ?_
    · rw [Complex.smul_re, smul_eq_mul]
      change _ = (z (e (.inl p.1), p.2)).re * X p / r
      ring
    · rw [Complex.smul_im, smul_eq_mul]
      change _ = (z (e (.inl p.1), p.2)).im * X p / r
      ring
  change D ^ 2 / 2 * ‖∑ p : Fin m × Fin 3, (X p / r) • z (e (.inl p.1), p.2)‖ ^ 2 ≤ _
  rw [k4, norm_sq_weightedDrift, weightedDensity_eq hFs, mul_add]
  have k5 : (C + C ^ 2) / r ^ 2 * ‖u‖ ^ 2 = C * (1 / r) / r * ‖u‖ ^ 2 +
      (C ^ 2 / r ^ 2 * u.re ^ 2 + C ^ 2 / r ^ 2 * u.im ^ 2) := by
    rw [← mul_add, ← norm_sq_eq_re_im]
    field_simp
  rw [k5]
  rw [neg_mul] at k3
  linarith

/-- The derivatives of the weight are bounded in the far region. -/
lemma isTameOn_farWeight {e : Division n m q} {c a D κ δ R : ℝ} {f g : Config m → ℝ} (hδ : δ ≤ 1)
    (hR : 1 ≤ R) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D κ f) :
    ∃ M, IsTameOn (farRegion e c a δ R f) (fun y => g (e.leaving y)) M := by
  obtain ⟨C, hC, h⟩ := exists_farWeight_bound m D κ
  have h1 : ∀ x ∈ farRegion e c a δ R f, ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (fun y => g (e.leaving y)) x‖ ≤ C := by
    intro x hx j hj
    refine (h n q e c a δ R f g hδ hR hf hg hfg x hx j hj).trans
      (mul_le_of_le_one_right hC ?_)
    exact zpow_le_one_of_nonpos₀ (hR.trans hx.1) (by
      have := (Finset.mem_Icc.1 hj).1
      omega)
  exact ⟨_, isTameOn_of_norm_le (contDiff_leaving hg) hC (fun x hx => by
    rw [norm_gradient_eq]
    exact h1 x hx 1 (by simp)) (fun x hx => h1 x hx 2 (by simp)) fun x hx => h1 x hx 4 (by simp)⟩

/-- **The derivative along the radius.** -/
theorem exists_radial_estimate (hWI : WeightedIdentity) (mol : Molecule) (e : Division n m q)
    {c a D : ℝ} (hc : 0 < c) (ha : 2 * a ≤ c) (hD : 0 < D) : ∃ R₀ ≥ 1, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R ≥ R₀, ∀ (E : ℝ) (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ),
    HasH2Laplacian v dv lv → (∀ x ∉ farRegion e c a 0 R 0, v x = 0) →
    MemLp (fun x => Real.exp (D * ‖e.leaving x‖) • v x) 2 volume →
    MemLp (fun x => Real.exp (D * ‖e.leaving x‖) • mol.shifted E v lv x) 2 volume →
    ∃ G, HasH1Gradient (fun x => Real.exp (D * ‖e.leaving x‖) • v x) G ∧
      ∫ x, ‖∑ p : Fin m × Fin 3, (e.leaving x p / ‖e.leaving x‖) • G (e (.inl p.1), p.2) x‖ ^ 2 ≤
        C * ((∫ x, ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) / R ^ 2 +
          ∫ x, ‖Real.exp (D * ‖e.leaving x‖) • mol.shifted E v lv x‖ ^ 2) := by
  obtain ⟨R₀, hR₀, C, hC, hpt⟩ := exists_radial_pointwise mol e hc ha hD
  refine ⟨R₀, hR₀, 2 / D ^ 2 * (1 + C), by positivity, fun R hR E v lv dv hv hv0 hu hp => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := by linarith
  have h00 : ContDiffOn ℝ ∞ (0 : Config m → ℝ) {0}ᶜ := contDiffOn_const
  set s := farRegion e c a 0 R 0 with hs
  have hsc : IsClosed s := isClosed_farRegion e c a 0 hR0 h00
  obtain ⟨g, hg, hfg⟩ := exists_radialWeight_extension h00 D 0 hR0
  set F : Config n → ℝ := fun y => g (e.leaving y) with hF
  have hw : ∀ x ∈ s, F x = D * ‖e.leaving x‖ := fun x hx => by
    have := (hfg _ hx.1).self_of_nhds
    simpa [radialWeight] using this
  have hw1 : (fun x => Real.exp (F x) • v x) = fun x => Real.exp (D * ‖e.leaving x‖) • v x := by
    funext x
    by_cases hx : x ∈ s
    · rw [hw x hx]
    · simp [hv0 x hx]
  have hw2 : (fun x => Real.exp (D * ‖e.leaving x‖) • mol.shifted E v lv x) =ᵐ[volume]
      fun x => Real.exp (F x) • mol.shifted E v lv x := by
    filter_upwards [ae_shifted_eq_zero (mol := mol) (E := E) hv hsc hv0] with x hx
    by_cases hxs : x ∈ s
    · simp only [hw x hxs]
    · simp only [hx hxs, smul_zero]
  obtain ⟨M, hM⟩ := isTameOn_farWeight (e := e) (c := c) (a := a) zero_le_one hR1 h00 hg hfg
  obtain ⟨h1, h2⟩ := weighted_inequality_source hWI hv hsc hv0 hM (hw1 ▸ hu) (hp.ae_eq hw2)
  have hz := ae_weightedGradient_eq_zero F hv.hasH1Gradient hsc hv0
  have iA := (hM.memLp_weightedDrift hv0 h1 hz).integrable_norm_pow two_ne_zero
  have iB := hM.integrable_weightedDensity (mol := mol) hv0 h1 hz
  have iU := hu.integrable_norm_pow two_ne_zero
  refine ⟨weightedGradient F v dv, hw1 ▸ h1, ?_⟩
  have main : ∀ᵐ x, ‖∑ p : Fin m × Fin 3, (e.leaving x p / ‖e.leaving x‖) •
      weightedGradient F v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      2 / D ^ 2 * ((‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x) +
        C / R ^ 2 * ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) := by
    filter_upwards [hpt R hR g hg hfg v dv, hz] with x h3 h4
    by_cases hx : x ∈ s
    swap
    · simp [weightedDrift, weightedDensity, hessianForm, h4 hx, hv0 x hx]
    specialize h3 hx
    have h6 : Real.exp (g (e.leaving x)) = Real.exp (D * ‖e.leaving x‖) :=
      congrArg Real.exp (hw x hx)
    rw [h6] at h3
    have hrR : R ≤ ‖e.leaving x‖ := hx.1
    have h5 : C / ‖e.leaving x‖ ^ 2 * ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2 ≤
        C / R ^ 2 * ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2 := by gcongr
    rw [← div_le_iff₀' (by positivity), div_div_eq_mul_div, mul_div_assoc, mul_comm]
    linarith
  have iS : Integrable fun x => ‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x :=
    iA.add iB
  have iT := iS.add (iU.const_mul (C / R ^ 2))
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (iT.const_mul _) main).trans ?_
  have h4 : ∫ x, 2 / D ^ 2 * ((‖weightedDrift F v dv x‖ ^ 2 + weightedDensity mol F v dv x) +
        C / R ^ 2 * ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) =
      2 / D ^ 2 * (((∫ x, ‖weightedDrift F v dv x‖ ^ 2) + ∫ x, weightedDensity mol F v dv x) +
        C / R ^ 2 * ∫ x, ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) := by
    rw [integral_const_mul, integral_add iS (iU.const_mul _), integral_const_mul,
      integral_add iA iB]
  refine (le_of_eq h4).trans ?_
  have h5 : ∫ x, ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2 =
      ∫ x, ‖Real.exp (D * ‖e.leaving x‖) • mol.shifted E v lv x‖ ^ 2 :=
    integral_congr_ae (hw2.mono fun x hx => by simp only [hx])
  rw [h5] at h2
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 : 0 ≤ (∫ x, ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) / R ^ 2 :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  have h7 : 0 ≤ C * ∫ x, ‖Real.exp (D * ‖e.leaving x‖) • mol.shifted E v lv x‖ ^ 2 :=
    mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _)
  have h8 : C / R ^ 2 * (∫ x, ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) =
    C * ((∫ x, ‖Real.exp (D * ‖e.leaving x‖) • v x‖ ^ 2) / R ^ 2) := by ring
  rw [h8]
  nlinarith

end MolecularGround
