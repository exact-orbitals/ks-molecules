module

public import MolecularGround.Analysis.StayingWeight

/-!
# An exponential weight in the electrons that stay

Proof of `StayingEstimate`. With the weight `stayingWeight` the density in the weighted inequality
is at least `c₁ (N^{-3/2} + 1/|X|) ‖e^Φ v‖²`, up to terms of lower order
(`exists_staying_pointwise`). Here `X` are the positions of the electrons that leave, and `N` is
`quarticNorm` of the others. The integral of this bound gives the estimate
(`exists_staying_integral`): Hardy's inequality bounds the inverse squares of the distances to the
nuclei, and the weighted energy bounds the gradient that comes from `f`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The sum of the inverse squares of the distances between the electrons and the nuclei. -/
def inverseSquares (mol : Molecule) (y : Config q) : ℝ :=
  ∑ i, ∑ b, (‖pos y i - mol.position b‖ ^ 2)⁻¹

lemma inverseSquares_nonneg (mol : Molecule) (y : Config q) : 0 ≤ inverseSquares mol y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- The force of the nuclei along the gradient of `quarticNorm`. -/
lemma exists_nuclear_quarticNorm_le (mol : Molecule) (q : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Config q) (κ : ℝ), 0 ≤ κ → κ ≤ K →
      ∑ i, ∑ b, mol.charge b * ((‖pos y i - mol.position b‖ ^ 3)⁻¹ *
        ⟪pos y i - mol.position b, pos (κ • ∇ quarticNorm y) i⟫_ℝ) ≤
      C * (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 * inverseSquares mol y) := by
  obtain ⟨P, hP0, hP⟩ : ∃ P > 0, ∀ b, ‖mol.position b‖ ≤ P := by
    refine ⟨∑ b, ‖mol.position b‖ + 1, by positivity, fun b => ?_⟩
    have := Finset.single_le_sum (f := fun b => ‖mol.position b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    linarith
  set Z := ∑ b, mol.charge b with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun b _ => (mol.charge_pos b).le
  set C := Z * (K * (4 * (1 + P) + 4 * P ^ 3)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * (q * mol.numNuclei + 1), by positivity, fun y κ hκ hκK => ?_⟩
  have hN1 := one_le_quarticNorm y
  have hN := quarticNorm_pos y
  have key : ∀ i b, mol.charge b * ((‖pos y i - mol.position b‖ ^ 3)⁻¹ *
      ⟪pos y i - mol.position b, pos (κ • ∇ quarticNorm y) i⟫_ℝ) ≤
      C * (1 / quarticNorm y ^ 2 + 1 / quarticNorm y ^ 3 *
        (‖pos y i - mol.position b‖ ^ 2)⁻¹) := by
    intro i b
    have hyN := norm_pos_le_quarticNorm y i
    set N := quarticNorm y
    set p := pos y i - mol.position b with hp
    have h0 : 0 ≤ 1 / N ^ 2 + 1 / N ^ 3 * (‖p‖ ^ 2)⁻¹ := by positivity
    have h1 : (‖p‖ ^ 3)⁻¹ * ⟪p, pos (κ • ∇ quarticNorm y) i⟫_ℝ ≤
        K * (4 * (1 + P) + 4 * P ^ 3) * (1 / N ^ 2 + 1 / N ^ 3 * (‖p‖ ^ 2)⁻¹) := by
      rcases eq_or_ne p 0 with hp0 | hp0
      · rw [hp0, inner_zero_left, mul_zero]
        positivity
      have hρ : 0 < ‖p‖ := norm_pos_iff.2 hp0
      have h2 : ‖pos y i‖ ≤ ‖p‖ + P := by
        have := norm_add_le p (mol.position b)
        rw [hp, sub_add_cancel] at this
        exact this.trans (add_le_add le_rfl (hP b))
      have h3 : ‖p‖ ≤ (1 + P) * N := by
        have := (norm_sub_le (pos y i) (mol.position b)).trans (add_le_add hyN (hP b))
        nlinarith
      have h4 : ‖pos y i‖ ^ 3 ≤ 4 * ‖p‖ ^ 3 + 4 * P ^ 3 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 3).trans ?_
        have : 0 ≤ (‖p‖ + P) * (‖p‖ - P) ^ 2 := by positivity
        nlinarith
      have h5 : ⟪p, pos (κ • ∇ quarticNorm y) i⟫_ℝ ≤ ‖p‖ * (K * (‖pos y i‖ ^ 3 / N ^ 3)) := by
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ hρ.le)
        rw [pos_smul, pos_gradient_quarticNorm, norm_smul, norm_smul, Real.norm_of_nonneg hκ,
          Real.norm_of_nonneg (by positivity)]
        calc κ * (‖pos y i‖ ^ 2 / N ^ 3 * ‖pos y i‖) = κ * (‖pos y i‖ ^ 3 / N ^ 3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hκK (by positivity)
      calc _ ≤ (‖p‖ ^ 3)⁻¹ * (‖p‖ * (K * (‖pos y i‖ ^ 3 / N ^ 3))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ (‖p‖ ^ 3)⁻¹ * (‖p‖ * (K * ((4 * ‖p‖ ^ 3 + 4 * P ^ 3) / N ^ 3))) := by gcongr
        _ = K * (4 * (‖p‖ / N ^ 3) + 4 * P ^ 3 * (1 / N ^ 3 * (‖p‖ ^ 2)⁻¹)) := by
            field_simp
        _ ≤ K * (4 * ((1 + P) * N / N ^ 3) + 4 * P ^ 3 * (1 / N ^ 3 * (‖p‖ ^ 2)⁻¹)) := by gcongr
        _ = K * (4 * (1 + P) * (1 / N ^ 2) + 4 * P ^ 3 * (1 / N ^ 3 * (‖p‖ ^ 2)⁻¹)) := by
            congr 2
            field_simp
        _ ≤ K * ((4 * (1 + P) + 4 * P ^ 3) * (1 / N ^ 2 + 1 / N ^ 3 * (‖p‖ ^ 2)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left ?_ hK
            have z1 : 0 ≤ 1 / N ^ 2 := by positivity
            have z2 : 0 ≤ 1 / N ^ 3 * (‖p‖ ^ 2)⁻¹ := by positivity
            have z3 : 0 ≤ 4 * (1 + P) := by positivity
            have z4 : 0 ≤ 4 * P ^ 3 := by positivity
            nlinarith [mul_nonneg z3 z2, mul_nonneg z4 z1]
        _ = _ := by ring
    have h6 : mol.charge b ≤ Z := Finset.single_le_sum (f := mol.charge)
      (fun b _ => (mol.charge_pos b).le) (Finset.mem_univ b)
    refine (mul_le_mul_of_nonneg_left h1 (mol.charge_pos b).le).trans ?_
    rw [hC, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => key i b).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ?_ hC0).trans (le_of_eq (mul_assoc C _ _).symm)
  have h1 : 0 ≤ 1 / quarticNorm y ^ 2 := by positivity
  have h2 : 0 ≤ 1 / quarticNorm y ^ 3 * inverseSquares mol y :=
    mul_nonneg (by positivity) (inverseSquares_nonneg mol y)
  have h3 : (0 : ℝ) ≤ q * mol.numNuclei := by positivity
  change (mol.numNuclei : ℝ) * (q * (1 / quarticNorm y ^ 2)) +
    1 / quarticNorm y ^ 3 * inverseSquares mol y ≤ _
  nlinarith [mul_nonneg h3 h2]

/-- The two squares in the second derivative of the weight, along its gradient. -/
lemma staying_algebra {D lam σ θ B c₁ r N α b : ℝ} (hD : 0 < D) (hlam : 0 < lam) (hσ : 0 < σ)
    (hB : 0 ≤ B) (hc₁ : 0 < c₁) (h1 : c₁ ≤ lam * σ ^ 2 / 4) (h2 : c₁ ≤ D * σ ^ 2 / 2)
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hNθ : N ≤ θ * r) (hθB : θ * B ≤ σ / 2) (hb : |b| ≤ B)
    (hα : 2 ≤ N → σ ≤ α) : c₁ * (N ^ (-(3 / 2) : ℝ) + 1 / r) ≤
      lam / 4 * N ^ (-(3 / 2) : ℝ) * α ^ 2 + 2 * D / r ^ 3 * (r * α - N * b) ^ 2 +
        8 * c₁ * (1 / N ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hN0 : 0 < N := by linarith
  have hNp : 0 ≤ N ^ (-(3 / 2) : ℝ) := by positivity
  rcases le_total 2 N with h6 | h6
  · replace hα := hα h6
    have h7 : c₁ * N ^ (-(3 / 2) : ℝ) ≤ lam / 4 * N ^ (-(3 / 2) : ℝ) * α ^ 2 := by
      have h8 : c₁ ≤ lam / 4 * α ^ 2 := by
        have h9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hα 2)
          (by positivity : 0 ≤ lam / 4)
        linarith
      calc _ ≤ lam / 4 * α ^ 2 * N ^ (-(3 / 2) : ℝ) := mul_le_mul_of_nonneg_right h8 hNp
        _ = _ := by ring
    have h9 : r * σ / 2 ≤ r * α - N * b := by
      have h10 : N * b ≤ θ * r * B :=
        (mul_le_mul_of_nonneg_left ((le_abs_self b).trans hb) hN0.le).trans
          (mul_le_mul_of_nonneg_right hNθ hB)
      have h11 : r * (θ * B) ≤ r * (σ / 2) := mul_le_mul_of_nonneg_left hθB hr0.le
      have h12 : r * σ ≤ r * α := mul_le_mul_of_nonneg_left hα hr0.le
      linarith
    have h13 : c₁ * (1 / r) ≤ 2 * D / r ^ 3 * (r * α - N * b) ^ 2 := by
      have h14 := pow_le_pow_left₀ (by positivity : 0 ≤ r * σ / 2) h9 2
      calc c₁ * (1 / r) ≤ D * σ ^ 2 / 2 * (1 / r) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 * D / r ^ 3 * (r * σ / 2) ^ 2 := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h14 (by positivity)
    have h15 : 0 ≤ 8 * c₁ * (1 / N ^ 2) := by positivity
    rw [mul_add]
    linarith
  · have h7 : c₁ * (N ^ (-(3 / 2) : ℝ) + 1 / r) ≤ 8 * c₁ * (1 / N ^ 2) := by
      have h8 : N ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
      have h9 : 1 / r ≤ 1 := (div_le_one hr0).2 hr
      have h10 : 1 / 4 ≤ 1 / N ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc _ ≤ c₁ * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add h8 h9) hc₁.le
        _ = 8 * c₁ * (1 / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)
    have h11 : 0 ≤ lam / 4 * N ^ (-(3 / 2) : ℝ) * α ^ 2 := by positivity
    have h12 : 0 ≤ 2 * D / r ^ 3 * (r * α - N * b) ^ 2 := by positivity
    linarith

private lemma collect_algebra {A S W L Y1 Y2 Y3 Y4 Y5 T1 T2 T3 T4 : ℝ} (hY1 : 0 ≤ Y1)
    (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4) (hY5 : 0 ≤ Y5) (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2)
    (hT3 : 0 ≤ T3) (hT4 : 0 ≤ T4) (h1 : A ≤ S + Y1 * T1 + Y4 * T3) (h2 : L ≤ Y2 * (T2 + T3))
    (h3 : W ≤ Y3 * T2 + Y5 * (T3 + T4)) :
    A ≤ S - 1 / 4 * L - W + (Y1 + Y2 + Y3 + Y4 + Y5) * (T1 + T2 + T3 + T4) := by
  have e1 : (Y1 + Y2 + Y3 + Y4 + Y5) * (T1 + T2 + T3 + T4) =
      (Y1 * T1 + Y2 * (T2 + T3) + Y3 * T2 + Y4 * T3 + Y5 * (T3 + T4)) +
      (Y1 * (T2 + T3 + T4) + Y2 * (T1 + T4) + Y3 * (T1 + T3 + T4) + Y4 * (T1 + T2 + T4) +
        Y5 * (T1 + T2)) := by ring
  have e2 : 0 ≤ Y1 * (T2 + T3 + T4) + Y2 * (T1 + T4) + Y3 * (T1 + T3 + T4) +
      Y4 * (T1 + T2 + T4) + Y5 * (T1 + T2) := by positivity
  have e3 : 0 ≤ Y2 * (T2 + T3) := by positivity
  rw [e1]
  linarith

/-- **The pointwise estimate.** -/
lemma exists_staying_pointwise (mol : Molecule) (e : Division n m q) {c D lam θ₀ : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hlam : 0 < lam) (hθ₀ : 0 < θ₀) :
    ∃ a > 0, ∃ R₀ ≥ 1, ∃ B : ℝ, 0 ≤ B ∧ ∃ c₁ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, δ ≤ 1 →
    ∀ R ≥ R₀, ∀ f g₁ g₂ : Config m → ℝ, ContDiffOn ℝ ∞ f {0}ᶜ → IsExtension D R f g₁ g₂ →
    (∀ x ∈ farRegion e c a δ R f, quarticNorm (e.staying x) ≤ θ₀ * ‖e.leaving x‖ ∧
      quarticNorm (e.staying x) ≤ ‖e.leaving x‖ ∧ ‖∇ (stayingWeight e lam g₁ g₂) x‖ ≤ B) ∧
    (∃ M, IsTameOn (farRegion e c a δ R f) (stayingWeight e lam g₁ g₂) M) ∧
    ∀ (v : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ), ∀ᵐ x, x ∈ farRegion e c a δ R f →
      c₁ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) + 1 / ‖e.leaving x‖) *
        ‖Real.exp (stayingWeight e lam g₁ g₂ x) • v x‖ ^ 2 ≤
      weightedDensity mol (stayingWeight e lam g₁ g₂) v dv x +
        δ / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3,
          ‖weightedGradient (stayingWeight e lam g₁ g₂) v dv (e (.inl p.1), p.2) x‖ ^ 2 +
        C * (δ / ‖e.leaving x‖ + 1 / ‖e.leaving x‖ ^ 2 + 1 / quarticNorm (e.staying x) ^ 2 +
          1 / quarticNorm (e.staying x) ^ 3 * inverseSquares mol (e.staying x)) *
          ‖Real.exp (stayingWeight e lam g₁ g₂ x) • v x‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_stayingWeight_bound m q D lam
  obtain ⟨C₅, hC₅, hnuc⟩ := exists_nuclear_quarticNorm_le mol q
    (by positivity : 0 ≤ lam + 2 * D)
  set B : ℝ := 2 * C₀ with hB
  have hB0 : 0 ≤ B := by positivity
  set σ : ℝ := lam / (8 * (q + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  set θ : ℝ := min (min 1 θ₀) (σ / (2 * (B + 1))) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ θ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hθB : θ * B ≤ σ / 2 := by
    have h1 : θ ≤ σ / (2 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set a : ℝ := min (c / 2) (θ / 2) with ha
  have hac : 2 * a ≤ c := by linarith [min_le_left (c / 2) (θ / 2)]
  obtain ⟨R₁, hR₁, C₂, hC₂, hforce⟩ := farForce_le mol e hc hac
  set c₁ : ℝ := min (lam * σ ^ 2 / 4) (D * σ ^ 2 / 2) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set M : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hM
  refine ⟨a, by positivity, max 1 (max R₁ (2 / θ)), le_max_left _ _, B, hB0, c₁, hc₁0,
    B ^ 2 + M ^ 2 * C₀ + C₂ * B + 8 * c₁ + C₅, by positivity,
    fun δ hδ0 hδ1 R hR f g₁ g₂ hf hg => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₁ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR3 : 2 / θ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := by linarith
  have hNθ : ∀ x ∈ farRegion e c a δ R f,
      quarticNorm (e.staying x) ≤ θ * ‖e.leaving x‖ := by
    intro x hx
    have h1 := quarticNorm_le (e.staying x)
    have h2 : ‖e.staying x‖ ≤ θ / 2 * ‖e.leaving x‖ :=
      hx.2.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have h3 : 2 / θ ≤ ‖e.leaving x‖ := hR3.trans hx.1
    rw [div_le_iff₀ hθ0] at h3
    linarith
  have hNr : ∀ x ∈ farRegion e c a δ R f, quarticNorm (e.staying x) ≤ ‖e.leaving x‖ :=
    fun x hx => (hNθ x hx).trans (mul_le_of_le_one_left (norm_nonneg _) hθ1)
  have hder : ∀ x ∈ farRegion e c a δ R f, ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (stayingWeight e lam g₁ g₂) x‖ ≤ B := by
    intro x hx j hj
    have h1 := hb n e c a δ R f g₁ g₂ hδ1 hR1 hf hg x hx (hNr x hx) j hj
    have h2 : (1 - j : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
      linarith
    refine h1.trans ?_
    rw [hB, mul_comm 2 C₀]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    have h3 := Real.rpow_le_one_of_one_le_of_nonpos (hR1.trans hx.1) h2
    have h4 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_quarticNorm (e.staying x)) h2
    linarith
  have hgrad : ∀ x ∈ farRegion e c a δ R f, ‖∇ (stayingWeight e lam g₁ g₂) x‖ ≤ B := by
    intro x hx
    rw [norm_gradient_eq]
    exact hder x hx 1 (by simp)
  refine ⟨fun x hx => ⟨(hNθ x hx).trans (mul_le_mul_of_nonneg_right hθ2 (norm_nonneg _)),
    hNr x hx, hgrad x hx⟩, ⟨_, isTameOn_of_norm_le (contDiff_stayingWeight hg) hB0 hgrad
      (fun x hx => hder x hx 2 (by simp)) fun x hx => hder x hx 4 (by simp)⟩, fun v dv => ?_⟩
  have hFs : ContDiff ℝ ∞ (stayingWeight e lam g₁ g₂) := contDiff_stayingWeight hg
  filter_upwards [ae_fderiv_coulombEnergy mol (stayingWeight e lam g₁ g₂)] with x hW hx
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  have hr1 : 1 ≤ ‖e.leaving x‖ := hR1.trans hrR
  have hr0 : 0 < ‖e.leaving x‖ := by linarith
  have hN1 := one_le_quarticNorm (e.staying x)
  have hN0 := quarticNorm_pos (e.staying x)
  have hNx := hNθ x hx
  have hNx1 := hNr x hx
  have hgx := hgrad x hx
  have hgst := staying_gradient_stayingWeight (e := e) (lam := lam) hg hR0 hrR
  have hκ := quarticSlope_mem hlam hN1
  have d2 := le_secondAlong_stayingWeight (e := e) (lam := lam) hg hR0 hD hlam hf hx hNx1
  -- The slope of the weight in the direction of the gradient of `N`.
  set κ : ℝ := quarticSlope lam (quarticNorm (e.staying x)) +
    2 * D * quarticNorm (e.staying x) / ‖e.leaving x‖ with hκdef
  have hκ1 : lam / 2 ≤ κ := by
    have : 0 ≤ 2 * D * quarticNorm (e.staying x) / ‖e.leaving x‖ := by positivity
    linarith [hκ.1]
  have hκ2 : κ ≤ lam + 2 * D := by
    have : 2 * D * quarticNorm (e.staying x) / ‖e.leaving x‖ ≤ 2 * D := by
      rw [div_le_iff₀ hr0]
      exact mul_le_mul_of_nonneg_left hNx1 (by positivity)
    linarith [hκ.2]
  have hκ0 : 0 < κ := by linarith
  -- The fourth derivatives.
  have b4 : |Δ (Δ (stayingWeight e lam g₁ g₂)) x| ≤
      M ^ 2 * C₀ * (1 / ‖e.leaving x‖ ^ 2 + 1 / quarticNorm (e.staying x) ^ 2) := by
    refine (abs_bilaplacian_le_norm hFs x).trans ?_
    have h1 := hb n e c a δ R f g₁ g₂ hδ1 hR1 hf hg x hx hNx1 4 (by simp)
    have h2 : ∀ t : ℝ, 1 ≤ t → t ^ (1 - (4 : ℕ) : ℝ) ≤ 1 / t ^ 2 := by
      intro t ht
      refine (Real.rpow_le_rpow_of_exponent_le ht
        (by norm_num : (1 - (4 : ℕ) : ℝ) ≤ -(2 : ℕ))).trans (le_of_eq ?_)
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast, one_div]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add (h2 _ hr1) (h2 _ hN1)) hC₀)) (by positivity)
  -- The second derivative along the gradient.
  have p1 : c₁ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) + 1 / ‖e.leaving x‖) ≤
      secondAlong (stayingWeight e lam g₁ g₂) x (∇ (stayingWeight e lam g₁ g₂) x) +
        B ^ 2 * (δ / ‖e.leaving x‖) + 8 * c₁ * (1 / quarticNorm (e.staying x) ^ 2) := by
    have h1 := d2 (∇ (stayingWeight e lam g₁ g₂) x)
    have h2 : fderiv ℝ quarticNorm (e.staying x) (e.staying (∇ (stayingWeight e lam g₁ g₂) x)) =
        κ * ‖∇ quarticNorm (e.staying x)‖ ^ 2 := by
      rw [hgst, map_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq, inner_gradient_left]
    rw [h2] at h1
    have h3 : ‖e.leaving (∇ (stayingWeight e lam g₁ g₂) x)‖ ≤ B :=
      (norm_leaving_le e _).trans hgx
    have h4 : |⟪e.leaving x, e.leaving (∇ (stayingWeight e lam g₁ g₂) x)⟫_ℝ / ‖e.leaving x‖| ≤
        B := by
      rw [abs_div, abs_norm, div_le_iff₀ hr0, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h3 hr0.le)
    have h5 : δ / ‖e.leaving x‖ * ‖e.leaving (∇ (stayingWeight e lam g₁ g₂) x)‖ ^ 2 ≤
        B ^ 2 * (δ / ‖e.leaving x‖) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity)
    have hlow : 2 ≤ quarticNorm (e.staying x) →
        σ ≤ κ * ‖∇ quarticNorm (e.staying x)‖ ^ 2 := by
      intro h6
      have h7 := le_norm_gradient_quarticNorm h6
      calc σ = lam / 2 * (1 / (4 * (q + 1))) := by
            rw [hσ]
            field_simp
            norm_num
        _ ≤ _ := mul_le_mul hκ1 h7 (by positivity) hκ0.le
    have h6 := staying_algebra hD hlam hσ0 hB0 hc₁0 (min_le_left _ _) (min_le_right _ _) hr1 hN1
      hNx hθB h4 hlow
    linarith
  -- The force.
  have hposst : ∀ i, pos (∇ (stayingWeight e lam g₁ g₂) x) (e (.inr i)) =
      (κ * (‖pos (e.staying x) i‖ ^ 2 / quarticNorm (e.staying x) ^ 3)) •
        pos (e.staying x) i := by
    intro i
    rw [← e.pos_staying, hgst, pos_smul, pos_gradient_quarticNorm, smul_smul]
  have p2 : fderiv ℝ mol.coulombEnergy x (∇ (stayingWeight e lam g₁ g₂) x) ≤
      C₂ * B * (1 / ‖e.leaving x‖ ^ 2) + C₅ * (1 / quarticNorm (e.staying x) ^ 2 +
        1 / quarticNorm (e.staying x) ^ 3 * inverseSquares mol (e.staying x)) := by
    rw [hW]
    have h1 : stayingForce mol e (stayingWeight e lam g₁ g₂) x ≤
        C₅ * (1 / quarticNorm (e.staying x) ^ 2 +
          1 / quarticNorm (e.staying x) ^ 3 * inverseSquares mol (e.staying x)) := by
      rw [stayingForce, hgst]
      exact hnuc (e.staying x) κ hκ0.le hκ2
    refine (hforce δ R hR2 f x hx _ B hgx fun i k hik => ?_).trans
      (add_le_add (le_of_eq (by ring)) h1)
    refine mul_nonneg (by positivity) ?_
    rw [hposst, hposst, ← e.pos_staying, ← e.pos_staying]
    have mono : ∀ y z : R3, ‖z‖ ≤ ‖y‖ →
        κ * (‖z‖ ^ 2 / quarticNorm (e.staying x) ^ 3) * ‖z‖ ≤
          κ * (‖y‖ ^ 2 / quarticNorm (e.staying x) ^ 3) * ‖y‖ := fun y z h => by gcongr
    exact radial_inner_nonneg (by positivity) (by positivity) (mono _ _) (mono _ _)
  -- The sum.
  set z : Fin n × Fin 3 → ℂ := fun i => weightedGradient (stayingWeight e lam g₁ g₂) v dv i x
    with hz
  set u : ℂ := Real.exp (stayingWeight e lam g₁ g₂ x) • v x with hu
  have h0 : ∀ w : Config n, -(δ / ‖e.leaving x‖ * ‖e.leaving w‖ ^ 2) ≤
      secondAlong (stayingWeight e lam g₁ g₂) x w := by
    intro w
    refine le_trans ?_ (d2 w)
    have h1 : 0 ≤ lam / 4 * quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
      fderiv ℝ quarticNorm (e.staying x) (e.staying w) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * D / ‖e.leaving x‖ ^ 3 * (‖e.leaving x‖ * fderiv ℝ quarticNorm (e.staying x)
        (e.staying w) - quarticNorm (e.staying x) *
          (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖)) ^ 2 := by positivity
    linarith
  have s1 := sum_norm_sq_leaving e z
  have s3 : weightedDensity mol (stayingWeight e lam g₁ g₂) v dv x =
      secondAlong (stayingWeight e lam g₁ g₂) x (reV z) +
        secondAlong (stayingWeight e lam g₁ g₂) x (imV z) +
      (weightPotential (stayingWeight e lam g₁ g₂) x -
        fderiv ℝ mol.coulombEnergy x (∇ (stayingWeight e lam g₁ g₂) x)) * ‖u‖ ^ 2 := by
    rw [weightedDensity, hessianForm_eq hFs, sub_mul]
    rfl
  have k1 := h0 (reV z)
  have k2 := h0 (imV z)
  have k3 : c₁ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) + 1 / ‖e.leaving x‖) ≤
      weightPotential (stayingWeight e lam g₁ g₂) x -
        fderiv ℝ mol.coulombEnergy x (∇ (stayingWeight e lam g₁ g₂) x) +
      (B ^ 2 + M ^ 2 * C₀ + C₂ * B + 8 * c₁ + C₅) *
        (δ / ‖e.leaving x‖ + 1 / ‖e.leaving x‖ ^ 2 + 1 / quarticNorm (e.staying x) ^ 2 +
          1 / quarticNorm (e.staying x) ^ 3 * inverseSquares mol (e.staying x)) := by
    rw [weightPotential_eq hFs]
    exact collect_algebra (by positivity) (by positivity) (by positivity) (by positivity) hC₅
      (by positivity) (by positivity) (by positivity)
      (mul_nonneg (by positivity) (inverseSquares_nonneg mol _)) p1 (abs_le.1 b4).2 p2
  have k4 := mul_le_mul_of_nonneg_right k3 (sq_nonneg ‖u‖)
  change _ ≤ weightedDensity mol (stayingWeight e lam g₁ g₂) v dv x +
    δ / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3, ‖z (e (.inl p.1), p.2)‖ ^ 2 + _
  rw [s1, s3, mul_add]
  rw [add_mul] at k4
  linarith

/-! ## The integrals -/

/-- The energy bound for the weight `Φ + ℓ` with `ℓ ≤ 0`. -/
lemma exists_energy_add (mol : Molecule) (n : ℕ) (E B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s : Set (Config n)) (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ)
      (Φ ℓ : Config n → ℝ), HasH2Laplacian v dv lv → IsClosed s → (∀ x ∉ s, v x = 0) →
      ContDiff ℝ ∞ Φ → ContDiff ℝ ∞ ℓ → (∀ x ∈ s, ‖∇ Φ x‖ ≤ B) → (∀ x ∈ s, ‖∇ ℓ x‖ ≤ 2) →
      (∀ x ∈ s, ℓ x ≤ 0) → MemLp (fun x => Real.exp (Φ x) • v x) 2 volume →
      MemLp (fun x => Real.exp (Φ x) • mol.shifted E v lv x) 2 volume →
      HasH1Gradient (fun x => Real.exp (Φ x + ℓ x) • v x)
          (weightedGradient (fun x => Φ x + ℓ x) v dv) ∧
        ∑ i, ∫ x, ‖weightedGradient (fun x => Φ x + ℓ x) v dv i x‖ ^ 2 ≤
          C * ((∫ x, ‖Real.exp (Φ x + ℓ x) • v x‖ ^ 2) +
            ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2) := by
  obtain ⟨C, hC, h0⟩ := exists_weighted_energy mol n E ((B + 2) ^ 2)
  refine ⟨C, hC, fun s v lv dv Φ ℓ hv hs hv0 hΦ hℓ h1 h2 h3 hu hS => ?_⟩
  have hsm : ContDiff ℝ ∞ fun x => Φ x + ℓ x := hΦ.add hℓ
  have hce := Real.continuous_exp.comp hsm.continuous
  have le1 : ∀ x ∈ s, ∀ z : ℂ, ‖Real.exp (Φ x + ℓ x) • z‖ ≤ ‖Real.exp (Φ x) • z‖ := by
    intro x hx z
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [h3 x hx])) (norm_nonneg _)
  have hu' : MemLp (fun x => Real.exp (Φ x + ℓ x) • v x) 2 volume := by
    refine hu.mono (hce.aestronglyMeasurable.smul hv.hasH1Gradient.memLp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · exact le1 x hx _
    · simp [hv0 x hx]
  have hS1 : ∀ᵐ x, ‖Real.exp (Φ x + ℓ x) • mol.shifted E v lv x‖ ≤
      ‖Real.exp (Φ x) • mol.shifted E v lv x‖ := by
    filter_upwards [ae_shifted_eq_zero (mol := mol) (E := E) hv hs hv0] with x hx
    by_cases hxs : x ∈ s
    · exact le1 x hxs _
    · simp [hx hxs]
  have hS' : MemLp (fun x => Real.exp (Φ x + ℓ x) • mol.shifted E v lv x) 2 volume :=
    hS.mono (hce.aestronglyMeasurable.smul hv.memLp_shifted.aestronglyMeasurable) hS1
  have h7 : ∀ x, v x ≠ 0 → ∑ i, partialDeriv i (fun x => Φ x + ℓ x) x ^ 2 ≤ (B + 2) ^ 2 := by
    intro x hx
    have hxs : x ∈ s := not_imp_comm.1 (hv0 x) hx
    rw [sum_partialDeriv_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h6 : ∇ (fun x => Φ x + ℓ x) x = ∇ Φ x + ∇ ℓ x := by
      ext i
      rw [PiLp.add_apply, gradient_apply, gradient_apply, gradient_apply,
        partialDeriv_add (hΦ.differentiable (by simp) x) (hℓ.differentiable (by simp) x)]
    rw [h6]
    exact (norm_add_le _ _).trans (add_le_add (h1 x hxs) (h2 x hxs))
  obtain ⟨h4, h5⟩ := h0 v lv dv hv _ hsm h7 hu' hS'
  refine ⟨h4, h5.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)⟩
  refine integral_mono_ae (hS'.integrable_norm_pow two_ne_zero)
    (hS.integrable_norm_pow two_ne_zero) ?_
  filter_upwards [hS1] with x hx using pow_le_pow_left₀ (norm_nonneg _) hx 2

/-- Hardy's inequality for all electrons that stay and all nuclei. -/
lemma integral_inverseSquares_le (mol : Molecule) (e : Division n m q) {w : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient w g) :
    Integrable (fun x => inverseSquares mol (e.staying x) * ‖w x‖ ^ 2) ∧
      ∫ x, inverseSquares mol (e.staying x) * ‖w x‖ ^ 2 ≤
        q * mol.numNuclei * (4 * ∑ i, ∫ x, ‖g i x‖ ^ 2) := by
  have h1 : ∀ x, inverseSquares mol (e.staying x) * ‖w x‖ ^ 2 =
      ∑ i, ∑ b, ‖‖pos x (e (.inr i)) - mol.position b‖⁻¹ • w x‖ ^ 2 := by
    intro x
    rw [inverseSquares, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [norm_smul, mul_pow, norm_inv, norm_norm, inv_pow, e.pos_staying]
  have h2 := fun i b => h.hardy_nucleus (e (.inr i)) (mol.position b)
  have h3 := fun i b => (h2 i b).1.integrable_norm_pow two_ne_zero
  simp only [h1]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => h3 i b, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ => h3 i b]
  simp only [integral_finsetSum _ fun b _ => h3 _ b]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => (h2 i b).2).trans
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Comparison of the weight with exponential weights in the electrons that stay. -/
lemma stayingWeight_comparison {e : Division n m q} {c a D δ R lam : ℝ}
    {f g₁ g₂ : Config m → ℝ} (h : IsExtension D R f g₁ g₂) (hR : 0 < R) (hD : 0 < D)
    (hlam : 0 < lam) {x : Config n} (hx : x ∈ farRegion e c a δ R f)
    (hN : quarticNorm (e.staying x) ≤ lam / D * ‖e.leaving x‖)
    (hN' : quarticNorm (e.staying x) ≤ ‖e.leaving x‖) :
    stayingWeight e lam g₁ g₂ x ≤ 2 * lam + (e.exponent D f x + 2 * lam * ‖e.staying x‖) ∧
    (∀ N₁, quarticNorm (e.staying x) ≤ N₁ →
      stayingWeight e lam g₁ g₂ x ≤ (lam + D) * N₁ + e.exponent D f x) ∧
    Real.exp (e.exponent D f x + lam / (4 * (q + 1)) * ‖e.staying x‖) ^ 2 ≤
      Real.exp (lam - 3 / 2 * Real.log (lam / 3)) * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        Real.exp (stayingWeight e lam g₁ g₂ x) ^ 2) := by
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  have hr : 0 < ‖e.leaving x‖ := by linarith
  have hN1 := one_le_quarticNorm (e.staying x)
  have hN0 := quarticNorm_pos (e.staying x)
  have hNy := quarticNorm_le (e.staying x)
  have hyN := norm_le_quarticNorm (e.staying x)
  have e1 : stayingWeight e lam g₁ g₂ x = e.exponent D f x +
      lam * (quarticNorm (e.staying x) - quarticNorm (e.staying x) ^ (1 / 2 : ℝ)) +
        D * quarticNorm (e.staying x) ^ 2 / ‖e.leaving x‖ := by
    rw [stayingWeight, (h.eq₁ _ hrR).self_of_nhds, (h.eq₂ _ hrR).self_of_nhds, radialWeight,
      quarticWeight, Division.exponent]
    ring
  rw [e1]
  set N := quarticNorm (e.staying x)
  set r := ‖e.leaving x‖
  set y := ‖e.staying x‖
  set F := e.exponent D f x
  have s0 : 0 ≤ N ^ (1 / 2 : ℝ) := by positivity
  have s1 : N ^ (1 / 2 : ℝ) ≤ (N + 1) / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (N - 1)]
  have t0 : 0 ≤ D * N ^ 2 / r := by positivity
  have t1 : D * N ^ 2 / r ≤ lam * N := by
    rw [div_le_iff₀ hr]
    have h1 : D * N ≤ lam * r := by
      have := mul_le_mul_of_nonneg_left hN hD.le
      calc _ ≤ _ := this
        _ = _ := by field_simp
    nlinarith
  have t2 : D * N ^ 2 / r ≤ D * N := by
    rw [div_le_iff₀ hr]
    have := mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ D * N)
    nlinarith
  refine ⟨?_, fun N₁ hN₁ => ?_, ?_⟩
  · nlinarith [mul_nonneg hlam.le s0]
  · have := mul_le_mul_of_nonneg_left hN₁ (by positivity : 0 ≤ lam + D)
    nlinarith [mul_nonneg hlam.le s0]
  · rw [Real.rpow_def_of_pos hN0, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log N ≤ lam / 3 * N - 1 - Real.log (lam / 3) := by
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < lam / 3 * N)
      rw [Real.log_mul (by positivity) hN0.ne'] at h2
      linarith
    have h2 : lam / (4 * (q + 1)) * y ≤ lam / 4 * N := by
      calc _ ≤ lam / (4 * (q + 1)) * ((q + 1) * N) := by gcongr
        _ = _ := by field_simp
    have h3 : lam * N ^ (1 / 2 : ℝ) ≤ lam * ((N + 1) / 2) := mul_le_mul_of_nonneg_left s1 hlam.le
    push_cast
    linarith

private lemma final_algebra {c₁ C CE CH ε K δ ρ I1 I2 J S A G H : ℝ} (hC : 0 ≤ C) (hCE : 0 ≤ CE)
    (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : c₁ * (I1 + I2) ≤ A + δ * G + C * ((δ + ρ) * I2 + ε * I1 + K * J + H)) (h2 : A ≤ S)
    (h3 : G ≤ (2 * CE + 1) * (I2 + S)) (h4 : H ≤ CH * (ε * I1 + K * J + S))
    (hε : C * ε * (1 + CH) ≤ c₁ / 2) (hδ2 : δ * (2 * CE + 1 + C) ≤ c₁ / 4)
    (hρ : C * ρ ≤ c₁ / 4) (hc₁ : 0 < c₁) :
    c₁ / 2 * I1 ≤ (2 * CE + 2 + C * CH) * S + C * K * (1 + CH) * J := by
  have k1 := mul_le_mul_of_nonneg_left h3 hδ
  have k2 := mul_le_mul_of_nonneg_left h4 hC
  have k3 := mul_le_mul_of_nonneg_right hε hI1
  have k4 := mul_le_mul_of_nonneg_right hδ2 hI2
  have k5 := mul_le_mul_of_nonneg_right hρ hI2
  have k6 : δ * ((2 * CE + 1) * S) ≤ 1 * ((2 * CE + 1) * S) :=
    mul_le_mul_of_nonneg_right hδ1 (by positivity)
  have k7 : 0 ≤ c₁ / 2 * I2 := by positivity
  nlinarith

/-- Low powers of `N` are small where `N` is large. -/
lemma inverse_sq_le {ε N : ℝ} (hε : 0 < ε) (hN : (1 / ε) ^ 2 ≤ N) (hN0 : 0 < N) :
    1 / N ^ 2 ≤ ε * N ^ (-(3 / 2) : ℝ) := by
  have h1 : 1 / ε ≤ N ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hN
  have h2 : N ^ (-(3 / 2) : ℝ) = N ^ (1 / 2 : ℝ) * (1 / N ^ 2) := by
    rw [one_div (N ^ 2), ← Real.rpow_natCast, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]
    norm_num
  rw [h2, ← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  rw [div_le_iff₀ hε] at h1
  linarith

/-- The factor `N^{-3/2}` as an exponential weight. -/
lemma logWeight_spec (e : Division n m q) :
    ContDiff ℝ ∞ (fun x => -(3 / 2) * Real.log (quarticNorm (e.staying x))) ∧
    ∀ x, ‖∇ (fun x => -(3 / 2) * Real.log (quarticNorm (e.staying x))) x‖ ≤ 2 ∧
      -(3 / 2) * Real.log (quarticNorm (e.staying x)) ≤ 0 ∧
      Real.exp (-(3 / 2) * Real.log (quarticNorm (e.staying x))) ^ 2 =
        1 / quarticNorm (e.staying x) ^ 3 := by
  have hs : ContDiff ℝ ∞ fun y : Config q => -(3 / 2) * Real.log (quarticNorm y) :=
    contDiff_const.mul (contDiff_quarticNorm.log fun y => (quarticNorm_pos y).ne')
  refine ⟨contDiff_staying hs, fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [norm_gradient_eq]
    refine (norm_iteratedFDeriv_comp_le (L := e.stayingL) (norm_staying_le e) hs 1 x).trans ?_
    rw [norm_iteratedFDeriv_one, e.stayingL_apply]
    have hN := one_le_quarticNorm (e.staying x)
    have h1 := (((contDiff_quarticNorm.differentiable (by simp) (e.staying x)).hasFDerivAt.log
      (quarticNorm_pos _).ne').const_mul (-(3 / 2))).fderiv
    have h2 := norm_gradient_quarticNorm_le (e.staying x)
    rw [norm_gradient_eq, norm_iteratedFDeriv_one] at h2
    rw [h1, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg (quarticNorm_pos _).le]
    have h3 : (quarticNorm (e.staying x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    have h4 : ‖(-(3 / 2) : ℝ)‖ = 3 / 2 := by norm_num
    rw [h4]
    have h5 := mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
    linarith
  · have := Real.log_nonneg (one_le_quarticNorm (e.staying x))
    linarith
  · have hN := quarticNorm_pos (e.staying x)
    have h1 : (2 : ℕ) * (-(3 / 2) * Real.log (quarticNorm (e.staying x))) =
        -((3 : ℕ) * Real.log (quarticNorm (e.staying x))) := by
      push_cast
      ring
    rw [← Real.exp_nat_mul, h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hN, one_div]

/-- The factor `|X|^{-1/2}` as an exponential weight. -/
private lemma exists_logWeight (e : Division n m q) {R : ℝ} (hR : 1 ≤ R) :
    ∃ ℓ : Config n → ℝ, ContDiff ℝ ∞ ℓ ∧ ∀ x, R ≤ ‖e.leaving x‖ → ‖∇ ℓ x‖ ≤ 2 ∧ ℓ x ≤ 0 ∧
      Real.exp (ℓ x) ^ 2 = 1 / ‖e.leaving x‖ ∧
      ∑ i, partialDeriv i ℓ x ^ 2 ≤ 1 / 2 := by
  obtain ⟨g, hg, h⟩ := exists_radialWeight_extension (f := fun _ : Config m => 0)
    contDiffOn_const 0 (-(1 / 2)) (by linarith : 0 < R)
  refine ⟨fun x => g (e.leaving x), contDiff_leaving hg, fun x hx => ?_⟩
  have hr1 : 1 ≤ ‖e.leaving x‖ := hR.trans hx
  have hr : 0 < ‖e.leaving x‖ := by linarith
  have h1 : (fun y => g (e.leaving y)) =ᶠ[𝓝 x] fun y => -(1 / 2) * Real.log ‖e.leaving y‖ := by
    filter_upwards [(e.continuous_leaving.tendsto x).eventually (h _ hx)] with y hy
    rw [hy, radialWeight]
    ring
  have h2 := (sum_partialDeriv_log_sq e (-(1 / 2)) (norm_pos_iff.1 hr)).2
  have h3 : ∑ i, partialDeriv i (fun y => g (e.leaving y)) x ^ 2 ≤ 1 / 2 := by
    have h4 : ∀ i, partialDeriv i (fun y => g (e.leaving y)) x =
        partialDeriv i (fun y => -(1 / 2) * Real.log ‖e.leaving y‖) x := fun i => by
      simp only [partialDeriv, h1.fderiv_eq]
    simp only [h4]
    refine h2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_, ?_, h3⟩
  · rw [sum_partialDeriv_sq] at h3
    nlinarith [norm_nonneg (∇ (fun y => g (e.leaving y)) x)]
  · have h4 : g (e.leaving x) = -(1 / 2) * Real.log ‖e.leaving x‖ := h1.self_of_nhds
    have := Real.log_nonneg hr1
    change g (e.leaving x) ≤ 0
    rw [h4]
    linarith
  · have h4 : g (e.leaving x) = -(1 / 2) * Real.log ‖e.leaving x‖ := h1.self_of_nhds
    have h5 : (2 : ℕ) * (-(1 / 2) * Real.log ‖e.leaving x‖) = -Real.log ‖e.leaving x‖ := by
      push_cast
      ring
    change Real.exp (g (e.leaving x)) ^ 2 = _
    rw [h4, ← Real.exp_nat_mul, h5, Real.exp_neg, Real.exp_log hr, one_div]

/-- The estimate for square integrable sources, with integrals. -/
lemma exists_staying_integral (hWI : WeightedIdentity) (mol : Molecule) (e : Division n m q)
    {D E lam : ℝ} {𝒞 K : Set (Config m)} (hD : 0 < D) (h𝒞 : IsDirectionCone 𝒞) (hK : IsCompact K)
    (hK𝒞 : K ⊆ 𝒞) (hlam : 0 < lam) :
    ∃ β > 0, ∃ a > 0, ∃ δ > 0, ∃ R₀ > 0, ∃ Q > 0, ∀ R ≥ R₀, ∀ f v lv dv,
      IsWeightedPatch e K a δ R f v lv dv →
      MemLp (fun x => Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) • v x) 2 volume →
      MemLp (fun x => Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) •
        mol.shifted E v lv x) 2 volume →
      MemLp (fun x => Real.exp (e.exponent D f x) • v x) 2 volume ∧
      MemLp (fun x => Real.exp (e.exponent D f x + β * ‖e.staying x‖) • v x) 2 volume ∧
      ∫ x, ‖Real.exp (e.exponent D f x + β * ‖e.staying x‖) • v x‖ ^ 2 ≤
        Q * ((∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) +
          ∫ x, ‖Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) •
            mol.shifted E v lv x‖ ^ 2) := by
  obtain ⟨c, hc, hsupp⟩ := exists_support_subset_farRegion e h𝒞 hK hK𝒞
  obtain ⟨a, ha, R₁, hR₁, B, hB, c₁, hc₁, C, hC, hpt⟩ := exists_staying_pointwise mol e hc hD hlam
    (by positivity : 0 < lam / D)
  obtain ⟨CE, hCE, hen⟩ := exists_energy_add mol n E B
  set CH : ℝ := q * mol.numNuclei * (4 * CE) with hCH
  have hCH0 : 0 ≤ CH := by positivity
  set ε : ℝ := c₁ / (2 * ((C + 1) * (1 + CH))) with hε
  have hε0 : 0 < ε := by positivity
  set K₁ : ℝ := Real.exp ((lam + D) * (1 / ε) ^ 2) ^ 2 with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set δ : ℝ := min 1 (c₁ / (4 * (2 * CE + 1 + C))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set K₃ : ℝ := Real.exp (lam - 3 / 2 * Real.log (lam / 3)) with hK₃
  have hK₃0 : 0 < K₃ := Real.exp_pos _
  set K₄ : ℝ := Real.exp (2 * lam) ^ 2 with hK₄
  have hK₄0 : 0 < K₄ := by positivity
  refine ⟨lam / (4 * (q + 1)), by positivity, a, ha, δ, hδ0, max R₁ (4 * C / c₁),
    lt_max_of_lt_left (by linarith), K₃ * (2 / c₁) * ((2 * CE + 2 + C * CH) * K₄ +
      C * K₁ * (1 + CH) + 1), by positivity, fun R hR f v lv dv hv hu₀ hS₀ => ?_⟩
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hR₁.trans hRR₁
  have hR0 : 0 < R := by linarith
  have hρ : C * (1 / R) ≤ c₁ / 4 := by
    have h1 : 4 * C / c₁ ≤ R := (le_max_right _ _).trans hR
    rw [div_le_iff₀ hc₁] at h1
    rw [mul_one_div, div_le_iff₀ hR0]
    linarith
  set s := farRegion e c a δ R f with hs
  have hsc : IsClosed s := isClosed_farRegion e c a δ hR0 hv.smooth
  have hv0 : ∀ x ∉ s, v x = 0 := hsupp a δ R f v lv dv hv
  obtain ⟨g₁, g₂, hg⟩ := exists_isExtension hv.smooth D hR0
  obtain ⟨hgeo, ⟨M, hM⟩, hpt⟩ := hpt δ hδ0 hδ1 R hRR₁ f g₁ g₂ hv.smooth hg
  specialize hpt v dv
  have hcmp := fun x (hx : x ∈ s) => stayingWeight_comparison hg hR0 hD hlam hx (hgeo x hx).1
    (hgeo x hx).2.1
  set Φ : Config n → ℝ := stayingWeight e lam g₁ g₂ with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_stayingWeight hg
  have hvm := hv.memH2.hasH1Gradient.memLp.aestronglyMeasurable
  have hsh := ae_shifted_eq_zero (mol := mol) (E := E) hv.memH2 hsc hv0
  -- The weighted functions are square integrable.
  have hexp : ∀ (A A' : ℝ) (z : ℂ), A ≤ A' → ‖Real.exp A • z‖ ≤ ‖Real.exp A' • z‖ := by
    intro A A' z h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (norm_nonneg _)
  have hexp2 : ∀ (A A' : ℝ) (z : ℂ), A ≤ 2 * lam + A' →
      ‖Real.exp A • z‖ ≤ ‖Real.exp (2 * lam) • Real.exp A' • z‖ := by
    intro A A' z h
    rw [smul_smul, ← Real.exp_add]
    exact hexp _ _ _ h
  have hu : MemLp (fun x => Real.exp (Φ x) • v x) 2 volume := by
    refine (hu₀.const_smul (Real.exp (2 * lam))).mono
      ((Real.continuous_exp.comp hΦs.continuous).aestronglyMeasurable.smul hvm)
      (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · exact hexp2 _ _ _ (hcmp x hx).1
    · simp [hv0 x hx]
  have hS1 : ∀ᵐ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ≤ ‖Real.exp (2 * lam) •
      Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) • mol.shifted E v lv x‖ := by
    filter_upwards [hsh] with x hx
    by_cases hxs : x ∈ s
    · exact hexp2 _ _ _ (hcmp x hxs).1
    · simp [hx hxs]
  have hS : MemLp (fun x => Real.exp (Φ x) • mol.shifted E v lv x) 2 volume :=
    (hS₀.const_smul (Real.exp (2 * lam))).mono
      ((Real.continuous_exp.comp hΦs.continuous).aestronglyMeasurable.smul
        hv.memH2.memLp_shifted.aestronglyMeasurable) hS1
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable
      (fun x => Real.exp (e.exponent D f x + t * ‖e.staying x‖) • v x) volume := by
    intro t
    have h1 : Continuous fun x => Real.exp (g₁ (e.leaving x) + t * ‖e.staying x‖) :=
      Real.continuous_exp.comp ((hg.smooth₁.continuous.comp e.continuous_leaving).add
        (continuous_const.mul e.continuous_staying.norm))
    refine (h1.aestronglyMeasurable.smul hvm).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ s
    · have h2 : g₁ (e.leaving x) = e.exponent D f x := by
        rw [(hg.eq₁ _ hx.1).self_of_nhds, radialWeight, Division.exponent]
        ring
      simp only [Pi.smul_apply', h2]
    · simp [hv0 x hx]
  have hU : MemLp (fun x => Real.exp (e.exponent D f x) • v x) 2 volume := by
    refine hu₀.mono (by simpa using hmeas 0) (ae_of_all _ fun x => hexp _ _ _ ?_)
    have : 0 ≤ 2 * lam * ‖e.staying x‖ := by positivity
    linarith
  -- The energies with the two smaller weights.
  obtain ⟨hℓ₁s, hℓ₁⟩ := logWeight_spec e
  set ℓ₁ : Config n → ℝ := fun x => -(3 / 2) * Real.log (quarticNorm (e.staying x)) with hℓ₁def
  obtain ⟨ℓ₂, hℓ₂s, hℓ₂⟩ := exists_logWeight e hR1
  obtain ⟨p1, p2⟩ := hen s v lv dv Φ ℓ₁ hv.memH2 hsc hv0 hΦs hℓ₁s (fun x hx => (hgeo x hx).2.2)
    (fun x _ => (hℓ₁ x).1) (fun x _ => (hℓ₁ x).2.1) hu hS
  obtain ⟨r1, r2⟩ := hen s v lv dv Φ ℓ₂ hv.memH2 hsc hv0 hΦs hℓ₂s (fun x hx => (hgeo x hx).2.2)
    (fun x hx => (hℓ₂ x hx.1).1) (fun x hx => (hℓ₂ x hx.1).2.1) hu hS
  have w1 : ∀ x, ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2 =
      1 / quarticNorm (e.staying x) ^ 3 * ‖Real.exp (Φ x) • v x‖ ^ 2 := by
    intro x
    rw [Real.exp_add, mul_comm, mul_smul, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, (hℓ₁ x).2.2]
  have w2 : ∀ x, ‖Real.exp (Φ x + ℓ₂ x) • v x‖ ^ 2 =
      1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ s
    · rw [Real.exp_add, mul_comm, mul_smul, norm_smul, mul_pow,
        Real.norm_of_nonneg (Real.exp_pos _).le, (hℓ₂ x hx.1).2.2.1]
    · simp [hv0 x hx]
  obtain ⟨hw1, hw2⟩ := weighted_inequality_source hWI hv.memH2 hsc hv0 hM hu hS
  have hz := ae_weightedGradient_eq_zero Φ hv.memH2.hasH1Gradient hsc hv0
  obtain ⟨iH, hH⟩ := integral_inverseSquares_le mol e p1
  -- The integrable functions.
  have iu := hu.integrable_norm_pow two_ne_zero
  have i1 : Integrable fun x => quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
      ‖Real.exp (Φ x) • v x‖ ^ 2 := by
    refine iu.mono' (((contDiff_quarticNorm_rpow _).continuous.comp
      e.continuous_staying).aestronglyMeasurable.mul iu.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have h1 : quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_quarticNorm _) (by norm_num)
    have h2 := quarticNorm_pos (e.staying x)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have i2 : Integrable fun x => 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2 := by
    simpa only [w2] using r1.memLp.integrable_norm_pow two_ne_zero
  have iU := hU.integrable_norm_pow two_ne_zero
  have iS := hS.integrable_norm_pow two_ne_zero
  have iD := hM.integrable_weightedDensity (mol := mol) hv0 hw1 hz
  have iA := (hM.memLp_weightedDrift hv0 hw1 hz).integrable_norm_pow two_ne_zero
  -- The gradient in the electrons that leave.
  have g1 : ∀ᵐ x, 1 / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3,
      ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
      2 * ∑ i, ‖weightedGradient (fun x => Φ x + ℓ₂ x) v dv i x‖ ^ 2 +
        1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2 := by
    filter_upwards [hz] with x hx
    by_cases hxs : x ∈ s
    swap
    · simp only [hx hxs, hv0 x hxs, norm_zero, smul_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero, add_zero]
      positivity
    have h1 : ∀ i, 1 / ‖e.leaving x‖ * ‖weightedGradient Φ v dv i x‖ ^ 2 ≤
        2 * ‖weightedGradient (fun x => Φ x + ℓ₂ x) v dv i x‖ ^ 2 +
          2 * (partialDeriv i ℓ₂ x ^ 2 * ‖Real.exp (Φ x + ℓ₂ x) • v x‖ ^ 2) := by
      intro i
      rw [← (hℓ₂ x hxs.1).2.2.1]
      exact norm_sq_weightedGradient_le (hΦs.differentiable (by simp) x)
        (hℓ₂s.differentiable (by simp) x) i
    have hinj : Function.Injective fun p : Fin m × Fin 3 => (e (.inl p.1), p.2) := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      simpa using h
    have h2 : ∑ p : Fin m × Fin 3, ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤
        ∑ i, ‖weightedGradient Φ v dv i x‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun i => ‖weightedGradient Φ v dv i x‖ ^ 2) hinj.injOn]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right (hℓ₂ x hxs.1).2.2.2
      (sq_nonneg ‖Real.exp (Φ x + ℓ₂ x) • v x‖)
    have h5 : 0 ≤ 1 / ‖e.leaving x‖ := by positivity
    rw [← w2]
    linarith [mul_le_mul_of_nonneg_left h2 h5]
  have iG2 : Integrable fun x => 2 * ∑ i, ‖weightedGradient (fun x => Φ x + ℓ₂ x) v dv i x‖ ^ 2 :=
    (integrable_finsetSum _ fun i _ =>
      (r1.memLp_gradient i).integrable_norm_pow two_ne_zero).const_mul 2
  have iG : Integrable fun x => 1 / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3,
      ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2 := by
    refine (iG2.add i2).mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ (Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
        (hw1.memLp_gradient _).aestronglyMeasurable.norm.pow 2)
      simp only [one_div]
      exact e.continuous_leaving.norm.measurable.inv.aestronglyMeasurable
    · filter_upwards [g1] with x hx
      rwa [Real.norm_of_nonneg (by positivity)]
  have hG : ∫ x, 1 / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3,
      ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2 ≤ (2 * CE + 1) *
      ((∫ x, 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2) := by
    refine (integral_mono_ae iG (iG2.add i2) g1).trans ?_
    have h1 := integral_add iG2 i2
    have h2 : 0 ≤ ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    simp only [w2] at r2
    refine (le_of_eq h1).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      (r1.memLp_gradient i).integrable_norm_pow two_ne_zero]
    linarith
  -- The powers of `N`.
  have n1 : ∀ x, 1 / quarticNorm (e.staying x) ^ 2 * ‖Real.exp (Φ x) • v x‖ ^ 2 ≤
      ε * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ s
    swap
    · simp [hv0 x hx]
    have hN0 := quarticNorm_pos (e.staying x)
    rcases le_total ((1 / ε) ^ 2) (quarticNorm (e.staying x)) with h1 | h1
    · have h2 := mul_le_mul_of_nonneg_right (inverse_sq_le hε0 h1 hN0)
        (sq_nonneg ‖Real.exp (Φ x) • v x‖)
      have h3 : 0 ≤ K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by positivity
      linarith
    · have h2 : ‖Real.exp (Φ x) • v x‖ ^ 2 ≤ K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (hexp _ _ (v x) ((hcmp x hx).2.1 _ h1)) 2
        rwa [Real.exp_add, mul_smul, norm_smul (Real.exp ((lam + D) * (1 / ε) ^ 2)), mul_pow,
          Real.norm_of_nonneg (Real.exp_pos _).le] at h3
      have h3 : 1 / quarticNorm (e.staying x) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (one_le_quarticNorm _)
      have h4 := mul_le_of_le_one_left (sq_nonneg ‖Real.exp (Φ x) • v x‖) h3
      have h5 : 0 ≤ ε * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        ‖Real.exp (Φ x) • v x‖ ^ 2) := by positivity
      linarith
  -- The integral of the pointwise estimate.
  have main : ∀ᵐ x, c₁ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        ‖Real.exp (Φ x) • v x‖ ^ 2 + 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) ≤
      weightedDensity mol Φ v dv x + δ * (1 / ‖e.leaving x‖ * ∑ p : Fin m × Fin 3,
        ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2) +
      C * ((δ + 1 / R) * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        ε * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 +
        inverseSquares mol (e.staying x) * ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2) := by
    filter_upwards [hpt, hz] with x h1 h2
    by_cases hx : x ∈ s
    swap
    · simp [weightedDensity, hessianForm, h2 hx, hv0 x hx]
    specialize h1 hx
    have hr0 : 0 < ‖e.leaving x‖ := hR0.trans_le hx.1
    have h3 : 1 / ‖e.leaving x‖ ^ 2 * ‖Real.exp (Φ x) • v x‖ ^ 2 ≤
        1 / R * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) := by
      have h4 : 1 / ‖e.leaving x‖ ≤ 1 / R := one_div_le_one_div_of_le hR0 hx.1
      calc _ = 1 / ‖e.leaving x‖ * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 (n1 x)) hC
    rw [w1 x]
    refine le_trans (le_of_eq (by ring)) (h1.trans ?_)
    refine le_trans (le_of_eq (?_ : _ = weightedDensity mol Φ v dv x + δ * (1 / ‖e.leaving x‖ *
      ∑ p : Fin m × Fin 3, ‖weightedGradient Φ v dv (e (.inl p.1), p.2) x‖ ^ 2) +
      (C * (δ * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2)) +
      C * (1 / ‖e.leaving x‖ ^ 2 * ‖Real.exp (Φ x) • v x‖ ^ 2 +
        1 / quarticNorm (e.staying x) ^ 2 * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      C * (inverseSquares mol (e.staying x) * (1 / quarticNorm (e.staying x) ^ 3 *
        ‖Real.exp (Φ x) • v x‖ ^ 2))))) ?_
    · ring
    · linarith
  have hS2 : ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2 ≤ K₄ * ∫ x, ‖Real.exp
      (e.exponent D f x + 2 * lam * ‖e.staying x‖) • mol.shifted E v lv x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae iS ((hS₀.integrable_norm_pow two_ne_zero).const_mul K₄) ?_
    filter_upwards [hS1] with x hx
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [norm_smul (Real.exp (2 * lam)), mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have hP : ∫ x, 1 / quarticNorm (e.staying x) ^ 3 * ‖Real.exp (Φ x) • v x‖ ^ 2 ≤
      ε * (∫ x, quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        K₁ * ∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul ε)
      (iU.const_mul K₁)]
    refine integral_mono (by simpa only [w1] using p1.memLp.integrable_norm_pow two_ne_zero)
      ((i1.const_mul ε).add (iU.const_mul K₁)) fun x => (mul_le_mul_of_nonneg_right ?_
        (sq_nonneg _)).trans (n1 x)
    have hN1 := one_le_quarticNorm (e.staying x)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN1 (by norm_num))
  have hH' : ∫ x, inverseSquares mol (e.staying x) * ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2 ≤
      CH * (ε * (∫ x, quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        ‖Real.exp (Φ x) • v x‖ ^ 2) + K₁ * (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) +
          ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2) := by
    simp only [w1] at p2
    have h1 := p2.trans (mul_le_mul_of_nonneg_left (add_le_add hP le_rfl) hCE)
    refine hH.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_four)
      (by positivity)).trans (le_of_eq ?_))
    rw [hCH]
    ring
  have iP := (((i2.const_mul (δ + 1 / R)).add (i1.const_mul ε)).add (iU.const_mul K₁)).add iH
  have tot := integral_mono_ae ((i1.add i2).const_mul c₁)
    ((iD.add (iG.const_mul δ)).add (iP.const_mul C)) main
  have t1 : ∫ x, c₁ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
      ‖Real.exp (Φ x) • v x‖ ^ 2 + 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) =
      c₁ * ((∫ x, quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
        ∫ x, 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) := by
    rw [integral_const_mul, integral_add i1 i2]
  have t2 : ∫ x, ((δ + 1 / R) * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      ε * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 +
      inverseSquares mol (e.staying x) * ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2) =
      (δ + 1 / R) * (∫ x, 1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      ε * (∫ x, quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      K₁ * (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) +
      ∫ x, inverseSquares mol (e.staying x) * ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2 := by
    have k1 := i2.const_mul (δ + 1 / R)
    have k2 := i1.const_mul ε
    have k3 := iU.const_mul K₁
    refine (integral_add ((k1.add k2).add k3) iH).trans ?_
    refine congrArg (· + _) ((integral_add (k1.add k2) k3).trans ?_)
    rw [integral_const_mul K₁]
    refine congrArg (· + _) ((integral_add k1 k2).trans ?_)
    rw [integral_const_mul, integral_const_mul]
  have t3 := integral_add (iD.add (iG.const_mul δ)) (iP.const_mul C)
  have t4 := integral_add iD (iG.const_mul δ)
  rw [integral_const_mul] at t4
  have tot' := (le_of_eq t1.symm).trans (tot.trans (le_of_eq t3))
  have t5 := integral_const_mul (μ := (volume : Measure (Config n))) C fun x =>
    (δ + 1 / R) * (1 / ‖e.leaving x‖ * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      ε * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) * ‖Real.exp (Φ x) • v x‖ ^ 2) +
      K₁ * ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 +
      inverseSquares mol (e.staying x) * ‖Real.exp (Φ x + ℓ₁ x) • v x‖ ^ 2
  rw [t2] at t5
  have tot'' := tot'.trans (add_le_add (le_of_eq t4) (le_of_eq t5))
  have hA : ∫ x, weightedDensity mol Φ v dv x ≤
      ∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2 := by
    have : 0 ≤ ∫ x, ‖weightedDrift Φ v dv x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  have n0 : ∀ x, 0 ≤ quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
      ‖Real.exp (Φ x) • v x‖ ^ 2 := fun x => by
    have := quarticNorm_pos (e.staying x)
    positivity
  have fin := final_algebra hC hCE (integral_nonneg n0)
    (integral_nonneg fun x => by positivity) (integral_nonneg fun x => sq_nonneg _) hδ0.le hδ1
    tot'' hA hG hH' ?_ ?_ hρ hc₁
  rotate_left
  · have h1 : C * ε * (1 + CH) = c₁ / 2 * (C / (C + 1)) := by
      rw [hε]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  · have h1 : δ ≤ c₁ / (4 * (2 * CE + 1 + C)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- The function with the exponential weight.
  have hlast : ∀ x, ‖Real.exp (e.exponent D f x + lam / (4 * (q + 1)) * ‖e.staying x‖) •
      v x‖ ^ 2 ≤ K₃ * (quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        ‖Real.exp (Φ x) • v x‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ s
    · have h1 := mul_le_mul_of_nonneg_right (hcmp x hx).2.2 (sq_nonneg ‖v x‖)
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h1.trans (le_of_eq (by ring))
    · simp [hv0 x hx]
  have hV : MemLp (fun x => Real.exp (e.exponent D f x + lam / (4 * (q + 1)) *
      ‖e.staying x‖) • v x) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm (hmeas _)).2 ((i1.const_mul K₃).mono'
      ((hmeas _).norm.pow 2) (ae_of_all _ fun x => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hlast x
  refine ⟨hU, hV, ?_⟩
  have h1 := integral_mono (hV.integrable_norm_pow two_ne_zero) (i1.const_mul K₃) hlast
  rw [integral_const_mul] at h1
  have hJ0 : 0 ≤ ∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hS0 : 0 ≤ ∫ x, ‖Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) •
    mol.shifted E v lv x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine h1.trans ?_
  generalize (∫ x, quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
    ‖Real.exp (Φ x) • v x‖ ^ 2) = I1 at *
  generalize (∫ x, ‖Real.exp (e.exponent D f x) • v x‖ ^ 2) = J at *
  generalize (∫ x, ‖Real.exp (Φ x) • mol.shifted E v lv x‖ ^ 2) = S at *
  generalize (∫ x, ‖Real.exp (e.exponent D f x + 2 * lam * ‖e.staying x‖) •
    mol.shifted E v lv x‖ ^ 2) = S₀ at *
  have z1 : 0 ≤ 2 * CE + 2 + C * CH := by positivity
  have z2 : 0 ≤ C * K₁ * (1 + CH) := by positivity
  have h2 : c₁ / 2 * I1 ≤ ((2 * CE + 2 + C * CH) * K₄ + C * K₁ * (1 + CH) + 1) * (J + S₀) := by
    have h3 := mul_le_mul_of_nonneg_left hS2 z1
    have h4 : 0 ≤ (2 * CE + 2 + C * CH) * K₄ * J := by positivity
    have h5 : 0 ≤ C * K₁ * (1 + CH) * S₀ := by positivity
    linarith
  calc K₃ * I1 = K₃ * (2 / c₁) * (c₁ / 2 * I1) := by field_simp
    _ ≤ K₃ * (2 / c₁) * (((2 * CE + 2 + C * CH) * K₄ + C * K₁ * (1 + CH) + 1) * (J + S₀)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **An exponential weight in the electrons that stay.** -/
theorem stayingEstimate (hWI : WeightedIdentity) : StayingEstimate := by
  intro mol n m q e D L 𝒞 K _ hD h𝒞 hK hK𝒞 lam hlam
  obtain ⟨β, hβ, a, ha, δ, hδ, R₀, hR₀, Q, hQ, h⟩ := exists_staying_integral hWI mol e
    (E := L - 1 / 2 * D ^ 2) hD h𝒞 hK hK𝒞 (half_pos hlam)
  have h2 : 2 * (lam / 2) = lam := by ring
  rw [h2] at h
  refine ⟨β, hβ, a, ha, δ, hδ, R₀, hR₀, Real.toNNReal √Q, fun R hR f v lv dv hv hu => ?_⟩
  by_cases hS : MemLp (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
      mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume
  swap
  · have h1 : eLpNorm (fun x => Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
        mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume = ⊤ := by
      by_contra h
      exact hS (lt_top_iff_ne_top.2 h)
    rw [h1, add_top, ENNReal.mul_top]
    · exact le_top
    · exact ENNReal.coe_ne_zero.2 (Real.toNNReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  obtain ⟨hU, hV, h3⟩ := h R hR f v lv dv hv hu hS
  rw [← toReal_eLpNorm_sq hV, ← toReal_eLpNorm_sq hU, ← toReal_eLpNorm_sq hS] at h3
  rw [← ENNReal.toReal_le_toReal hV.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨hU.eLpNorm_ne_top, hS.eLpNorm_ne_top⟩)), ENNReal.toReal_mul,
    ENNReal.toReal_add hU.eLpNorm_ne_top hS.eLpNorm_ne_top, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero |>.1 ?_
  refine h3.trans ?_
  rw [mul_pow, Real.sq_sqrt hQ.le]
  refine mul_le_mul_of_nonneg_left ?_ hQ.le
  have h4 := mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm (fun x =>
    Real.exp (e.exponent D f x) • v x) 2 volume)) (ENNReal.toReal_nonneg (a := eLpNorm (fun x =>
      Real.exp (e.exponent D f x + lam * ‖e.staying x‖) •
        mol.shifted (L - 1 / 2 * D ^ 2) v lv x) 2 volume))
  nlinarith

end MolecularGround
