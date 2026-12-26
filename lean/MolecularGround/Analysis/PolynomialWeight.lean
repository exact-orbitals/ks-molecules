module

public import MolecularGround.Analysis.FarWeight

/-!
# A weight that grows like the solution

The weight is `D|X| + f(X) - A log |X|`, where `f` is homogeneous of degree one with small
derivatives. In the direction of `X` the second derivative of `D|X| + f(X)` is zero, so the second
derivative of the logarithm is left. For large `A` it dominates the Coulomb force on the electrons
that leave, which is `O(|X|⁻²)`. This gives the lower bound `|X|⁻²` for the density of the weighted
inequality (`exists_polynomial_pointwise`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-! ## The second derivative of a homogeneous function -/

section Homogeneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {X : E}

/-- The derivative of a homogeneous function of degree one is constant along rays. -/
lemma fderiv_smul_of_homogeneous (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X) {t : ℝ} (ht : 0 < t) (hX : X ≠ 0) :
    fderiv ℝ f (t • X) = fderiv ℝ f X := by
  have ho : ∀ Y : E, Y ≠ 0 → DifferentiableAt ℝ f Y := fun Y hY =>
    (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hY)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun Y => f (t • Y)) ((fderiv ℝ f (t • X)).comp
      (t • ContinuousLinearMap.id ℝ E)) X :=
    (ho _ (smul_ne_zero ht.ne' hX)).hasFDerivAt.comp X
      ((hasFDerivAt_id X).const_smul t)
  have h2 : HasFDerivAt (fun Y => f (t • Y)) (t • fderiv ℝ f X) X := by
    simp only [hom t ht]
    exact (ho X hX).hasFDerivAt.const_mul t
  ext w
  have h3 := congrArg (fun A => A w) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at h3
  exact mul_left_cancel₀ ht.ne' h3

/-- The second derivative of a homogeneous function of degree one vanishes along the ray. -/
lemma fderiv_fderiv_self_of_homogeneous (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X) (hX : X ≠ 0) :
    fderiv ℝ (fderiv ℝ f) X X = 0 := by
  have h0 := hf.contDiffAt (isOpen_compl_singleton.mem_nhds hX)
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) X :=
    (h0.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t : ℝ => t • X) X 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const X
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • X)) (fderiv ℝ (fderiv ℝ f) X X) 1 := by
    have h4 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) X) ((1 : ℝ) • X) := by
      rw [one_smul]
      exact h1.hasFDerivAt
    exact h4.comp_hasDerivAt 1 h2
  have h5 : (fun t : ℝ => fderiv ℝ f (t • X)) =ᶠ[𝓝 1] fun _ => fderiv ℝ f X := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact fderiv_smul_of_homogeneous hf hom ht hX
  exact (h3.congr_of_eventuallyEq h5.symm).unique (hasDerivAt_const (1 : ℝ) _)

/-- The second derivative of a homogeneous function of degree one sees only the part of `w` across
the ray. -/
lemma abs_secondAlong_le_of_homogeneous (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X) (hX : X ≠ 0) {M : ℝ}
    (hM : ‖iteratedFDeriv ℝ 2 f X‖ ≤ M) (w : E) :
    |secondAlong f X w| ≤ M * (‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2) := by
  have hr : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 hX
  have h0 := hf.contDiffAt (isOpen_compl_singleton.mem_nhds hX)
  have h1 := fderiv_fderiv_self_of_homogeneous hf hom hX
  have hs : IsSymmSndFDerivAt ℝ f X := h0.isSymmSndFDerivAt (by simp)
  set c : ℝ := ⟪X, w⟫_ℝ / ‖X‖ ^ 2 with hc
  have h2 : ∀ u, fderiv ℝ (fderiv ℝ f) X u X = 0 := fun u => by
    rw [hs.eq u X, h1, zero_apply]
  have h3 : secondAlong f X w = secondAlong f X (w - c • X) := by
    simp only [secondAlong, map_sub, map_smul, h1, h2, smul_zero, sub_zero]
  have h4 : ‖w - c • X‖ ^ 2 = ‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm, hc]
    field_simp
    ring
  rw [h3, ← h4]
  exact (abs_secondAlong_le f X _).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))

end Homogeneous

/-- The second derivative of the weight from below. In the direction of `X` only the logarithm
contributes. -/
lemma le_secondAlong_radialWeight_of_homogeneous {D A δ : ℝ} {f : Config m → ℝ} {X : Config m}
    (hX : 0 < ‖X‖) (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hom : ∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X)
    (h2 : ‖iteratedFDeriv ℝ 2 f X‖ ≤ δ * ‖X‖⁻¹) (hD : δ + A / ‖X‖ ≤ D) (w : Config m) :
    A / ‖X‖ ^ 2 * (⟪X, w⟫_ℝ / ‖X‖) ^ 2 ≤ secondAlong (radialWeight D (-A) f) X w := by
  have hX0 : X ≠ 0 := norm_pos_iff.1 hX
  have h3 := (abs_le.1 (abs_secondAlong_le_of_homogeneous hf hom hX0 h2 w)).1
  have h4 : 0 ≤ ‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2 := by
    have h5 : |⟪X, w⟫_ℝ / ‖X‖| ≤ ‖w‖ := by
      rw [abs_div, abs_norm, div_le_iff₀ hX, mul_comm]
      exact abs_real_inner_le_norm X w
    have := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at this
    linarith
  rw [secondAlong_radialWeight hX hf]
  set P := (⟪X, w⟫_ℝ / ‖X‖) ^ 2
  set W := ‖w‖ ^ 2
  set r := ‖X‖
  have h6 : 0 ≤ (D - (δ + A / r)) * ((W - P) * r⁻¹) :=
    mul_nonneg (sub_nonneg.2 hD) (mul_nonneg h4 (inv_nonneg.2 hX.le))
  have h7 : D * ((W - P) / r) + -(δ * r⁻¹ * (W - P)) + -A * ((W - 2 * P) / r ^ 2) =
      A / r ^ 2 * P + (D - (δ + A / r)) * ((W - P) * r⁻¹) := by
    field_simp
    ring
  linarith

/-! ## The lower bound -/

/-- **The pointwise estimate.** For a large number `A` the density of the weighted inequality is at
least `|X|⁻² |e^F v|²`. -/
lemma exists_polynomial_pointwise (mol : Molecule) (e : Division n m q) {c a D : ℝ} (hc : 0 < c)
    (ha : 2 * a ≤ c) (hD : 0 < D) : ∃ A₀ > 0, ∀ A ≥ A₀, ∃ R₀ ≥ 1, ∀ δ ≤ 1, δ ≤ D / 4 →
    ∀ R ≥ R₀, ∀ f g : Config m → ℝ, ContDiffOn ℝ ∞ f {0}ᶜ →
    (∀ t : ℝ, 0 < t → ∀ X, f (t • X) = t * f X) → ContDiff ℝ ∞ g →
    (∀ X, R ≤ ‖X‖ → g =ᶠ[𝓝 X] radialWeight D (-A) f) →
    ∀ (v : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ), ∀ᵐ x, x ∈ farRegion e c a δ R f →
      (‖e.leaving x‖ ^ 2)⁻¹ * ‖Real.exp (g (e.leaving x)) • v x‖ ^ 2 ≤
        weightedDensity mol (fun y => g (e.leaving y)) v dv x := by
  obtain ⟨R₁, hR₁, C₂, hC₂, hforce⟩ := farForce_le mol e hc ha
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨4 / D ^ 2 * (2 + C₂ * (D + 2)), by positivity, fun A hA => ?_⟩
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  obtain ⟨C₁, hC₁, hb⟩ := exists_farWeight_bound m D (-A)
  refine ⟨max 1 (max R₁ (max A (max (4 * A / D) (1 / 4 * (N ^ 2 * C₁))))), le_max_left _ _,
    fun δ hδ1 hδD R hR f g hf hom hg hfg v dv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hR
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
  have hAr : A / r ≤ 1 := by
    rw [div_le_one hr0]
    linarith
  have hAD : A / r ≤ D / 4 := by
    rw [div_le_iff₀ hr0]
    have := hR4.trans hrR
    rw [div_le_iff₀ hD] at this
    linarith
  have b4 : 1 / 4 * |Δ (Δ F) x| ≤ 1 / r ^ 2 := by
    have h1 := hbx 4 (by simp)
    have h2 : r ^ (1 - (4 : ℕ) : ℤ) = (r ^ 3)⁻¹ := by
      have h3 : (1 - (4 : ℕ) : ℤ) = -(3 : ℕ) := by norm_num
      rw [h3, zpow_neg, zpow_natCast]
    rw [h2] at h1
    calc _ ≤ 1 / 4 * (N ^ 2 * (C₁ * (r ^ 3)⁻¹)) :=
          mul_le_mul_of_nonneg_left ((abs_bilaplacian_le_norm hFs x).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))) (by norm_num)
      _ = 1 / 4 * (N ^ 2 * C₁) / r ^ 3 := by ring
      _ ≤ r / r ^ 3 := by
          gcongr
          exact hR5.trans hrR
      _ = 1 / r ^ 2 := by field_simp
  -- The first derivative.
  have d1 : ∀ w : Config n, |fderiv ℝ F x w - D * (⟪X, e.leaving w⟫_ℝ / r)| ≤
      (δ + A / r) * ‖e.leaving w‖ := by
    intro w
    rw [hF, fderiv_leaving hg, (hfg _ hrR).fderiv_eq]
    have h1 := abs_fderiv_radialWeight_sub_le (D := D) (κ := -A) (δ := δ) hr0 hf
      (by simpa using hd 1 (by simp)) (e.leaving w)
    rwa [abs_neg, abs_of_pos hA0] at h1
  have b1 : ‖∇ F x‖ ≤ D + 2 := by
    rw [norm_gradient_eq, norm_iteratedFDeriv_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_
    have h1 : |⟪X, e.leaving w⟫_ℝ / r| ≤ ‖e.leaving w‖ := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0, mul_comm]
      exact abs_real_inner_le_norm _ _
    have h2 : (δ + A / r) * ‖e.leaving w‖ ≤ 2 * ‖e.leaving w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3 : |D * (⟪X, e.leaving w⟫_ℝ / r)| ≤ D * ‖e.leaving w‖ := by
      rw [abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left h1 hD.le
    have h4 := abs_sub_abs_le_abs_sub (fderiv ℝ F x w) (D * (⟪X, e.leaving w⟫_ℝ / r))
    have h5 := mul_le_mul_of_nonneg_left (norm_leaving_le e w) (by linarith : 0 ≤ D + 2)
    rw [Real.norm_eq_abs]
    linarith [d1 w]
  have hp : D / 2 ≤ ⟪X, e.leaving (∇ F x)⟫_ℝ / r := by
    have h1 := (abs_le.1 (d1 (e.join X 0))).1
    rw [e.leaving_join, real_inner_self_eq_norm_sq] at h1
    have h2 : fderiv ℝ F x (e.join X 0) = ⟪X, e.leaving (∇ F x)⟫_ℝ := by
      rw [← e.inner_join_zero, real_inner_comm, inner_gradient_left]
    have h3 : D * (r ^ 2 / r) = D * r := by field_simp
    rw [h2, h3] at h1
    rw [le_div_iff₀ hr0]
    have h4 : (δ + A / r) * r ≤ D / 2 * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
    linarith
  -- The second derivative.
  have d2 : ∀ w : Config n, A / r ^ 2 * (⟪X, e.leaving w⟫_ℝ / r) ^ 2 ≤ secondAlong F x w := by
    intro w
    rw [hF, secondAlong_leaving hg, secondAlong_congr (hfg _ hrR)]
    exact le_secondAlong_radialWeight_of_homogeneous hr0 hf hom
      (by simpa using hd 2 (by simp)) (by linarith) _
  have d2' : ∀ w : Config n, 0 ≤ secondAlong F x w := fun w =>
    le_trans (by positivity) (d2 w)
  -- The potential.
  have hstay : e.staying (∇ F x) = 0 := staying_gradient_leaving hg x
  have p2 : fderiv ℝ mol.coulombEnergy x (∇ F x) ≤ C₂ * (D + 2) / r ^ 2 := by
    rw [hW]
    have h0 : ∀ i, pos (∇ F x) (e (.inr i)) = 0 := fun i => by
      rw [← e.pos_staying, hstay, pos_zero]
    have h1 : stayingForce mol e F x = 0 := by simp [stayingForce, hstay, pos_zero]
    have h2 := hforce δ R hR2 f x hx F (D + 2) b1 fun i k _ => by simp [pairForce, h0]
    rwa [h1, add_zero] at h2
  have p3 : (r ^ 2)⁻¹ ≤ weightPotential F x - fderiv ℝ mol.coulombEnergy x (∇ F x) := by
    rw [weightPotential_eq hFs]
    have h1 := d2 (∇ F x)
    have h2 : A / r ^ 2 * (D / 2) ^ 2 ≤ A / r ^ 2 * (⟪X, e.leaving (∇ F x)⟫_ℝ / r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)
    have h3 : (2 + C₂ * (D + 2)) / r ^ 2 ≤ A / r ^ 2 * (D / 2) ^ 2 := by
      have h4 : A / r ^ 2 * (D / 2) ^ 2 = A * D ^ 2 / 4 / r ^ 2 := by ring
      rw [h4]
      gcongr
      have h5 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ D ^ 2 / 4)
      have h6 : 4 / D ^ 2 * (2 + C₂ * (D + 2)) * (D ^ 2 / 4) = 2 + C₂ * (D + 2) := by field_simp
      linarith
    have h7 := le_abs_self (Δ (Δ F) x)
    have h8 : (2 + C₂ * (D + 2)) / r ^ 2 = 1 / r ^ 2 + (r ^ 2)⁻¹ + C₂ * (D + 2) / r ^ 2 := by ring
    linarith
  rw [weightedDensity, hessianForm_eq hFs, ← sub_mul]
  have h9 := mul_le_mul_of_nonneg_right p3 (sq_nonneg ‖Real.exp (F x) • v x‖)
  have h10 := d2' (WithLp.toLp 2 fun i => (weightedGradient F v dv i x).re)
  have h11 := d2' (WithLp.toLp 2 fun i => (weightedGradient F v dv i x).im)
  linarith

end MolecularGround
