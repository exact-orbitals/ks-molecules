module

public import MolecularGround.Analysis.QuarticNorm
public import MolecularGround.Analysis.Exchange

/-!
# The weight in the electrons that stay

Let `N` be `quarticNorm` of the positions of the electrons that stay. The weight is
`D|X| + f(X) + lam (N - √N) + D N²/|X|`. The term `N²/|X|` is there because `D|X|` alone is flat in
the direction of `X`. Where `N ≤ |X|`, the second derivative of the weight is
`≥ (lam/4) N^{-3/2} (∂N)² + 2D |X|⁻³ (|X| ∂N - N ∂|X|)²` up to `O(δ/|X|)`
(`le_secondAlong_stayingWeight`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

section Staying

variable {e : Division n m q} {g : Config q → ℝ}

lemma fderiv_staying (hg : ContDiff ℝ ∞ g) (x w : Config n) :
    fderiv ℝ (fun y => g (e.staying y)) x w = fderiv ℝ g (e.staying x) (e.staying w) := by
  have h1 : HasFDerivAt (fun y => g (e.stayingL y)) ((fderiv ℝ g (e.stayingL x)).comp e.stayingL)
      x := (hg.differentiable (by simp) _).hasFDerivAt.comp x e.stayingL.hasFDerivAt
  exact congrArg (fun A => A w) h1.fderiv

lemma secondAlong_staying (hg : ContDiff ℝ ∞ g) (x w : Config n) :
    secondAlong (fun y => g (e.staying y)) x w = secondAlong g (e.staying x) (e.staying w) :=
  secondAlong_comp_clm e.stayingL (hg.contDiffAt.of_le (by simp)) w

lemma contDiff_staying (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => g (e.staying x) :=
  hg.comp e.stayingL.contDiff

end Staying

/-- The function `lam (N - √N)`. -/
def quarticWeight (lam : ℝ) (y : Config q) : ℝ :=
  lam * (quarticNorm y - quarticNorm y ^ (1 / 2 : ℝ))

lemma contDiff_quarticNorm_rpow (d : ℝ) :
    ContDiff ℝ ∞ fun y : Config q => quarticNorm y ^ d :=
  contDiff_quarticNorm.rpow_const_of_ne fun y => (quarticNorm_pos y).ne'

lemma contDiff_quarticWeight (lam : ℝ) : ContDiff ℝ ∞ (quarticWeight (q := q) lam) :=
  contDiff_const.mul (contDiff_quarticNorm.sub (contDiff_quarticNorm_rpow _))

/-- The derivative of `lam (t - √t)`. -/
def quarticSlope (lam t : ℝ) : ℝ := lam * (1 - 1 / 2 * t ^ (-(1 / 2) : ℝ))

lemma quarticSlope_mem {lam t : ℝ} (hlam : 0 < lam) (ht : 1 ≤ t) :
    lam / 2 ≤ quarticSlope lam t ∧ quarticSlope lam t ≤ lam := by
  have h1 : t ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h2 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
  unfold quarticSlope
  constructor <;> nlinarith

lemma hasDerivAt_quarticSlope {lam t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => lam * (t - t ^ (1 / 2 : ℝ))) (quarticSlope lam t) t ∧
      HasDerivAt (quarticSlope lam) (lam / 4 * t ^ (-(3 / 2) : ℝ)) t := by
  constructor
  · refine (((hasDerivAt_id t).sub (Real.hasDerivAt_rpow_const (p := 1 / 2)
      (Or.inl ht.ne'))).const_mul lam).congr_deriv ?_
    rw [quarticSlope]
    norm_num
  · refine ((((Real.hasDerivAt_rpow_const (p := -(1 / 2)) (Or.inl ht.ne')).const_mul
      (1 / 2)).const_sub 1).const_mul lam).congr_deriv ?_
    norm_num
    ring

lemma quarticWeight_deriv (lam : ℝ) (y w : Config q) :
    fderiv ℝ (quarticWeight lam) y w =
        quarticSlope lam (quarticNorm y) * fderiv ℝ quarticNorm y w ∧
      secondAlong (quarticWeight lam) y w =
        lam / 4 * quarticNorm y ^ (-(3 / 2) : ℝ) * fderiv ℝ quarticNorm y w ^ 2 +
          quarticSlope lam (quarticNorm y) * secondAlong quarticNorm y w := by
  have hN := quarticNorm_pos y
  have h1 : DifferentiableAt ℝ (quarticNorm (q := q)) y :=
    contDiff_quarticNorm.differentiable (by simp) y
  constructor
  · have h2 : HasFDerivAt (quarticWeight lam)
        (quarticSlope lam (quarticNorm y) • fderiv ℝ quarticNorm y) y :=
      (hasDerivAt_quarticSlope hN).1.comp_hasFDerivAt y h1.hasFDerivAt
    rw [h2.fderiv]
    rfl
  · exact secondAlong_comp (contDiff_quarticNorm.contDiffAt.of_le (by simp))
      (ψ := fun t => lam * (t - t ^ (1 / 2 : ℝ))) (ψ₁ := quarticSlope lam)
      ((lt_mem_nhds hN).mono fun t ht => (hasDerivAt_quarticSlope ht).1)
      (hasDerivAt_quarticSlope hN).2 w

/-- The weight `D|X| + f(X) + lam (N - √N) + D N²/|X|`, where `g₁` is `D|X| + f(X)` and `g₂` is
`D/|X|` in the far region. -/
def stayingWeight (e : Division n m q) (lam : ℝ) (g₁ g₂ : Config m → ℝ) (x : Config n) : ℝ :=
  g₁ (e.leaving x) + quarticWeight lam (e.staying x) +
    quarticNorm (e.staying x) ^ 2 * g₂ (e.leaving x)

/-- The functions `g₁` and `g₂` are smooth and equal to `D|X| + f(X)` and `D/|X|` for `|X| ≥ R`. -/
structure IsExtension (D R : ℝ) (f g₁ g₂ : Config m → ℝ) : Prop where
  smooth₁ : ContDiff ℝ ∞ g₁
  smooth₂ : ContDiff ℝ ∞ g₂
  eq₁ : ∀ X, R ≤ ‖X‖ → g₁ =ᶠ[𝓝 X] radialWeight D 0 f
  eq₂ : ∀ X, R ≤ ‖X‖ → g₂ =ᶠ[𝓝 X] fun X => D * ‖X‖⁻¹

lemma contDiffOn_norm_inv : ContDiffOn ℝ ∞ (fun X : Config m => ‖X‖⁻¹) {0}ᶜ :=
  contDiffOn_norm.inv fun _ hX => norm_ne_zero_iff.2 hX

lemma exists_isExtension {f : Config m → ℝ} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (D : ℝ) {R : ℝ}
    (hR : 0 < R) : ∃ g₁ g₂, IsExtension D R f g₁ g₂ := by
  obtain ⟨g₁, h1, h2⟩ := exists_radialWeight_extension hf D 0 hR
  obtain ⟨g₂, h3, h4⟩ := exists_smooth_extension (E := Config m)
    (contDiffOn_const (c := D).mul contDiffOn_norm_inv) (half_pos hR)
  refine ⟨g₁, g₂, h1, h3, h2, fun X hX => ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show X ∈ {Y : Config m | R / 2 < ‖Y‖} by
      change R / 2 < ‖X‖
      linarith)] with Y hY using h4 Y hY

section Derivatives

variable {e : Division n m q} {c a D δ R lam : ℝ} {f g₁ g₂ : Config m → ℝ} {x : Config n}

lemma contDiff_stayingWeight (h : IsExtension D R f g₁ g₂) :
    ContDiff ℝ ∞ (stayingWeight e lam g₁ g₂) :=
  ((contDiff_leaving h.smooth₁).add (contDiff_staying (contDiff_quarticWeight lam))).add
    ((contDiff_staying (contDiff_quarticNorm.pow 2)).mul (contDiff_leaving h.smooth₂))

/-- The first two derivatives of `D/|X|`. -/
lemma inverse_deriv (h : IsExtension D R f g₁ g₂) {X : Config m} (hR : 0 < R) (hX : R ≤ ‖X‖)
    (w : Config m) : g₂ X = D / ‖X‖ ∧
      fderiv ℝ g₂ X w = -(D * (⟪X, w⟫_ℝ / ‖X‖) / ‖X‖ ^ 2) ∧
      secondAlong g₂ X w = D * (2 * (⟪X, w⟫_ℝ / ‖X‖) ^ 2 / ‖X‖ ^ 3 -
        (‖w‖ ^ 2 - (⟪X, w⟫_ℝ / ‖X‖) ^ 2) / ‖X‖ ^ 3) := by
  have hr : 0 < ‖X‖ := by linarith
  have hX0 : X ≠ 0 := norm_pos_iff.1 hr
  have hn : ({0}ᶜ : Set (Config m)) ∈ 𝓝 X := isOpen_compl_singleton.mem_nhds hX0
  have s1 : ContDiffAt ℝ 2 (fun X : Config m => ‖X‖) X :=
    (contDiffOn_norm.contDiffAt hn).of_le (by simp)
  have h1 := h.eq₂ X hX
  have h2 : HasFDerivAt (fun X : Config m => D * ‖X‖⁻¹)
      (D • (-(‖X‖ ^ 2)⁻¹) • fderiv ℝ (fun X : Config m => ‖X‖) X) X :=
    ((hasDerivAt_inv hr.ne').comp_hasFDerivAt X
      (s1.differentiableAt (by simp)).hasFDerivAt).const_mul D
  refine ⟨by rw [h1.self_of_nhds, div_eq_mul_inv], ?_, ?_⟩
  · rw [h1.fderiv_eq, h2.fderiv]
    simp only [smul_apply, smul_eq_mul, fderiv_norm_apply hX0]
    ring
  · have h3 : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) (2 * (‖X‖ ^ 3)⁻¹) ‖X‖ := by
      refine ((hasDerivAt_pow 2 ‖X‖).inv (by positivity)).neg.congr_deriv ?_
      field_simp
      norm_num
      ring
    have s2 : ContDiffAt ℝ 2 (fun X : Config m => ‖X‖⁻¹) X :=
      (contDiffOn_norm_inv.contDiffAt hn).of_le (by simp)
    rw [secondAlong_congr h1, secondAlong_const_mul s2,
      secondAlong_comp s1 (ψ := fun t => t⁻¹) (ψ₁ := fun t => -(t ^ 2)⁻¹)
        ((eventually_ne_nhds hr.ne').mono fun t ht => hasDerivAt_inv ht) h3,
      secondAlong_norm hX0, fderiv_norm_apply hX0]
    field_simp
    ring

/-- The derivative of the weight along `w`. -/
lemma fderiv_stayingWeight (h : IsExtension D R f g₁ g₂) (hR : 0 < R) (hx : R ≤ ‖e.leaving x‖)
    (w : Config n) : fderiv ℝ (stayingWeight e lam g₁ g₂) x w =
      fderiv ℝ g₁ (e.leaving x) (e.leaving w) +
        (quarticSlope lam (quarticNorm (e.staying x)) +
          2 * D * quarticNorm (e.staying x) / ‖e.leaving x‖) *
            fderiv ℝ quarticNorm (e.staying x) (e.staying w) -
        quarticNorm (e.staying x) ^ 2 * (D * (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖) /
          ‖e.leaving x‖ ^ 2) := by
  have d1 := (contDiff_leaving (e := e) h.smooth₁).differentiable (by simp) x
  have d2 := (contDiff_staying (e := e) (contDiff_quarticWeight lam)).differentiable (by simp) x
  have d3 := (contDiff_staying (e := e) (contDiff_quarticNorm.pow 2)).differentiable (by simp) x
  have d4 := (contDiff_leaving (e := e) h.smooth₂).differentiable (by simp) x
  have h1 : HasFDerivAt (stayingWeight e lam g₁ g₂) _ x :=
    (d1.hasFDerivAt.add d2.hasFDerivAt).add (d3.hasFDerivAt.mul d4.hasFDerivAt)
  obtain ⟨i1, i2, -⟩ := inverse_deriv h hR hx (e.leaving w)
  have h2 : fderiv ℝ (fun y : Config q => quarticNorm y ^ 2) (e.staying x) (e.staying w) =
      2 * quarticNorm (e.staying x) * fderiv ℝ quarticNorm (e.staying x) (e.staying w) := by
    rw [((contDiff_quarticNorm.differentiable (by simp) (e.staying x)).hasFDerivAt.pow 2).fderiv]
    simp
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_leaving h.smooth₁,
    fderiv_leaving h.smooth₂, fderiv_staying (contDiff_quarticWeight lam),
    fderiv_staying (contDiff_quarticNorm.pow 2), h2, i1, i2, (quarticWeight_deriv lam _ _).1]
  ring

/-- **The second derivative of the weight from below.** -/
lemma le_secondAlong_stayingWeight (h : IsExtension D R f g₁ g₂) (hR : 0 < R) (hD : 0 < D)
    (hlam : 0 < lam) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hx : x ∈ farRegion e c a δ R f)
    (hN : quarticNorm (e.staying x) ≤ ‖e.leaving x‖) (w : Config n) :
    lam / 4 * quarticNorm (e.staying x) ^ (-(3 / 2) : ℝ) *
        fderiv ℝ quarticNorm (e.staying x) (e.staying w) ^ 2 +
      2 * D / ‖e.leaving x‖ ^ 3 * (‖e.leaving x‖ * fderiv ℝ quarticNorm (e.staying x)
        (e.staying w) - quarticNorm (e.staying x) *
          (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖)) ^ 2 -
      δ / ‖e.leaving x‖ * ‖e.leaving w‖ ^ 2 ≤ secondAlong (stayingWeight e lam g₁ g₂) x w := by
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  have hr : 0 < ‖e.leaving x‖ := by linarith
  have two : ∀ {φ : Config n → ℝ}, ContDiff ℝ ∞ φ → ContDiffAt ℝ 2 φ x := fun hφ =>
    hφ.contDiffAt.of_le (by simp)
  have s1 := contDiff_leaving (e := e) h.smooth₁
  have s2 := contDiff_staying (e := e) (contDiff_quarticWeight lam)
  have s3 := contDiff_staying (e := e) (contDiff_quarticNorm.pow 2)
  have s4 := contDiff_leaving (e := e) h.smooth₂
  have e1 : secondAlong (stayingWeight e lam g₁ g₂) x w =
      secondAlong (fun y => g₁ (e.leaving y)) x w +
        secondAlong (fun y => quarticWeight lam (e.staying y)) x w +
        secondAlong (fun y => quarticNorm (e.staying y) ^ 2 * g₂ (e.leaving y)) x w := by
    unfold stayingWeight
    rw [secondAlong_add ((two s1).add (two s2)) ((two s3).mul (two s4)),
      secondAlong_add (two s1) (two s2)]
  obtain ⟨i1, i2, i3⟩ := inverse_deriv h hR hrR (e.leaving w)
  have q1 : fderiv ℝ (fun y : Config q => quarticNorm y ^ 2) (e.staying x) (e.staying w) =
      2 * quarticNorm (e.staying x) * fderiv ℝ quarticNorm (e.staying x) (e.staying w) := by
    rw [((contDiff_quarticNorm.differentiable (by simp) (e.staying x)).hasFDerivAt.pow 2).fderiv]
    simp
  have q2 : secondAlong (fun y : Config q => quarticNorm y ^ 2) (e.staying x) (e.staying w) =
      2 * fderiv ℝ quarticNorm (e.staying x) (e.staying w) ^ 2 +
        2 * quarticNorm (e.staying x) * secondAlong quarticNorm (e.staying x) (e.staying w) :=
    secondAlong_comp (contDiff_quarticNorm.contDiffAt.of_le (by simp)) (ψ := fun t => t ^ 2)
      (ψ₁ := fun t => 2 * t) (Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t)
      (by simpa using (hasDerivAt_id (quarticNorm (e.staying x))).const_mul 2) _
  have g1 : D * ((‖e.leaving w‖ ^ 2 - (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖) ^ 2) /
      ‖e.leaving x‖) - δ / ‖e.leaving x‖ * ‖e.leaving w‖ ^ 2 ≤
      secondAlong g₁ (e.leaving x) (e.leaving w) := by
    rw [secondAlong_congr (h.eq₁ _ hrR)]
    have h1 := le_secondAlong_radialWeight (D := D) (κ := 0) (δ := δ) hr hf
      (by simpa using hx.2.2.2.2 2 (by simp)) (e.leaving w)
    simpa using h1
  rw [e1, secondAlong_leaving h.smooth₁, secondAlong_staying (contDiff_quarticWeight lam),
    secondAlong_mul (two s3) (two s4), secondAlong_staying (contDiff_quarticNorm.pow 2),
    secondAlong_leaving h.smooth₂, fderiv_leaving h.smooth₂,
    fderiv_staying (contDiff_quarticNorm.pow 2), (quarticWeight_deriv lam _ _).2, q1, q2, i1, i2,
    i3]
  have hN1 := one_le_quarticNorm (e.staying x)
  have k1 := (quarticSlope_mem hlam hN1).1
  have k2 := secondAlong_quarticNorm_nonneg (e.staying x) (e.staying w)
  have k3 : (⟪e.leaving x, e.leaving w⟫_ℝ / ‖e.leaving x‖) ^ 2 ≤ ‖e.leaving w‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  set N := quarticNorm (e.staying x)
  set r := ‖e.leaving x‖
  set b := ⟪e.leaving x, e.leaving w⟫_ℝ / r
  set α := fderiv ℝ quarticNorm (e.staying x) (e.staying w)
  set N₂ := secondAlong quarticNorm (e.staying x) (e.staying w)
  set W := ‖e.leaving w‖ ^ 2
  have hN0 : 0 < N := by linarith
  have k4 : 0 ≤ quarticSlope lam N * N₂ := mul_nonneg (by linarith) k2
  have k5 : 0 ≤ D / r * (2 * N * N₂) := by positivity
  have k6 : D * (W - b ^ 2) * N ^ 2 / r ^ 3 ≤ D * ((W - b ^ 2) / r) := by
    have h1 : N ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hN0.le hN 2
    rw [div_le_iff₀ (by positivity)]
    calc D * (W - b ^ 2) * N ^ 2 ≤ D * (W - b ^ 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hD.le (by linarith))
      _ = _ := by field_simp
  have k7 : N ^ 2 * (D * (2 * b ^ 2 / r ^ 3 - (W - b ^ 2) / r ^ 3)) +
      2 * (2 * N * α * -(D * b / r ^ 2)) + D / r * (2 * α ^ 2 + 2 * N * N₂) =
      2 * D / r ^ 3 * (r * α - N * b) ^ 2 + D / r * (2 * N * N₂) -
        D * (W - b ^ 2) * N ^ 2 / r ^ 3 := by
    field_simp
    ring
  rw [k7]
  linarith

/-- The gradient of the weight at the electrons that stay. -/
lemma staying_gradient_stayingWeight (h : IsExtension D R f g₁ g₂) (hR : 0 < R)
    (hx : R ≤ ‖e.leaving x‖) : e.staying (∇ (stayingWeight e lam g₁ g₂) x) =
      (quarticSlope lam (quarticNorm (e.staying x)) +
        2 * D * quarticNorm (e.staying x) / ‖e.leaving x‖) • ∇ quarticNorm (e.staying x) := by
  refine ext_inner_right ℝ fun y => ?_
  have h1 : ⟪∇ (stayingWeight e lam g₁ g₂) x, e.join 0 y⟫_ℝ =
      fderiv ℝ (stayingWeight e lam g₁ g₂) x (e.join 0 y) := inner_gradient_left
  rw [fderiv_stayingWeight h hR hx, e.inner_eq, e.leaving_join, e.staying_join, inner_zero_right,
    inner_zero_right, map_zero] at h1
  have h2 : ⟪∇ quarticNorm (e.staying x), y⟫_ℝ = fderiv ℝ quarticNorm (e.staying x) y :=
    inner_gradient_left
  rw [real_inner_smul_left, h2]
  simpa using h1

end Derivatives

/-- **The derivatives of the weight.** They are bounded by powers of `|X|` and of `N`. -/
lemma exists_stayingWeight_bound (m q : ℕ) (D lam : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (e : Division n m q) (c a δ R : ℝ) (f g₁ g₂ : Config m → ℝ), δ ≤ 1 → 1 ≤ R →
      ContDiffOn ℝ ∞ f {0}ᶜ → IsExtension D R f g₁ g₂ → ∀ x ∈ farRegion e c a δ R f,
      quarticNorm (e.staying x) ≤ ‖e.leaving x‖ → ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (stayingWeight e lam g₁ g₂) x‖ ≤
        C * (‖e.leaving x‖ ^ (1 - j : ℝ) + quarticNorm (e.staying x) ^ (1 - j : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_farWeight_bound m D 0
  have h2 : ∀ (d : ℝ) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ (k ≠ 0 → ∀ y : Config q,
      ‖iteratedFDeriv ℝ k (fun y => quarticNorm y ^ d) y‖ ≤ C * quarticNorm y ^ (d - k)) := by
    intro d k
    by_cases hk : k = 0
    · exact ⟨0, le_rfl, fun h => absurd hk h⟩
    · obtain ⟨C, hC, h⟩ := exists_quarticNorm_bound q d hk
      exact ⟨C, hC, fun _ => h⟩
  have h3 : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (k ≠ 0 → ∀ X : Config m, X ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun X : Config m => D * ‖X‖⁻¹) X‖ ≤ C * ‖X‖ ^ (-1 - k : ℝ)) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0, le_rfl, fun h => absurd hk h⟩
    · obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_le (E := Config m) (d := -1)
        (c := fun _ => 0) (contDiffOn_const (c := D).mul contDiffOn_norm_inv) (fun t ht X _ => by
          rw [norm_smul, Real.norm_of_nonneg ht.le, Real.rpow_neg_one, mul_inv]
          ring) hk
      exact ⟨C, hC, fun _ => h⟩
  choose C₂ hC₂ h2 using h2
  choose C₃ hC₃ h3 using h3
  -- The constants for the derivatives of order zero to four.
  set A : ℝ := ∑ k ∈ Finset.range 5, (C₂ 2 k + 1) with hA
  set B : ℝ := ∑ k ∈ Finset.range 5, (C₃ k + |D|) with hB
  set G : ℝ := ∑ k ∈ Finset.range 5, (C₂ 1 k + C₂ (1 / 2) k) with hG
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => by linarith [hC₂ 2 k]
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => by linarith [hC₃ k, abs_nonneg D]
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => by linarith [hC₂ 1 k, hC₂ (1 / 2) k]
  refine ⟨C₁ + |lam| * G + 16 * (A * B), by positivity,
    fun n e c a δ R f g₁ g₂ hδ hR hf hg x hx hN j hj => ?_⟩
  have hR0 : 0 < R := by linarith
  have hrR : R ≤ ‖e.leaving x‖ := hx.1
  have hr1 : 1 ≤ ‖e.leaving x‖ := hR.trans hrR
  have hN1 := one_le_quarticNorm (e.staying x)
  have b1 := h1 n q e c a δ R f g₁ hδ hR hf hg.smooth₁ hg.eq₁ x hx j hj
  set y := e.staying x with hy
  set X := e.leaving x with hX
  set N := quarticNorm y with hNdef
  set r := ‖X‖ with hr
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < r := by linarith
  have hX0 : X ≠ 0 := norm_pos_iff.1 hr0
  obtain ⟨hj1, hj4⟩ := Finset.mem_Icc.1 hj
  have hj0 : j ≠ 0 := by omega
  have hj5 : j ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
  have e1 : r ^ (1 - j : ℤ) = r ^ (1 - j : ℝ) := by
    rw [← Real.rpow_intCast]
    push_cast
    rfl
  rw [e1] at b1
  -- The part in the electrons that stay.
  have sm : ∀ {φ : Config n → ℝ}, ContDiff ℝ ∞ φ → ContDiffAt ℝ j φ x := fun hφ =>
    hφ.contDiffAt.of_le (by exact_mod_cast le_top)
  have b2 : ‖iteratedFDeriv ℝ j (fun z => quarticWeight lam (e.staying z)) x‖ ≤
      |lam| * G * N ^ (1 - j : ℝ) := by
    refine (norm_iteratedFDeriv_comp_le (L := e.stayingL) (norm_staying_le e)
      (contDiff_quarticWeight lam) j x).trans ?_
    have s1 : ContDiffAt ℝ j (fun y : Config q => quarticNorm y ^ (1 : ℝ)) y :=
      (contDiff_quarticNorm_rpow 1).contDiffAt.of_le (by exact_mod_cast le_top)
    have s2 : ContDiffAt ℝ j (fun y : Config q => quarticNorm y ^ (1 / 2 : ℝ)) y :=
      (contDiff_quarticNorm_rpow (1 / 2)).contDiffAt.of_le (by exact_mod_cast le_top)
    have s2' : ContDiffAt ℝ j ((-1 : ℝ) • fun y : Config q => quarticNorm y ^ (1 / 2 : ℝ)) y :=
      contDiffAt_const.smul s2
    have s3 : ContDiffAt ℝ j ((fun y : Config q => quarticNorm y ^ (1 : ℝ)) +
      (-1 : ℝ) • fun y : Config q => quarticNorm y ^ (1 / 2 : ℝ)) y := s1.add s2'
    have e2 : quarticWeight (q := q) lam = lam • ((fun y : Config q => quarticNorm y ^ (1 : ℝ)) +
        (-1 : ℝ) • fun y : Config q => quarticNorm y ^ (1 / 2 : ℝ)) := by
      funext y
      simp only [quarticWeight, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Real.rpow_one]
      ring
    rw [e.stayingL_apply, ← hy, e2, iteratedFDeriv_const_smul_apply s3,
      iteratedFDeriv_add_apply s1 s2', iteratedFDeriv_const_smul_apply s2, norm_smul,
      Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_smul, norm_neg, norm_one, one_mul]
    have h4 := h2 1 j hj0 y
    have h5 := (h2 (1 / 2) j hj0 y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 / 2 - j : ℝ) ≤ 1 - j)) (hC₂ _ _))
    have h6 : C₂ 1 j + C₂ (1 / 2) j ≤ G :=
      Finset.single_le_sum (f := fun k => C₂ 1 k + C₂ (1 / 2) k)
        (fun k _ => by linarith [hC₂ 1 k, hC₂ (1 / 2) k]) hj5
    refine (add_le_add h4 h5).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h6 (by positivity)
  -- The product.
  have p1 : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun z => quarticNorm (e.staying z) ^ 2) x‖ ≤
      A * N ^ (2 - i : ℝ) := by
    intro i hi
    have hi5 : i ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
    have h4 : C₂ 2 i + 1 ≤ A := Finset.single_le_sum (f := fun k => C₂ 2 k + 1)
      (fun k _ => by linarith [hC₂ 2 k]) hi5
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by positivity))
    by_cases hi0 : i = 0
    · subst hi0
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by positivity)]
      have h5 : N ^ (2 - (0 : ℕ) : ℝ) = N ^ 2 := by simp
      rw [h5]
      exact le_mul_of_one_le_left (by positivity) (by linarith [hC₂ 2 0])
    · refine (norm_iteratedFDeriv_comp_le (L := e.stayingL) (norm_staying_le e)
        (contDiff_quarticNorm.pow 2) i x).trans ?_
      have h5 := h2 2 i hi0 y
      simp only [Real.rpow_ofNat] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have p2 : ∀ k ≤ j, ‖iteratedFDeriv ℝ k (fun z => g₂ (e.leaving z)) x‖ ≤
      B * r ^ (-1 - k : ℝ) := by
    intro k hk
    have hk5 : k ∈ Finset.range 5 := Finset.mem_range.2 (by omega)
    have h4 : C₃ k + |D| ≤ B := Finset.single_le_sum (f := fun k => C₃ k + |D|)
      (fun k _ => by linarith [hC₃ k, abs_nonneg D]) hk5
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by positivity))
    refine (norm_iteratedFDeriv_comp_le (L := e.leavingL) (norm_leaving_le e)
      hg.smooth₂ k x).trans ?_
    rw [e.leavingL_apply, ((hg.eq₂ _ hrR).iteratedFDeriv ℝ k).self_of_nhds]
    by_cases hk0 : k = 0
    · subst hk0
      rw [norm_iteratedFDeriv_zero, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs]
      have h5 : r ^ (-1 - (0 : ℕ) : ℝ) = r⁻¹ := by simp [Real.rpow_neg_one]
      rw [h5]
      exact mul_le_mul_of_nonneg_right (by linarith [hC₃ 0]) (by positivity)
    · exact (h3 k hk0 X hX0).trans (mul_le_mul_of_nonneg_right
        (by linarith [abs_nonneg D]) (by positivity))
  have b3 : ‖iteratedFDeriv ℝ j
      (fun z => quarticNorm (e.staying z) ^ 2 * g₂ (e.leaving z)) x‖ ≤
      16 * (A * B) * N ^ (1 - j : ℝ) := by
    refine (norm_iteratedFDeriv_mul_le (contDiff_staying (e := e) (contDiff_quarticNorm.pow 2))
      (contDiff_leaving (e := e) hg.smooth₂) x (by exact_mod_cast le_top)).trans ?_
    have h4 : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun z => quarticNorm (e.staying z) ^ 2) x‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun z => g₂ (e.leaving z)) x‖ ≤
        (j.choose i : ℝ) * (A * B * N ^ (1 - j : ℝ)) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (mul_le_mul (p1 i hij) (p2 (j - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (by positivity)).trans ?_
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h5 : r ^ (-1 - ((j - i : ℕ) : ℝ)) ≤ N ^ (-1 - ((j - i : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hN0 hN (by
          have : (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith)
      calc A * N ^ (2 - i : ℝ) * (B * r ^ (-1 - ((j - i : ℕ) : ℝ))) ≤
          A * N ^ (2 - i : ℝ) * (B * N ^ (-1 - ((j - i : ℕ) : ℝ))) := by gcongr
        _ = A * B * (N ^ (2 - i : ℝ) * N ^ (-1 - ((j - i : ℕ) : ℝ))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hN0, Nat.cast_sub hij]
          congr 2
          ring
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.sum_mul]
    have h5 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) ≤ 16 := by
      have h6 : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [h6]
      exact (pow_le_pow_right₀ (by norm_num) hj4).trans (by norm_num)
    rw [mul_assoc 16]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  -- The sum.
  have s1 := sm (contDiff_leaving (e := e) hg.smooth₁)
  have s2 := sm (contDiff_staying (e := e) (contDiff_quarticWeight lam))
  have s3 := sm ((contDiff_staying (e := e) (contDiff_quarticNorm.pow 2)).mul
    (contDiff_leaving (e := e) hg.smooth₂))
  have s12 : ContDiffAt ℝ j ((fun z => g₁ (e.leaving z)) +
    fun z => quarticWeight lam (e.staying z)) x := s1.add s2
  have e3 : stayingWeight e lam g₁ g₂ = ((fun z => g₁ (e.leaving z)) +
      fun z => quarticWeight lam (e.staying z)) +
      fun z => quarticNorm (e.staying z) ^ 2 * g₂ (e.leaving z) := rfl
  rw [e3, iteratedFDeriv_add_apply s12 s3, iteratedFDeriv_add_apply s1 s2]
  refine norm_add₃_le.trans ((add_le_add (add_le_add b1 b2) b3).trans ?_)
  have z1 : 0 ≤ r ^ (1 - j : ℝ) := by positivity
  have z2 : 0 ≤ N ^ (1 - j : ℝ) := by positivity
  have z3 : 0 ≤ |lam| * G + 16 * (A * B) := by positivity
  nlinarith [mul_nonneg z3 z1, mul_nonneg hC₁ z2]

end MolecularGround
