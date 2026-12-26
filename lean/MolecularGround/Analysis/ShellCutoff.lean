module

public import MolecularGround.Analysis.PatchSource
public import MolecularGround.Analysis.Slices
public import MolecularGround.Analysis.ScalarFlatEstimate
public import MolecularGround.Analysis.ConeWeight

/-!
# Cutoffs to shells in a cone, and the weight of the flat estimate there

The cutoff `φ` is one in a cone about a direction `ν` for `2R < |X| < T`. It is zero outside a
larger cone and for `|X| ≤ R` or `|X| ≥ 2T`, and its derivatives are bounded for all `R` and `T`
(`exists_shell_cutoff`). The weight of the flat estimate is smaller by the factor `e^{-σR/4}` where
the derivatives of `φ` are not zero and `|X| < T` than it is in the shell `256R ≤ |X| ≤ 512R` of a
small cone (`flat_weight_le`, `le_flat_weight`).
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The derivatives of a function that is constant near a point. -/
lemma deriv_eq_zero_of_eventually_const {φ : Config n → ℝ} {x : Config n} {c : ℝ}
    (h : φ =ᶠ[𝓝 x] fun _ => c) : (∀ i, partialDeriv i φ x = 0) ∧ Δ φ x = 0 := by
  constructor
  · intro i
    simp only [partialDeriv, h.fderiv_eq]
    simp
  · rw [(InnerProductSpace.laplacian_congr_nhds h).self_of_nhds]
    simp

/-- A smooth function with values in `[-1, 1]` and derivatives bounded by `C`. -/
structure IsBoundedCutoff (C : ℝ) (φ : Config n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  le_one : ∀ x, |φ x| ≤ 1
  deriv_le : ∀ i x, |partialDeriv i φ x| ≤ C
  laplacian_le : ∀ x, |Δ φ x| ≤ C

namespace IsBoundedCutoff

lemma mul {A B : ℝ} {a b : Config n → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : IsBoundedCutoff A a)
    (hb : IsBoundedCutoff B b) : IsBoundedCutoff
      (A + B + 2 * (Fintype.card (Fin n × Fin 3) * (A * B))) fun x => a x * b x := by
  have da := fun x => ha.smooth.differentiable (by simp) x
  have db := fun x => hb.smooth.differentiable (by simp) x
  have h0 : ∀ {s t S : ℝ}, |s| ≤ 1 → |t| ≤ S → |s * t| ≤ S := fun {s t S} hs ht => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans ht
  refine ⟨ha.smooth.mul hb.smooth, fun x => h0 (ha.le_one x) (hb.le_one x), fun i x => ?_,
    fun x => ?_⟩
  · rw [partialDeriv_mul (da x) (db x)]
    refine (abs_add_le _ _).trans ?_
    have h1 := h0 (ha.le_one x) (hb.deriv_le i x)
    have h2 := h0 (hb.le_one x) (ha.deriv_le i x)
    rw [mul_comm] at h2
    have h3 : 0 ≤ 2 * (Fintype.card (Fin n × Fin 3) * (A * B)) := by positivity
    linarith
  · have h1 := laplacian_smul_eq ha.smooth hb.smooth x
    simp only [smul_eq_mul] at h1
    rw [h1]
    have h2 := h0 (ha.le_one x) (hb.laplacian_le x)
    have h3 := h0 (hb.le_one x) (ha.laplacian_le x)
    rw [mul_comm] at h3
    have h4 : |∑ i, partialDeriv i a x * partialDeriv i b x| ≤
        Fintype.card (Fin n × Fin 3) * (A * B) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha.deriv_le i x) (hb.deriv_le i x) (abs_nonneg _) hA
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul 2, abs_two]
    linarith

lemma one_sub {A : ℝ} {a : Config n → ℝ} (ha : IsBoundedCutoff A a) (h0 : ∀ x, 0 ≤ a x) :
    IsBoundedCutoff A fun x => 1 - a x := by
  have h1 : (fun x => 1 - a x) = fun x => 1 + (-1) * a x := funext fun x => by ring
  have hs : ContDiff ℝ ∞ fun x => (-1) * a x := contDiff_const.mul ha.smooth
  refine ⟨contDiff_const.sub ha.smooth, fun x => ?_, fun i x => ?_, fun x => ?_⟩
  · have := (abs_le.1 (ha.le_one x)).2
    exact abs_le.2 ⟨by linarith, by linarith [h0 x]⟩
  · have h2 : partialDeriv i (fun x => 1 - a x) x = -partialDeriv i a x := by
      simp only [partialDeriv]
      rw [fderiv_const_sub]
      rfl
    rw [h2, abs_neg]
    exact ha.deriv_le i x
  · have h2 := laplacian_add_fun (contDiff_const (c := (1 : ℝ))) hs
    rw [h1, congrFun h2 x, laplacian_const_mul_fun ha.smooth]
    simpa using ha.laplacian_le x

lemma comp_smul {A : ℝ} {a : Config n → ℝ} (ha : IsBoundedCutoff A a) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) : IsBoundedCutoff A fun x => a (r • x) := by
  refine ⟨contDiff_comp_smul ha.smooth r, fun x => ha.le_one _, fun i x => ?_, fun x => ?_⟩
  · rw [partialDeriv_comp_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (ha.deriv_le i _)
  · rw [laplacian_comp_smul ha.smooth, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hr1)).trans (ha.laplacian_le _)

lemma leaving {A : ℝ} (hA : 0 ≤ A) {a : Config m → ℝ} (ha : IsBoundedCutoff A a)
    (e : Division n m q) : IsBoundedCutoff A fun x => a (e.leaving x) := by
  refine ⟨contDiff_leaving ha.smooth, fun x => ha.le_one _, fun i x => ?_, fun x => ?_⟩
  · obtain ⟨j, b⟩ := i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases j with j | j
    · rw [e.partialDeriv_leaving_inl ha.smooth (j, b)]
      exact ha.deriv_le _ _
    · rw [e.partialDeriv_leaving_inr ha.smooth (j, b), abs_zero]
      exact hA
  · rw [e.laplacian_leaving ha.smooth]
    exact ha.laplacian_le _

end IsBoundedCutoff

/-- A cutoff to a shell `R ≤ |X| ≤ 2T`. The bounds do not depend on `R` and `T`. -/
lemma exists_radial_cutoff (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ (1 : ℝ), ∀ T ≥ (1 : ℝ),
    ∃ ρ : Config m → ℝ, IsBoundedCutoff C ρ ∧ (∀ X, ρ X ≠ 0 → R ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * T) ∧
      ∀ X, 2 * R ≤ ‖X‖ → ‖X‖ ≤ T → ρ X = 1 := by
  let β : ContDiffBump (0 : Config m) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : IsTest β := ⟨β.contDiff, β.hasCompactSupport⟩
  obtain ⟨A, hA, hβA⟩ : ∃ A : ℝ, 0 ≤ A ∧ IsBoundedCutoff A β := by
    choose C hC using fun i => (hβ.partialDeriv i).compact.exists_bound_of_continuous
      (hβ.partialDeriv i).smooth.continuous
    obtain ⟨C₂, h2⟩ := hβ.laplacian.compact.exists_bound_of_continuous
      hβ.laplacian.smooth.continuous
    refine ⟨max (∑ i, |C i|) |C₂|, (abs_nonneg _).trans (le_max_right _ _), β.contDiff,
      fun x => ?_, fun i x => ?_, fun x => ((h2 x).trans (le_abs_self _)).trans (le_max_right _ _)⟩
    · rw [abs_of_nonneg β.nonneg]
      exact β.le_one
    · exact (((hC i x).trans (le_abs_self _)).trans (Finset.single_le_sum
        (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))).trans (le_max_left _ _)
  refine ⟨_, ?_, fun R hR T hT => ⟨fun X => β (T⁻¹ • X) * (1 - β (R⁻¹ • X)),
    (hβA.comp_smul (by positivity) (inv_le_one_of_one_le₀ hT)).mul hA hA
      ((hβA.comp_smul (by positivity) (inv_le_one_of_one_le₀ hR)).one_sub
        fun X => β.nonneg), fun X hX => ?_, fun X h1 h2 => ?_⟩⟩
  · positivity
  · have hR0 : 0 < R := by linarith
    have hT0 : 0 < T := by linarith
    constructor
    · by_contra h
      push Not at h
      refine hX ?_
      beta_reduce
      rw [β.one_of_mem_closedBall (x := R⁻¹ • X), sub_self, mul_zero]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hR0]
      change ‖X‖ ≤ R * 1
      linarith
    · by_contra h
      push Not at h
      refine hX ?_
      beta_reduce
      rw [β.zero_of_le_dist (x := T⁻¹ • X), zero_mul]
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hT0]
      change T * 2 ≤ _
      linarith
  · have hR0 : 0 < R := by linarith
    have hT0 : 0 < T := by linarith
    beta_reduce
    rw [β.one_of_mem_closedBall (x := T⁻¹ • X), β.zero_of_le_dist (x := R⁻¹ • X), sub_zero, mul_one]
    · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hR0]
      change R * 2 ≤ _
      linarith
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hT0]
      change ‖X‖ ≤ T * 1
      linarith

/-- **The cutoff to a shell in a cone.** -/
theorem exists_shell_cutoff (e : Division n m q) (ν : Config m) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ (1 : ℝ), ∀ T ≥ (1 : ℝ), ∃ φ : Config n → ℝ,
      IsBoundedCutoff C φ ∧
      (∀ x, φ x ≠ 0 → x ∈ coneRegion e ν κ 1 ∧ R ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ 2 * T) ∧
      (∀ x ∈ coneInterior e ν κ 1, 2 * R ≤ ‖e.leaving x‖ → ‖e.leaving x‖ ≤ T → φ x = 1) ∧
      ∀ x, (∃ i, partialDeriv i φ x ≠ 0) ∨ Δ φ x ≠ 0 → x ∈ coneRegion e ν κ 1 ∧
        R ≤ ‖e.leaving x‖ ∧
          (‖e.leaving x‖ ≤ 2 * R ∨ T ≤ ‖e.leaving x‖ ∨ x ∉ coneInterior e ν κ 1) := by
  obtain ⟨C₁, hC₁, hρ⟩ := exists_radial_cutoff m
  obtain ⟨ψ, χ, C₂, hC₂, hχ, -⟩ := exists_isCutoff e ν hκ one_pos
  have hχ1 : IsBoundedCutoff (C₂ + C₂ * C₂) χ := by
    refine ⟨hχ.smooth, fun x => ?_, fun i x => ?_, fun x => (hχ.laplacian_le x).trans ?_⟩
    · rw [abs_of_nonneg (hχ.nonneg x)]
      exact hχ.le_one x
    · refine (hχ.deriv_le i x).trans ((mul_le_mul_of_nonneg_left (hχ.root_le x) hC₂).trans ?_)
      linarith
    · nlinarith
  have hC₂' : 0 ≤ C₂ + C₂ * C₂ := by positivity
  refine ⟨C₁ + (C₂ + C₂ * C₂) + 2 * (Fintype.card (Fin n × Fin 3) * (C₁ * (C₂ + C₂ * C₂))),
    ?_, fun R hR T hT => ?_⟩
  · positivity
  · obtain ⟨ρ, hρs, hρ0, hρe⟩ := hρ R hR T hT
    set φ : Config n → ℝ := fun x => ρ (e.leaving x) * χ x with hφ
    have hφs := (hρs.leaving hC₁ e).mul hC₁ hC₂' hχ1
    have h0 : ∀ x, φ x ≠ 0 → x ∈ coneRegion e ν κ 1 ∧ R ≤ ‖e.leaving x‖ ∧
        ‖e.leaving x‖ ≤ 2 * T := fun x hx =>
      ⟨by_contra fun h => hx (by simp only [hφ, hχ.eq_zero x h, mul_zero]),
        hρ0 _ fun h => hx (by simp only [hφ, h, zero_mul])⟩
    have h1 : ∀ x ∈ coneInterior e ν κ 1, 2 * R ≤ ‖e.leaving x‖ → ‖e.leaving x‖ ≤ T → φ x = 1 :=
      fun x hx h2 h3 => by simp only [hφ, hχ.eq_one x hx, hρe _ h2 h3, mul_one]
    refine ⟨φ, hφs, h0, h1, fun x hx => ?_⟩
    by_contra h2
    rw [not_and_or, not_and_or] at h2
    have h3 : (∀ i, partialDeriv i φ x = 0) ∧ Δ φ x = 0 := by
      have hc : IsClosed {x | x ∈ coneRegion e ν κ 1 ∧ R ≤ ‖e.leaving x‖} :=
        (isClosed_coneRegion e ν κ 1).inter (isClosed_le continuous_const e.continuous_leaving.norm)
      by_cases h4 : x ∈ coneRegion e ν κ 1 ∧ R ≤ ‖e.leaving x‖
      · have h5 : 2 * R < ‖e.leaving x‖ ∧ ‖e.leaving x‖ < T ∧ x ∈ coneInterior e ν κ 1 := by
          rcases h2 with h2 | h2 | h2
          · exact absurd h4.1 h2
          · exact absurd h4.2 h2
          · push Not at h2
            exact h2
        have ho : IsOpen {x | 2 * R < ‖e.leaving x‖ ∧ ‖e.leaving x‖ < T ∧
            x ∈ coneInterior e ν κ 1} :=
          (isOpen_lt continuous_const e.continuous_leaving.norm).inter
            ((isOpen_lt e.continuous_leaving.norm continuous_const).inter
              (isOpen_coneInterior e ν κ 1))
        refine deriv_eq_zero_of_eventually_const (c := 1) ?_
        filter_upwards [ho.mem_nhds h5] with y hy using h1 y hy.2.2 hy.1.le hy.2.1.le
      · refine deriv_eq_zero_of_eventually_const (c := 0) ?_
        filter_upwards [hc.isOpen_compl.mem_nhds h4] with y hy
        by_contra h5
        exact hy ⟨(h0 y h5).1, (h0 y h5).2.1⟩
    rcases hx with ⟨i, hi⟩ | hx
    · exact hi (h3.1 i)
    · exact hx h3.2

/-! ## The angular weight -/

/-- A multiple of `1 - cos θ`, where `θ` is the angle between `X` and `ν`. -/
def capAngle (ν : Config m) (κ : ℝ) (X : Config m) : ℝ := 4 / κ * (1 - ⟪ν, X⟫_ℝ / ‖X‖)

lemma isFlatAngularWeight_capAngle {ν : Config m} (hν : ‖ν‖ = 1) {κ : ℝ} (hκ : 0 < κ) :
    IsFlatAngularWeight (capAngle ν κ) where
  smooth := by
    refine contDiffOn_const.mul (contDiffOn_const.sub ?_)
    exact (contDiff_const.inner ℝ contDiff_id).contDiffOn.div
      (fun X hX => ((contDiffAt_norm ℝ hX).contDiffWithinAt)) fun X hX => norm_ne_zero_iff.2 hX
  nonneg X hX := by
    have h1 : ⟪ν, X⟫_ℝ ≤ ‖X‖ := by simpa [hν] using real_inner_le_norm ν X
    have h2 := (div_le_one (norm_pos_iff.2 hX)).2 h1
    exact mul_nonneg (by positivity) (by linarith)
  homogeneous t ht X hX := by
    simp only [capAngle]
    rw [inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_div_mul_left _ _ ht.ne']

/-- The angle is not small at the edge of the cone, where the other electrons are not far. -/
lemma le_capAngle (e : Division n m q) {ν : Config m} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {x : Config n} (hx : e.leaving x ≠ 0) (h1 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * ‖x‖)
    (h2 : ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2) :
    3 / 2 ≤ capAngle ν κ (e.leaving x) := by
  have hr : 0 < ‖e.leaving x‖ := norm_pos_iff.2 hx
  have h3 : ‖x‖ ≤ (1 + κ / 8) * ‖e.leaving x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e.norm_sq_eq]
    nlinarith [sq_nonneg (κ * ‖e.leaving x‖)]
  have h4 : ⟪ν, e.leaving x⟫_ℝ / ‖e.leaving x‖ ≤ 1 - 3 * κ / 8 := by
    rw [div_le_iff₀ hr]
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - κ / 2)
    nlinarith [mul_nonneg (sq_nonneg κ) hr.le]
  calc (3 / 2 : ℝ) = 4 / κ * (3 * κ / 8) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The small cone where the angle is small. -/
lemma mem_coneInterior_of_angle (e : Division n m q) {ν : Config m} {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {x : Config n} (hx : 2 < ‖e.leaving x‖)
    (h1 : (1 - κ / 32) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ)
    (h2 : ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2) :
    x ∈ coneInterior e ν κ 1 ∧ capAngle ν κ (e.leaving x) ≤ 1 / 8 := by
  have hr : 0 < ‖e.leaving x‖ := by linarith
  have h3 : ‖x‖ ≤ (1 + κ / 8) * ‖e.leaving x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e.norm_sq_eq]
    nlinarith [sq_nonneg (κ * ‖e.leaving x‖)]
  refine ⟨⟨by linarith [norm_leaving_le e x], ?_⟩, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - κ / 2)
    nlinarith [mul_nonneg (sq_nonneg κ) hr.le, mul_pos hκ hr]
  · have h4 : 1 - κ / 32 ≤ ⟪ν, e.leaving x⟫_ℝ / ‖e.leaving x‖ := (le_div_iff₀ hr).2 h1
    calc capAngle ν κ (e.leaving x) ≤ 4 / κ * (κ / 32) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 8 := by field_simp; norm_num

/-! ## The weight -/

/-- The weight for `|X| ≥ R`. -/
lemma flat_weight_le_pow {D B σ R lam r y s : ℝ} {p : ℕ} (hB : B ≤ p)
    (hR : 1 ≤ R) (hr : R ≤ r) :
    r * Real.exp (D * r + (0 * r + B * Real.log (r / R) - σ * R * s) + lam * y) ≤
      r ^ (p + 1) * Real.exp (D * r + lam * y) * Real.exp (-(σ * R * s)) := by
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : Real.exp (B * Real.log (r / R)) ≤ r ^ p := by
    have h2 : 0 ≤ Real.log (r / R) := Real.log_nonneg ((one_le_div hR0).2 hr)
    have h3 : Real.log (r / R) ≤ Real.log r :=
      Real.log_le_log (by positivity) (div_le_self hr0.le hR)
    calc Real.exp (B * Real.log (r / R)) ≤ Real.exp (p * Real.log r) :=
          Real.exp_le_exp.2 (mul_le_mul hB h3 h2 (Nat.cast_nonneg p))
      _ = r ^ p := by rw [Real.exp_nat_mul, Real.exp_log hr0]
  have h2 : Real.exp (D * r + (0 * r + B * Real.log (r / R) - σ * R * s) + lam * y) =
      Real.exp (B * Real.log (r / R)) * (Real.exp (D * r + lam * y) * Real.exp (-(σ * R * s))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [h2, pow_succ]
  have h3 : 0 ≤ Real.exp (D * r + lam * y) * Real.exp (-(σ * R * s)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hr0.le h3)]

/-- **The weight where the cutoff varies.** -/
lemma flat_weight_le (e : Division n m q) {ν : Config m} (hν : ‖ν‖ = 1) {D B σ R lam κ : ℝ}
    {p : ℕ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hB : B ≤ p) (hσ : 0 < σ) (hlam : 0 < lam)
    (hσl : 3 / 2 * σ ≤ lam * √κ) (hR : 2 < R) {x : Config n} (hr : R ≤ ‖e.leaving x‖)
    (hx : ‖e.leaving x‖ ≤ 2 * R ∨ x ∉ coneInterior e ν κ 1) :
    ‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R (capAngle ν κ)) x +
      lam * ‖e.staying x‖) ≤ ‖e.leaving x‖ ^ (p + 1) *
        Real.exp (D * ‖e.leaving x‖ + 2 * lam * ‖e.staying x‖) * Real.exp (-(3 / 4 * (σ * R))) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < ‖e.leaving x‖ := by linarith
  have hx0 : e.leaving x ≠ 0 := norm_pos_iff.1 hr0
  have hη := (isFlatAngularWeight_capAngle hν hκ).nonneg _ hx0
  have ht : 0 ≤ (R / ‖e.leaving x‖) ^ (1 / 4 : ℝ) := by positivity
  have hy := norm_nonneg (e.staying x)
  have hσR : 0 < σ * R := by positivity
  refine (flat_weight_le_pow hB (by linarith) hr).trans ?_
  rw [mul_assoc (_ ^ (p + 1)), mul_assoc (_ ^ (p + 1)), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rcases hx with hx | hx
  · have h1 : (3 / 4 : ℝ) ≤ (R / ‖e.leaving x‖) ^ (1 / 4 : ℝ) := by
      have h2 : ((3 / 4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 3 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h2]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [le_div_iff₀ hr0]
      norm_num
      linarith
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hη) hσR.le
    nlinarith [mul_nonneg hlam.le hy]
  · have h1 : ⟪ν, e.leaving x⟫_ℝ ≤ (1 - κ / 2) * ‖x‖ := by
      by_contra h2
      push Not at h2
      exact hx ⟨by linarith [norm_leaving_le e x], h2⟩
    by_cases h2 : ‖e.staying x‖ ^ 2 ≤ κ / 4 * ‖e.leaving x‖ ^ 2
    · have h3 := le_capAngle e hκ hκ1 hx0 h1 h2
      have h4 := mul_le_mul_of_nonneg_left (add_le_add ht h3) hσR.le
      nlinarith [mul_nonneg hlam.le hy]
    · push Not at h2
      have h3 : √κ / 2 * R ≤ ‖e.staying x‖ := by
        refine le_of_sq_le_sq ?_ hy
        have h4 : (√κ / 2 * R) ^ 2 = κ / 4 * R ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt hκ.le]
          norm_num
        rw [h4]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le hr 2) (by positivity)).trans h2.le
      have h4 := mul_le_mul_of_nonneg_left h3 hlam.le
      have h5 := mul_nonneg hσR.le (add_nonneg ht hη)
      have h6 := mul_le_mul_of_nonneg_right hσl hR0.le
      nlinarith

/-- **The weight in the shell.** -/
lemma le_flat_weight {D B σ R r s : ℝ} (hB : 0 ≤ B) (hσ : 0 < σ) (hR : 0 < R) (hr : 256 * R ≤ r)
    (hs : s ≤ 1 / 8) : Real.exp (D * r) * Real.exp (-(3 / 8 * (σ * R))) ≤
      Real.exp (D * r + (0 * r + B * Real.log (r / R) - σ * R * ((R / r) ^ (1 / 4 : ℝ) + s))) := by
  have hr0 : 0 < r := by linarith
  have h1 : (R / r) ^ (1 / 4 : ℝ) ≤ 1 / 4 := by
    have h2 : ((1 / 4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    refine le_trans (Real.rpow_le_rpow (div_nonneg hR.le hr0.le) ?_ (by norm_num)) h2.le
    rw [div_le_iff₀ hr0]
    norm_num
    linarith
  have h2 : 0 ≤ Real.log (r / R) := Real.log_nonneg ((one_le_div hR).2 (by linarith))
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 hs) (mul_pos hσ hR).le
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_nonneg hB h2]

end MolecularGround
