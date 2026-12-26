module

public import MolecularGround.Analysis.FarPotential
public import MolecularGround.Analysis.RotationInterpolation
public import MolecularGround.Analysis.ScaledCutoff
public import MolecularGround.Analysis.SectorCutoff
public import MolecularGround.Analysis.SystemBounds
public import MolecularGround.Analysis.TangentialDerivative

/-!
# The gradient in a sector

Let `u` solve an equation with a source of low order, and let `e^{D|X|} u` have at most the order
`B` over an open set of directions. Then the gradient of `e^{D|X|} u` in the electrons that leave
has at most the order `B - 1 + ε/2` (`exists_sector_gradient`). The derivative along the radius
comes from the weighted identity. The derivatives along rotations come from the interpolation
between the function and a high difference quotient. The order of this quotient does not depend
on `B`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {e : Division n m q}

lemma integral_sq_le_sq_of_eLpNorm_le {f : Config n → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f 2 volume ≤ ENNReal.ofReal M) : ∫ x, ‖f x‖ ^ 2 ≤ M ^ 2 := by
  have h1 : MemLp f 2 volume := h.trans_lt ENNReal.ofReal_lt_top
  rw [← toReal_eLpNorm_sq h1]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hM h) 2

/-- **High difference quotients under a cutoff.** -/
theorem Division.exists_turnDiff_iterate_le {a b : Fin m × Fin 3} (hab : a ≠ b) {D A : ℝ}
    (hA0 : 0 ≤ A) {θ : Config m → ℝ} {β : ℝ → ℝ} {P : Set (Config m)} {δ r₁ r₂ : ℝ}
    (hβc : Continuous β) (hβ1 : ∀ r, |β r| ≤ 1) (hr₁ : 0 < r₁) (hr₂ : 1 ≤ r₂)
    (hβr : ∀ r, β r ≠ 0 → r₁ ≤ r ∧ r ≤ r₂) (hδ : 0 < δ) (hP : IsCompact P)
    (hP1 : ∀ ν ∈ P, ‖ν‖ = 1)
    (hθP : ∀ X, X ≠ 0 → θ X ≠ 0 → ∀ ν, ‖ν‖ = 1 → ‖ν - ‖X‖⁻¹ • X‖ ≤ δ → ν ∈ P)
    {u : Config n → ℂ} (hu : MemLp (fun x => θ (e.leaving x) • u x) 2 volume) (j : ℕ)
    (hs : ∀ ν ∈ P, e.IsSharp ν D A
      ((e.turnDiff hab)^[j] fun _ x => θ (e.leaving x) • u x)) :
    ∃ t > 0, ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 ≤ l₀ ∧ ∀ l ≥ l₀, ∀ η : Config q → ℝ, Continuous η →
      (∀ y, |η y| ≤ 1) → (∀ y, η y ≠ 0 → ‖y‖ ≤ t) → ∀ s ∈ Set.Ioc 0 t,
        eLpNorm ((e.turnDiff hab)^[j] (fun _ x => (Real.exp (D * ‖e.leaving x‖) *
          (β (Real.exp (-l) * ‖e.leaving x‖) * η (Real.exp (-l) • e.staying x))) •
            (θ (e.leaving x) • u x)) s) 2 volume ≤ ENNReal.ofReal (C * Real.exp (A * l)) := by
  set V : ℝ → Config n → ℂ := (e.turnDiff hab)^[j] fun _ x => θ (e.leaving x) • u x with hV
  have mV : ∀ s, AEStronglyMeasurable (V s) volume := fun s =>
    (e.memLp_turnDiff_iterate hu j s).aestronglyMeasurable
  obtain ⟨t, ht, C, h1⟩ := exists_sharp_of_isCompact hP hP1 mV hs
  set l₀ := max 0 (Real.log (t⁻¹ / r₁)) with hl₀
  refine ⟨min (min t (t * r₁)) (δ / (j + 1)), by positivity, Real.exp (A * Real.log r₂) * C, l₀,
    by positivity, le_max_left _ _, fun l hl η hηc hη1 hηt s hs => ?_⟩
  have hst : s ≤ t := hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsj : (j + 1) * s ≤ δ := by
    have := (le_div_iff₀' (by positivity)).1 (hs.2.trans (min_le_right _ _))
    linarith
  set ϑ : Config n → ℝ := fun x => Real.exp (D * ‖e.leaving x‖) *
    (β (Real.exp (-l) * ‖e.leaving x‖) * η (Real.exp (-l) • e.staying x)) with hϑ
  have hϑt : ∀ s x, ϑ (e.turn hab s x) = ϑ x := fun s x => by
    simp only [hϑ, e.norm_leaving_turn, e.staying_turn]
  rw [turnDiff_iterate_smul hϑt]
  set T : Set (Config n) := {x | t⁻¹ ≤ ‖e.leaving x‖ ∧ ‖e.staying x‖ ≤ t * ‖e.leaving x‖ ∧
    ‖e.leaving x‖⁻¹ • e.leaving x ∈ P} with hT
  have hcl := e.continuous_leaving
  have hcs := e.continuous_staying
  have mT : MeasurableSet T := by
    have h2 : MeasurableSet {x : Config n | t⁻¹ ≤ ‖e.leaving x‖} :=
      measurableSet_le measurable_const hcl.norm.measurable
    have h3 : MeasurableSet {x : Config n | ‖e.staying x‖ ≤ t * ‖e.leaving x‖} :=
      (isClosed_le hcs.norm (continuous_const.mul hcl.norm)).measurableSet
    have h4 : MeasurableSet {x : Config n | ‖e.leaving x‖⁻¹ • e.leaving x ∈ P} :=
      (hcl.norm.measurable.inv.smul hcl.measurable) hP.measurableSet
    exact h2.inter (h3.inter h4)
  have hcs' : Continuous fun x : Config n => Real.exp (-l) • e.staying x :=
    (continuous_const_smul (Real.exp (-l))).comp hcs
  have mϑ : Continuous ϑ := (Real.continuous_exp.comp (continuous_const.mul hcl.norm)).mul
    ((hβc.comp (continuous_const.mul hcl.norm)).mul (hηc.comp hcs'))
  have hr : ∀ x, β (Real.exp (-l) * ‖e.leaving x‖) ≠ 0 →
      r₁ * Real.exp l ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ r₂ * Real.exp l := fun x hx => by
    obtain ⟨h2, h3⟩ := hβr _ hx
    have h4 : Real.exp (-l) * ‖e.leaving x‖ * Real.exp l = ‖e.leaving x‖ := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact ⟨(mul_le_mul_of_nonneg_right h2 (Real.exp_pos l).le).trans_eq h4,
      h4.symm.trans_le (mul_le_mul_of_nonneg_right h3 (Real.exp_pos l).le)⟩
  have hexp : t⁻¹ ≤ r₁ * Real.exp l := by
    have h2 : t⁻¹ / r₁ ≤ Real.exp l := (Real.log_le_iff_le_exp (by positivity)).1
      ((le_max_right _ _).trans hl)
    rwa [div_le_iff₀' hr₁] at h2
  have hc0 : 0 ≤ Real.exp (A * (Real.log r₂ + l)) := (Real.exp_pos _).le
  have mϑV : AEStronglyMeasurable (fun x => ϑ x • V s x) volume :=
    mϑ.aestronglyMeasurable.smul (mV s)
  refine (eLpNorm_le_mul_restrict (g := fun x => e.sharpWeight D A x • V s x)
    (c := Real.exp (A * (Real.log r₂ + l))) mT mϑV
      (fun x hx => ?_) fun x hx => ?_).trans ((mul_le_mul_right (h1 s ⟨hs.1, hst⟩) _).trans ?_)
  · -- The weights.
    by_cases hβx : β (Real.exp (-l) * ‖e.leaving x‖) = 0
    · simp only [hϑ, hβx, zero_mul, mul_zero, zero_smul, norm_zero]
      positivity
    have h2 := (hr x hβx).2
    have h3 : 0 < ‖e.leaving x‖ := (inv_pos.2 ht).trans_le hx.1
    rw [norm_smul, norm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Division.sharpWeight, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    have h4 : ‖ϑ x‖ ≤ Real.exp (D * ‖e.leaving x‖) := by
      simp only [hϑ]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        ((mul_le_mul (hβ1 _) (hη1 _) (abs_nonneg _) zero_le_one).trans (one_mul 1).le)
    refine h4.trans (Real.exp_le_exp.2 ?_)
    have h5 : Real.log ‖e.leaving x‖ ≤ Real.log r₂ + l := by
      refine (Real.log_le_log h3 h2).trans ?_
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [mul_le_mul_of_nonneg_left h5 hA0]
  · -- The support.
    by_contra h2
    have hϑx : ϑ x ≠ 0 := left_ne_zero_of_smul h2
    have hVx : V s x ≠ 0 := right_ne_zero_of_smul h2
    have hβx := left_ne_zero_of_mul (right_ne_zero_of_mul hϑx)
    have hηx := right_ne_zero_of_mul (right_ne_zero_of_mul hϑx)
    obtain ⟨h3, h4⟩ := hr x hβx
    have h5 : 0 < ‖e.leaving x‖ := lt_of_lt_of_le (by positivity) h3
    refine hx ⟨hexp.trans h3, ?_, ?_⟩
    · have h6 := (hηt _ hηx).trans ((min_le_left _ _).trans (min_le_right t (t * r₁)))
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h6
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos l).le
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_assoc] at h7
      exact h7.trans (mul_le_mul_of_nonneg_left h3 ht.le)
    · obtain ⟨i, hi, h6⟩ : ∃ i ≤ j, θ (e.leaving (e.turn hab (i * s) x)) ≠ 0 := by
        by_contra h7
        push Not at h7
        exact hVx (turnDiff_iterate_eq_zero j fun i hi => by rw [h7 i hi, zero_smul])
      have h7 : ‖e.leaving (e.turn hab (i * s) x)‖ = ‖e.leaving x‖ :=
        e.norm_leaving_turn _ _ _
      refine hθP _ (norm_pos_iff.1 (by rw [h7]; exact h5)) h6 _ ?_ ?_
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne']
      · rw [h7, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h5, norm_sub_rev,
          e.leaving_turn, mul_comm ‖e.leaving x‖]
        refine (norm_rotation_sub_le hab _ _).trans (mul_le_mul_of_nonneg_right ?_ h5.le)
        have hi' : (i : ℝ) ≤ j := Nat.cast_le.2 hi
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.1.le)]
        nlinarith [hs.1]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_add, Real.exp_add]
    ring

/-- **The first difference quotient from a high one.** The order `A` of the high difference quotient
enters only with a small factor. -/
lemma Division.eLpNorm_diff_le_of_iterate {a b : Fin m × Fin 3} {h : a ≠ b} {g : Config n → ℂ}
    {Cg C₁ Cm A B ε l s : ℝ} {k : ℕ}
    (hg : eLpNorm g 2 volume ≤ ENNReal.ofReal (Cg * Real.exp (B * l)))
    (hk : eLpNorm ((e.turnDiff h)^[k + 1] (fun _ => g) s) 2 volume ≤
      ENNReal.ofReal (C₁ * Real.exp (A * l))) (hCg : 0 ≤ Cg) (hC₁ : 0 ≤ C₁)
    (hCm : Cg + C₁ + 1 ≤ Cm) (hl : 0 ≤ l) (hA : A - B ≤ ε / 2 * (k + 1)) :
    eLpNorm (fun x => s⁻¹ • (g (e.turn h s x) - g x)) 2 volume ≤
      ENNReal.ofReal (Cm * Real.exp ((B + ε / 2) * l)) := by
  have hg2 : MemLp g 2 volume := hg.trans_lt ENNReal.ofReal_lt_top
  have h1 := eLpNorm_turnDiff_pow_le (e := e) (hab := h) hg2 s k
  have h4 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁ (Real.exp_pos _).le) hk
  have h5 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg (Real.exp_pos _).le) hg
  have hCm0 : 0 ≤ Cm := by linarith
  have hM0 : 0 ≤ Cm * Real.exp ((B + ε / 2) * l) := by positivity
  set z := (eLpNorm (e.turnDiff h (fun _ => g) s) 2 volume).toReal with hz
  have h6 : z ^ (k + 1) ≤ (Cm * Real.exp ((B + ε / 2) * l)) ^ (k + 1) := by
    refine h1.trans ((mul_le_mul (pow_le_pow_left₀ ENNReal.toReal_nonneg h5 k) h4
      ENNReal.toReal_nonneg (by positivity)).trans ?_)
    have h7 : Cg ^ k * C₁ ≤ Cm ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hCg (by linarith) k) (by linarith) hC₁ (by positivity)
    have h8 : Real.exp (B * l) ^ k * Real.exp (A * l) ≤ Real.exp ((B + ε / 2) * l) ^ (k + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have := mul_le_mul_of_nonneg_right hA hl
      linarith
    calc _ = (Cg ^ k * C₁) * (Real.exp (B * l) ^ k * Real.exp (A * l)) := by
          rw [mul_pow]
          ring
      _ ≤ Cm ^ (k + 1) * Real.exp ((B + ε / 2) * l) ^ (k + 1) :=
        mul_le_mul h7 h8 (by positivity) (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  have h7 := (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg hM0 k.succ_ne_zero).1 h6
  exact (ENNReal.le_ofReal_iff_toReal_le (memLp_turnDiff (e := e) (W := fun _ => g)
    hg2).eLpNorm_ne_top hM0).2 h7

/-- The constants of the derivative along the radius. -/
lemma sector_radial_algebra {r B Cg Ch l : ℝ} : (Cg * Real.exp (B * l)) ^ 2 / (r * Real.exp l) ^ 2 +
    (Ch * Real.exp ((B - 1) * l)) ^ 2 =
      (Cg ^ 2 / r ^ 2 + Ch ^ 2) * Real.exp (2 * (B - 1) * l) := by
  have h1 : Real.exp (B * l) ^ 2 = Real.exp (2 * (B - 1) * l) * Real.exp l ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
  have h2 : Real.exp ((B - 1) * l) ^ 2 = Real.exp (2 * (B - 1) * l) := by
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h3 : 0 < Real.exp l := Real.exp_pos l
  rw [mul_pow, mul_pow, mul_pow, h1, h2, ← mul_assoc, mul_div_mul_right _ _ (by positivity)]
  ring

/-- The constants of the gradient. -/
lemma sector_gradient_algebra {r₁ r₂ Z N Cm d B ε l : ℝ} (hr₁ : 0 < r₁) (hl : 0 ≤ l) (hε : 0 ≤ ε)
    (hN : 0 ≤ N) (h : (r₁ * Real.exp l) ^ 2 * Z ≤ (r₂ * Real.exp l) ^ 2 *
      (N * Real.exp (2 * (B - 1) * l)) + 1 / 2 * (d ^ 2 * (Cm * Real.exp ((B + ε / 2) * l)) ^ 2)) :
    Z ≤ (r₂ ^ 2 / r₁ ^ 2 * N + 1 / 2 * d ^ 2 * Cm ^ 2 / r₁ ^ 2) *
      Real.exp ((2 * (B - 1) + ε) * l) := by
  have hL : 0 < Real.exp l := Real.exp_pos l
  have h2 : 0 < (r₁ * Real.exp l) ^ 2 := by positivity
  refine le_of_mul_le_mul_left (h.trans ?_) h2
  have h3 : (Cm * Real.exp ((B + ε / 2) * l)) ^ 2 =
      Cm ^ 2 * (Real.exp l ^ 2 * Real.exp ((2 * (B - 1) + ε) * l)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    ring_nf
  have h4 : Real.exp (2 * (B - 1) * l) ≤ Real.exp ((2 * (B - 1) + ε) * l) :=
    Real.exp_le_exp.2 (by nlinarith)
  rw [h3]
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hN)
    (sq_nonneg (r₂ * Real.exp l))
  refine (add_le_add_left h5 _).trans (le_of_eq ?_)
  field_simp

/-- **High difference quotients along all rotations.** -/
lemma exists_sector_rotations {D A : ℝ} (hA0 : 0 ≤ A) {O : Set (Config m)} {θ : Config m → ℝ}
    {β : ℝ → ℝ} {P : Set (Config m)} {δ r₁ r₂ : ℝ} (hθs : ContDiffOn ℝ ∞ θ {0}ᶜ)
    (hθd : HasDegree {0}ᶜ θ 0) (hβc : Continuous β) (hβ1 : ∀ r, |β r| ≤ 1) (hr₁ : 0 < r₁)
    (hr₂ : 1 ≤ r₂) (hβr : ∀ r, β r ≠ 0 → r₁ ≤ r ∧ r ≤ r₂) (hδ : 0 < δ) (hP : IsCompact P)
    (hP1 : ∀ ν ∈ P, ‖ν‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t • ν ∈ O)
    (hθP : ∀ X, X ≠ 0 → θ X ≠ 0 → ∀ ν, ‖ν‖ = 1 → ‖ν - ‖X‖⁻¹ • X‖ ≤ δ → ν ∈ P)
    {u : Config n → ℂ} (hu2 : MemLp u 2 volume)
    (hbd : ∀ ν : Config m, ‖ν‖ = 1 → (∃ t : ℝ, 0 < t ∧ t • ν ∈ O) → ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ), e.HasBounds h ν D b A k fun _ => u) (j : ℕ) :
    ∃ t C l₀ : ℝ, 0 < t ∧ 0 ≤ C ∧ 0 ≤ l₀ ∧ ∀ {a a' : Fin m × Fin 3} (h : a ≠ a'), ∀ l ≥ l₀,
      ∀ η : Config q → ℝ, Continuous η → (∀ y, |η y| ≤ 1) → (∀ y, η y ≠ 0 → ‖y‖ ≤ t) →
        ∀ s ∈ Set.Ioc 0 t, eLpNorm ((e.turnDiff h)^[j] (fun _ x => (Real.exp (D * ‖e.leaving x‖) *
          (β (Real.exp (-l) * ‖e.leaving x‖) * η (Real.exp (-l) • e.staying x))) •
            (θ (e.leaving x) • u x)) s) 2 volume ≤ ENNReal.ofReal (C * Real.exp (A * l)) := by
  obtain ⟨Cθ, hCθ, hθb⟩ := hθd.exists_abs_le hθs.continuousOn
  have mθ : Measurable fun x : Config n => θ (e.leaving x) :=
    (measurable_of_continuousOn_compl_singleton 0 hθs.continuousOn).comp
      e.continuous_leaving.measurable
  have hθu : MemLp (fun x => θ (e.leaving x) • u x) 2 volume :=
    memLp_smul_of_bounded mθ.aestronglyMeasurable (C := max Cθ |θ 0|) (fun x => by
      by_cases hx : e.leaving x = 0
      · rw [hx]
        exact le_max_right _ _
      · refine (hθb _ hx).trans ?_
        rw [Real.rpow_zero, mul_one]
        exact le_max_left _ _) hu2
  have hsharp : ∀ {a a' : Fin m × Fin 3} (h : a ≠ a'), ∀ ν ∈ P, e.IsSharp ν D A
      ((e.turnDiff h)^[j] fun _ x => θ (e.leaving x) • u x) := fun h ν hν => by
    obtain ⟨hν1, hνO⟩ := hP1 ν hν
    obtain ⟨b, hb, h1⟩ := hbd ν hν1 hνO
    have h2 := (h1 h (j)).smul hν1 (Division.isSymbol_of_hasDegree_compl (e := e) hν1 hθs hθd)
    rw [add_zero] at h2
    exact h2.sharp_iterate
  have htan : ∀ p : {p : (Fin m × Fin 3) × (Fin m × Fin 3) // p.1 ≠ p.2}, _ := fun p =>
    Division.exists_turnDiff_iterate_le (e := e) p.2 hA0 hβc hβ1 hr₁ hr₂ hβr hδ hP
      (fun ν hν => (hP1 ν hν).1) hθP hθu (j) (hsharp p.2)
  choose t₁ ht₁ C₁ l₁ hC₁ hl₁ htan using htan
  obtain ⟨t, ht, htt⟩ := exists_pos_forall_le ht₁
  have hCT : ∀ p, C₁ p ≤ ∑ p, C₁ p := fun p =>
    Finset.single_le_sum (fun p _ => hC₁ p) (Finset.mem_univ p)
  have hLT : ∀ p, l₁ p ≤ ∑ p, l₁ p := fun p =>
    Finset.single_le_sum (fun p _ => hl₁ p) (Finset.mem_univ p)
  set CT := ∑ p, C₁ p with hCTdef
  set LT := ∑ p, l₁ p with hLTdef
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun p _ => hC₁ p
  have hLT0 : 0 ≤ LT := Finset.sum_nonneg fun p _ => hl₁ p
  refine ⟨t, CT, LT, ht, hCT0, hLT0, fun {a a'} h l hl η hη hη1 hηt s hs => ?_⟩
  refine (htan ⟨(a, a'), h⟩ l ((hLT _).trans hl) η hη hη1 (fun y hy => (hηt y hy).trans (htt _)) s
    ⟨hs.1, hs.2.trans (htt _)⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (hCT _) (Real.exp_pos _).le

lemma exists_nat_add_one_ge (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, x ≤ ε / 2 * (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (x / (ε / 2))
  rw [div_le_iff₀ (half_pos hε)] at hk
  exact ⟨k, by nlinarith⟩

/-- The cutoff in both groups of electrons is a test function. -/
lemma isTest_sector (e : Division n m q) {K : Set (Config m)} (hK : IsCompact K) {f : Config m → ℝ}
    (hf : IsTest f) (hfK : ∀ X ∉ K, f X = 0) {η : Config q → ℝ} {c₀ : ℝ} (hη : ContDiff ℝ ∞ η)
    (hη0 : ∀ y, η y ≠ 0 → ‖y‖ ≤ c₀) : IsTest (fun x => f (e.leaving x) * η (e.staying x)) ∧
      tsupport (fun x => f (e.leaving x) * η (e.staying x)) ⊆
        {x | e.leaving x ∈ K ∧ ‖e.staying x‖ ≤ c₀} := by
  set Q : Set (Config n) := {x | e.leaving x ∈ K ∧ ‖e.staying x‖ ≤ c₀} with hQ
  have hQc : IsCompact Q := by
    obtain ⟨k₁, hk₁⟩ := hK.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded ((hK.isClosed.preimage e.continuous_leaving).inter
      (isClosed_le e.continuous_staying.norm continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨k₁ + c₀, fun x hx => (e.norm_le_add x).trans
        (add_le_add (hk₁ _ hx.1) hx.2)⟩)
  have hΦQ : ∀ x ∉ Q, f (e.leaving x) * η (e.staying x) = 0 := fun x hx => by
    by_contra h1
    refine hx ⟨?_, hη0 _ (right_ne_zero_of_mul h1)⟩
    by_contra h2
    exact left_ne_zero_of_mul h1 (hfK _ h2)
  exact ⟨⟨(hf.smooth.comp e.leavingL.contDiff).mul (hη.comp e.stayingL.contDiff),
    HasCompactSupport.intro hQc hΦQ⟩, closure_minimal (fun x hx => by
      by_contra h1
      exact hx (hΦQ x h1)) hQc.isClosed⟩

/-- **The gradient in a sector.** -/
theorem exists_sector_gradient (hWI : WeightedIdentity) (mol : Molecule) (E : ℝ) {D : ℝ}
    (hD : 0 < D) (hm : 1 ≤ m) {𝒞 O : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (hO : IsOpen O)
    (hO𝒞 : O ⊆ 𝒞) {A : ℝ} (hA0 : 0 ≤ A) {u lu : Config n → ℂ}
    {du : Fin n × Fin 3 → Config n → ℂ} (hu : HasH2Laplacian u du lu)
    (hbd : ∀ ν : Config m, ‖ν‖ = 1 → (∃ t : ℝ, 0 < t ∧ t • ν ∈ O) → ∃ b > 0,
      ∀ {a a' : Fin m × Fin 3} (h : a ≠ a') (k : ℕ), e.HasBounds h ν D b A k fun _ => u)
    {ε B : ℝ} (hε : 0 < ε)
    (hB : ∀ K ⊆ O, IsCompact K → ∃ C, HasPolynomialBound e D K u 0 B C)
    (hf : ∀ K ⊆ O, IsCompact K → ∃ C, HasPolynomialBound e D K (mol.shifted E u lu) 0 (B - 1) C)
    {X₀ : Config m} (hX₀ : X₀ ∈ O) :
    ∃ (H : OpenTest 𝒞) (η : Config q → ℝ) (K : Set (Config m)) (c r C l₀ : ℝ), IsCompact K ∧
      K ⊆ O ∧ (∀ X ∉ K, H X = 0) ∧ (∀ᶠ X in 𝓝 X₀, H X = 1) ∧ (∀ X, H X ≠ 0 → ‖X‖ ≤ r) ∧ 0 ≤ r ∧
      Continuous η ∧ (∀ y, |η y| ≤ 1) ∧ 0 < c ∧ (∀ y, ‖y‖ ≤ c → η y = 1) ∧ 0 ≤ C ∧ 0 ≤ l₀ ∧
      ∀ l ≥ l₀, ∃ G, HasH1Gradient (fun x => Real.exp (D * ‖e.leaving x‖) •
        ((H (Real.exp (-l) • e.leaving x) * η (Real.exp (-l) • e.staying x)) • u x)) G ∧
          ∑ p : Fin m × Fin 3, ∫ x, ‖G (e (.inl p.1), p.2) x‖ ^ 2 ≤
            C * Real.exp ((2 * (B - 1) + ε) * l) := by
  have hcone := h𝒞.isOpenCone hm
  have hX0 : X₀ ≠ 0 := hcone.ne_zero X₀ (hO𝒞 hX₀)
  obtain ⟨θ, β, K, P, δ, r₁, r₂, hθs, hθd, hβc, hβ1, hHt, hK, hKO, hHK, hH1, hr₁, hr₂, hβr, hδ, hP,
    hP1, hθP⟩ := exists_sector_cutoff hO hX₀ hX0
  have hK𝒞 := hKO.trans hO𝒞
  have hu2 := hu.hasH1Gradient.memLp
  obtain ⟨k, hk'⟩ := exists_nat_add_one_ge (A - B) hε
  obtain ⟨t, CT, LT, ht, hCT0, hLT0, htan⟩ := exists_sector_rotations (e := e) hA0 hθs hθd hβc hβ1
    hr₁ hr₂ hβr hδ hP hP1 hθP hu2 hbd (k + 1)
  -- The cutoff.
  obtain ⟨c₂, hc₂, hsep⟩ := exists_separation h𝒞 hK hK𝒞
  obtain ⟨R₀, hR₀, CR, hCR, hrad⟩ :=
    exists_radial_estimate hWI mol e hc₂ (a := c₂ / 2) (by linarith) hD
  set c₀ := min t (c₂ / 2 * r₁) with hc₀
  have hc0 : 0 < c₀ := by positivity
  let η : ContDiffBump (0 : Config q) := ⟨c₀ / 2, c₀, by positivity, by linarith⟩
  have hη0 : ∀ y, η y ≠ 0 → ‖y‖ ≤ c₀ := fun y hy => by
    have h1 : y ∈ Function.support η := hy
    rw [η.support_eq] at h1
    exact (mem_ball_zero_iff.1 h1).le
  have hη1 : ∀ y, |η y| ≤ 1 := fun y => by
    rw [abs_of_nonneg η.nonneg]
    exact η.le_one
  let Φ : Config n → ℝ := fun x => (β ‖e.leaving x‖ * θ (e.leaving x)) * η (e.staying x)
  obtain ⟨hΦ, hsupp⟩ : IsTest Φ ∧ tsupport Φ ⊆ {x | e.leaving x ∈ K ∧ ‖e.staying x‖ ≤ c₀} :=
    isTest_sector e hK hHt hHK η.contDiff hη0
  obtain ⟨CS, hCS, hscale⟩ := exists_scaled_solution mol e E D hΦ fun x hx =>
    hcone.ne_zero _ (hK𝒞 (hsupp hx).1)
  obtain ⟨Cu, hCu⟩ := hB K hKO hK
  obtain ⟨Cf, hCf⟩ := hf K hKO hK
  set C₀ := |Cu| + |Cf| with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  set Cg := CS * C₀ with hCg
  set Cm := Cg + CT + 1 with hCm
  have hCg0 : 0 ≤ Cg := by positivity
  have hCm1 : 1 ≤ Cm := by linarith
  set d : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hd
  let H : OpenTest 𝒞 := ⟨fun X => β ‖X‖ * θ X, hHt, (closure_minimal (fun X hX => by
    by_contra h1
    exact hX (hHK X h1)) hK.isClosed).trans hK𝒞⟩
  refine ⟨H, η, K, c₀ / 2, r₂, r₂ ^ 2 / r₁ ^ 2 * (CR * (Cg ^ 2 / r₁ ^ 2 + Cg ^ 2)) +
    1 / 2 * d ^ 2 * Cm ^ 2 / r₁ ^ 2, max LT (Real.log (R₀ / r₁)), hK, hKO, hHK, hH1, fun X hX =>
      (hβr _ (left_ne_zero_of_mul hX)).2, by linarith, η.continuous, hη1, half_pos hc0,
      fun y hy => η.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), by positivity,
      hLT0.trans (le_max_left _ _), fun l hl => ?_⟩
  have hl0 : 0 ≤ l := (hLT0.trans (le_max_left _ _)).trans hl
  set L := Real.exp l with hL
  have hL0 : 0 < L := Real.exp_pos l
  have hLinv : Real.exp (-l) * L = 1 := by rw [hL, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hR : R₀ ≤ r₁ * L := by
    have h2 : R₀ / r₁ ≤ L := (Real.log_le_iff_le_exp (by positivity)).1
      ((le_max_right _ _).trans hl)
    rwa [div_le_iff₀' hr₁] at h2
  -- The bounds over the support.
  set W : Config n → ℝ := fun x => Real.exp (D * ‖e.leaving x‖) with hW
  set T : Set (Config n) := {x | Real.exp (-l) • x ∈ tsupport Φ} with hT
  have hTK : T ⊆ {x | Real.exp (-l) • e.leaving x ∈ K} := fun x hx => (hsupp hx).1
  have hWu : eLpNorm (fun x => W x • u x) 2 (volume.restrict T) ≤
      ENNReal.ofReal (C₀ * Real.exp (B * l)) := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hTK le_rfl)).trans ?_
    have h1 := hCu l hl0
    simp only [zero_mul, add_zero] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hWf : eLpNorm (fun x => W x • mol.shifted E u lu x) 2 (volume.restrict T) ≤
      ENNReal.ofReal (C₀ * Real.exp ((B - 1) * l)) := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hTK le_rfl)).trans ?_
    have h1 := hCf l hl0
    simp only [zero_mul, add_zero] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hexpB : Real.exp ((B - 1) * l) = Real.exp (-l) * Real.exp (B * l) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexpB, mul_left_comm] at hWf
  obtain ⟨gv, lv, hv, hgv, hgf⟩ := hscale l hl0 u du lu hu _ (by positivity) hWu hWf
  rw [← mul_assoc, ← hCg] at hgv
  rw [mul_left_comm, ← mul_assoc CS, ← hCg, mul_left_comm, ← hexpB] at hgf
  set v : Config n → ℂ := fun x => Φ (Real.exp (-l) • x) • u x with hvdef
  have hr : ∀ x, v x ≠ 0 → e.leaving x ∈ coneOver K ∧ ‖e.staying x‖ ≤ c₀ * L ∧
      r₁ * L ≤ ‖e.leaving x‖ ∧ ‖e.leaving x‖ ≤ r₂ * L := fun x hx => by
    have h1 : Φ (Real.exp (-l) • x) ≠ 0 := left_ne_zero_of_smul hx
    have h2 := hsupp (subset_tsupport Φ h1)
    have h3 := hβr _ (left_ne_zero_of_mul (left_ne_zero_of_mul h1))
    have h4 : ∀ {k : ℕ} (z : Config k), z = L • Real.exp (-l) • z := fun z => by
      rw [smul_smul, mul_comm, hLinv, one_smul]
    have h5 : ∀ {k : ℕ} (z : Config k), ‖z‖ = ‖Real.exp (-l) • z‖ * L := fun z => by
      conv_lhs => rw [h4 z, norm_smul, Real.norm_of_nonneg hL0.le, mul_comm]
    refine ⟨⟨L, hL0, _, h2.1, h4 _⟩, ?_, ?_, ?_⟩
    · rw [h5 (e.staying x)]
      exact mul_le_mul_of_nonneg_right h2.2 hL0.le
    · rw [h5 (e.leaving x)]
      exact mul_le_mul_of_nonneg_right h3.1 hL0.le
    · rw [h5 (e.leaving x)]
      exact mul_le_mul_of_nonneg_right h3.2 hL0.le
  have hfar : ∀ x ∉ farRegion e c₂ (c₂ / 2) 0 (r₁ * L) 0, v x = 0 := fun x hx => by
    by_contra h1
    obtain ⟨h2, h3, h4, -⟩ := hr x h1
    refine hx ⟨h4, ?_, (hsep _ h2).1, (hsep _ h2).2, fun j _ => ?_⟩
    · refine h3.trans ((mul_le_mul_of_nonneg_right (min_le_right t _) hL0.le).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    · simp
  obtain ⟨G, hG, hN⟩ := hrad (r₁ * L) hR E v lv gv hv hfar (hgv.trans_lt ENNReal.ofReal_lt_top)
    (hgf.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨G, hG, ?_⟩
  -- The derivative along the radius.
  have hN' : ∫ x, ‖∑ p : Fin m × Fin 3, (e.leaving x p / ‖e.leaving x‖) •
      G (e (.inl p.1), p.2) x‖ ^ 2 ≤
        CR * (Cg ^ 2 / r₁ ^ 2 + Cg ^ 2) * Real.exp (2 * (B - 1) * l) := by
    refine hN.trans ?_
    have h1 := integral_sq_le_sq_of_eLpNorm_le (by positivity) hgv
    have h2 := integral_sq_le_sq_of_eLpNorm_le (by positivity) hgf
    rw [mul_assoc, ← sector_radial_algebra]
    exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h1 (by positivity)) h2)
      hCR
  -- The derivatives along the rotations.
  set M := Cm * Real.exp ((B + ε / 2) * l) with hM
  have hM0 : 0 ≤ M := by positivity
  set g : Config n → ℂ := fun x => W x • v x with hg
  have htan' : ∀ (a b : Fin m × Fin 3) (h : a ≠ b), ∀ s ∈ Set.Ioc 0 t,
      eLpNorm (fun x => s⁻¹ • (g (e.turn h s x) - g x)) 2 volume ≤ ENNReal.ofReal M := by
    intro a b h s hs
    have h1 := Division.eLpNorm_turnDiff_pow_le (e := e) (hab := h)
      (hgv.trans_lt ENNReal.ofReal_lt_top) s k
    have h2 : (fun _ => g : ℝ → Config n → ℂ) = fun _ x => (Real.exp (D * ‖e.leaving x‖) *
        (β (Real.exp (-l) * ‖e.leaving x‖) * η (Real.exp (-l) • e.staying x))) •
          (θ (e.leaving x) • u x) := by
      funext _ x
      have h3 : β ‖Real.exp (-l) • e.leaving x‖ * θ (Real.exp (-l) • e.leaving x) =
          β (Real.exp (-l) * ‖e.leaving x‖) * θ (e.leaving x) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        by_cases hx : e.leaving x = 0
        · rw [hx, smul_zero]
        · rw [hθd _ _ hx, zero_mul, Real.exp_zero, one_smul]
      change W x • ((β ‖Real.exp (-l) • e.leaving x‖ * θ (Real.exp (-l) • e.leaving x)) *
        η (Real.exp (-l) • e.staying x)) • u x = _
      rw [h3, smul_smul, smul_smul]
      congr 1
      ring
    have h3 := htan h l ((le_max_left _ _).trans hl) η η.continuous hη1
      (fun y hy => (hη0 y hy).trans (min_le_left _ _)) s hs
    rw [← h2] at h3
    exact Division.eLpNorm_diff_le_of_iterate hgv h3 hCg0 hCT0 hCm.ge hl0 hk'
  exact sector_gradient_algebra hr₁ hl0 hε.le (by positivity) (e.sum_gradient_le hG
    (r₀ := r₁ * L) (r₁ := r₂ * L) (by positivity) (fun x hx =>
      (hr x (right_ne_zero_of_smul hx)).2.2) ht hM0 htan' hN')

end MolecularGround
