module

public import MolecularGround.Statements.Removal
public import MolecularGround.Analysis.ConeGeometry
public import MolecularGround.Analysis.PatchSource

/-!
# The patch of a solution near a direction of escape

Let `w` solve `H_n w = E w`, with every exponential rate below `D` in the positions `X` of the
electrons that leave and an exponential weight in the other electrons, for the directions near `ν`.
For the cutoff `φ` and the weights `F = D|X| + δ escapeWeight (4/κ) ν k X` the functions `φ w` are
weighted patches, and their sources have norms that are bounded uniformly in `k`
(`exists_escapePatch`). If the norms of `e^F φ w` are bounded, then `w` has a rate above `D` for the
directions near `ν` (`memLp_of_bounded_patches`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {e : Division n m q} {E D b κ δ' R C : ℝ} {ν : Config m}
  {w : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ} {ψ φ : Config n → ℝ}

/-- The exponent `D|X| + δ escapeWeight (4/κ) ν k X`. -/
def Division.escapeExponent (e : Division n m q) (D δ κ : ℝ) (ν : Config m) (k : ℕ) :
    Config n → ℝ :=
  e.exponent D fun X => δ * escapeWeight (4 / κ) ν k X

lemma continuous_escapeExponent (k : ℕ) : Continuous (e.escapeExponent D δ' κ ν k) := by
  have h1 : Continuous fun X : Config m => escapeWeight (4 / κ) ν k X := by
    unfold escapeWeight
    have : Continuous fun X : Config m => ⟪ν, X⟫_ℝ := (innerSL ℝ ν).continuous
    fun_prop
  exact (continuous_const.mul e.continuous_leaving.norm).add
    (continuous_const.mul (h1.comp e.continuous_leaving))

/-- For fixed `k` the rate of the weight is below `D`. -/
lemma escapeExponent_le (hκ : 0 < κ) (hν : ‖ν‖ = 1) (hδ : 0 ≤ δ') (k : ℕ) (x : Config n) :
    e.escapeExponent D δ' κ ν k x ≤ 2 * δ' * k + (D - δ') * ‖e.leaving x‖ := by
  have h1 := mul_le_mul_of_nonneg_left (escapeWeight_le_sub (A := 4 / κ) (by positivity) hν k
    (e.leaving x)) hδ
  rw [Division.escapeExponent, Division.exponent]
  linarith

/-- A square root is smaller than an exponential function. -/
lemma sqrt_le_exp {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) : √r ≤ (1 + 1 / t) * Real.exp (t * r) := by
  have h1 : √r ≤ 1 + r := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * r))
    (by positivity : 0 ≤ 1 + 1 / t)
  have h3 : (1 + 1 / t) * (t * r + 1) = 1 + r + (t * r + 1 / t) := by
    field_simp
    ring
  have h4 : 0 ≤ t * r + 1 / t := by positivity
  linarith

/-- A function that lives in the cone, with a weight that the solution admits. -/
lemma memLp_smul_of_le {t s M : ℝ} {Ω : Set (Config n)} (hΩ : MeasurableSet Ω)
    (hw : MemLp (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2
      (volume.restrict Ω)) {a : Config n → ℝ} (ha : Measurable a) {z : Config n → ℂ}
    (hz : AEStronglyMeasurable z volume) (hz0 : ∀ x ∉ Ω, z x = 0) (hzw : ∀ x, ‖z x‖ ≤ ‖w x‖)
    (hM : 0 ≤ M) (h : ∀ x ∈ Ω, |a x| ≤ M * Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖)) :
    MemLp (fun x => a x • z x) 2 volume := by
  have h1 : (fun x => a x • z x) = Ω.indicator fun x => a x • z x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hz0 x hx, smul_zero]
  rw [h1, memLp_indicator_iff_restrict hΩ.nullMeasurableSet]
  refine (hw.const_smul M).mono (ha.aestronglyMeasurable.smul hz.restrict) ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hM,
    Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul (h x hx) (hzw x) (norm_nonneg _)
    (mul_nonneg hM (Real.exp_pos _).le)

/-- **The patches.** -/
theorem exists_escapePatch (h : IsH2Solution mol E w g) (hν : ‖ν‖ = 1) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 2) {κ₁ a δ : ℝ} (hκ₁ : κ ≤ κ₁) (ha : 0 < a) (hκa : 8 * κ ≤ a ^ 2) (hb : 0 < b)
    (hδ' : 0 < δ') (hδD : δ' ≤ D) (hδb : δ' * (4 / κ) ≤ b / 4) (hR : 1 ≤ R)
    (hφ : IsCutoff (coneRegion e ν κ (2 * R)) (coneInterior e ν κ (2 * R)) C ψ φ)
    (hf : ∀ (k : ℕ) (X : Config m), X ≠ 0 → ∀ j ∈ Finset.Icc 1 4,
      ‖iteratedFDeriv ℝ j (fun X => δ' * escapeWeight (4 / κ) ν k X) X‖ ≤ δ * ‖X‖ ^ (1 - j : ℤ))
    (hw : ∀ ε > 0, MemLp (fun x =>
      Real.exp ((D - ε) * ‖e.leaving x‖ + b * ‖e.staying x‖) • w x) 2
        (volume.restrict {x | e.leaving x ∈ coneOver (unitCap ν κ₁)})) :
    ∃ (lv : Config n → ℂ) (B : ℝ), ∀ k : ℕ,
      IsWeightedPatch e (unitCap ν κ₁) a δ R (fun X => δ' * escapeWeight (4 / κ) ν k X)
        (fun x => φ x • w x) lv (fun i x => φ x • g i x + partialDeriv i φ x • w x) ∧
      MemLp (fun x => Real.exp (e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖) •
        φ x • w x) 2 volume ∧
      MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.escapeExponent D δ' κ ν k x)) •
        φ x • w x) 2 volume ∧
      MemLp (fun x => Real.exp (e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖) •
        mol.shifted E (fun x => φ x • w x) lv x) 2 volume ∧
      MemLp (fun x => (√‖e.leaving x‖ * Real.exp (e.escapeExponent D δ' κ ν k x)) •
        mol.shifted E (fun x => φ x • w x) lv x) 2 volume ∧
      ∫ x, ‖Real.exp (e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖) •
        mol.shifted E (fun x => φ x • w x) lv x‖ ^ 2 ≤ B ∧
      ∫ x, ‖(√‖e.leaving x‖ * Real.exp (e.escapeExponent D δ' κ ν k x)) •
        mol.shifted E (fun x => φ x • w x) lv x‖ ^ 2 ≤ B := by
  have hD : 0 < D := hδ'.trans_le hδD
  have h2R : 0 < 2 * R := by linarith
  set Ω := coneRegion e ν κ (2 * R) with hΩ
  have mΩ : MeasurableSet Ω := (isClosed_coneRegion e ν κ (2 * R)).measurableSet
  have geo : ∀ x ∈ Ω, e.leaving x ∈ coneOver (unitCap ν κ₁) ∧ R ≤ ‖e.leaving x‖ ∧
      ‖e.staying x‖ ≤ a * ‖e.leaving x‖ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := coneRegion_geometry hν hκ hκ' hx
    have h4 : R ≤ ‖e.leaving x‖ := by linarith
    have h5 : 0 < ‖e.leaving x‖ := by linarith
    refine ⟨mem_coneOver_unitCap (norm_pos_iff.1 h5) (le_trans
      (mul_le_mul_of_nonneg_right (by linarith) h5.le) h1), h4, ?_⟩
    refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hκa (sq_nonneg _)
  have hwΩ : ∀ ε > 0, ∀ s ≤ b, MemLp (fun x =>
      Real.exp ((D - ε) * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2 (volume.restrict Ω) := by
    intro ε hε s hs
    refine ((hw ε hε).mono_measure (Measure.restrict_mono (fun x hx => (geo x hx).1)
      le_rfl)).mono ?_ (ae_of_all _ fun x => ?_)
    · have : Continuous fun x => Real.exp ((D - ε) * ‖e.leaving x‖ + s * ‖e.staying x‖) :=
        Real.continuous_exp.comp ((continuous_const.mul e.continuous_leaving.norm).add
          (continuous_const.mul e.continuous_staying.norm))
      exact this.aestronglyMeasurable.smul h.hasH1Gradient.memLp.aestronglyMeasurable.restrict
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := mul_le_mul_of_nonneg_right hs (norm_nonneg (e.staying x))
      linarith
  obtain ⟨lv, hv, hS⟩ := h.cutoff hφ
  have hv0 : ∀ x ∉ Ω, φ x • w x = 0 := fun x hx => by rw [hφ.eq_zero x hx, zero_smul]
  have hvw : ∀ x, ‖φ x • w x‖ ≤ ‖w x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (hφ.nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x)
  -- The weights.
  have m0 : ∀ k, Continuous (e.escapeExponent D δ' κ ν k) := fun k => continuous_escapeExponent k
  have m1 : ∀ k, Continuous fun x =>
      Real.exp (e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖) := fun k =>
    Real.continuous_exp.comp ((m0 k).add (continuous_const.mul e.continuous_staying.norm))
  have m2 : ∀ k, Continuous fun x =>
      √‖e.leaving x‖ * Real.exp (e.escapeExponent D δ' κ ν k x) := fun k =>
    e.continuous_leaving.norm.sqrt.mul (Real.continuous_exp.comp (m0 k))
  -- The source.
  have ht : 0 ≤ D - δ' / 2 := by linarith
  obtain ⟨H, hH, hSH⟩ := h.exists_source_bound hφ mΩ e ht (by positivity : 0 ≤ b / 2)
    (hwΩ (δ' / 2) (by positivity) (b / 2) (by linarith))
  have hsq : ∀ x, √‖e.leaving x‖ ≤ (1 + 1 / (δ' / 2)) * Real.exp (δ' / 2 * ‖e.leaving x‖) :=
    fun x => sqrt_le_exp (norm_nonneg _) (by positivity)
  set M₀ : ℝ := (1 + 1 / (δ' / 2)) * Real.exp ((D + δ' + b / 4) * (2 * (2 * R))) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hM1 : Real.exp ((D + δ' + b / 4) * (2 * (2 * R))) ≤ M₀ := by
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    have : 0 ≤ 1 / (δ' / 2) := by positivity
    linarith
  have a1 : ∀ k x, x ∉ coneInterior e ν κ (2 * R) →
      Real.exp (e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖) ≤
        M₀ * Real.exp ((D - δ' / 2) * ‖e.leaving x‖ + b / 2 * ‖e.staying x‖) := by
    intro k x hx
    have h1 := exponent_le hκ hκ' h2R hδ' hδD hb hδb hν k hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (h1.trans ?_)
    have := mul_nonneg hδ'.le (norm_nonneg (e.leaving x))
    linarith
  have a2 : ∀ k x, x ∉ coneInterior e ν κ (2 * R) →
      √‖e.leaving x‖ * Real.exp (e.escapeExponent D δ' κ ν k x) ≤
        M₀ * Real.exp ((D - δ' / 2) * ‖e.leaving x‖ + b / 2 * ‖e.staying x‖) := by
    intro k x hx
    have h1 := exponent_le hκ hκ' h2R hδ' hδD hb hδb hν k hx
    refine (mul_le_mul_of_nonneg_right (hsq x) (Real.exp_pos _).le).trans ?_
    rw [hM₀, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : 0 ≤ b / 4 * ‖e.staying x‖ := by positivity
    change e.escapeExponent D δ' κ ν k x + b / 4 * ‖e.staying x‖ ≤ _ at h1
    linarith
  have hsrc : ∀ {c : Config n → ℝ}, Continuous c → (∀ x, 0 ≤ c x) →
      (∀ x, x ∉ coneInterior e ν κ (2 * R) → c x ≤
        M₀ * Real.exp ((D - δ' / 2) * ‖e.leaving x‖ + b / 2 * ‖e.staying x‖)) →
      MemLp (fun x => c x • mol.shifted E (fun x => φ x • w x) lv x) 2 volume ∧
        ∫ x, ‖c x • mol.shifted E (fun x => φ x • w x) lv x‖ ^ 2 ≤ ∫ x, ‖M₀ * H x‖ ^ 2 := by
    intro c hc hc0 hcM
    have h1 : ∀ x, ‖c x • mol.shifted E (fun x => φ x • w x) lv x‖ ≤ ‖M₀ * H x‖ := by
      intro x
      refine le_trans ?_ (le_abs_self _)
      rw [hS]
      by_cases hx : x ∈ coneInterior e ν κ (2 * R)
      · rw [cutoffSource_eq_zero hφ (Or.inr hx), smul_zero, norm_zero]
        exact mul_nonneg hM₀0 ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hSH x))
      · rw [norm_smul, Real.norm_of_nonneg (hc0 x)]
        refine (mul_le_mul_of_nonneg_right (hcM x hx) (norm_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hSH x) hM₀0
    have h2 := (hH.const_mul M₀).mono (hc.aestronglyMeasurable.smul
      (hv.memLp_shifted (mol := mol) (E := E)).aestronglyMeasurable) (ae_of_all _ h1)
    exact ⟨h2, integral_mono (h2.integrable_norm_pow two_ne_zero)
      ((hH.const_mul M₀).integrable_norm_pow two_ne_zero)
        fun x => pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2⟩
  refine ⟨lv, ∫ x, ‖M₀ * H x‖ ^ 2, fun k => ⟨⟨contDiffOn_const.mul (contDiffOn_escapeWeight _ _ _),
    fun j hj X _ hX => hf k X (norm_pos_iff.1 (by linarith)) j hj, hv, fun x hx =>
      geo x (by_contra fun h => hx (hv0 x h))⟩, ?_, ?_,
    (hsrc (m1 k) (fun x => (Real.exp_pos _).le) (a1 k)).1,
    (hsrc (m2 k) (fun x => by positivity) (a2 k)).1,
    (hsrc (m1 k) (fun x => (Real.exp_pos _).le) (a1 k)).2,
    (hsrc (m2 k) (fun x => by positivity) (a2 k)).2⟩⟩
  · refine memLp_smul_of_le mΩ (hwΩ δ' hδ' b le_rfl) (m1 k).measurable
      hv.hasH1Gradient.memLp.aestronglyMeasurable hv0 hvw (Real.exp_pos (2 * δ' * k)).le
        fun x _ => ?_
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := escapeExponent_le (e := e) (D := D) hκ hν hδ'.le k x
    have h2 : 0 ≤ b * ‖e.staying x‖ := by positivity
    linarith
  · refine memLp_smul_of_le mΩ (hwΩ (δ' / 2) (by positivity) b le_rfl) (m2 k).measurable
      hv.hasH1Gradient.memLp.aestronglyMeasurable hv0 hvw
        (by positivity : 0 ≤ (1 + 1 / (δ' / 2)) * Real.exp (2 * δ' * k)) fun x _ => ?_
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hsq x) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 := escapeExponent_le (e := e) (D := D) hκ hν hδ'.le k x
    have h2 : 0 ≤ b * ‖e.staying x‖ := by positivity
    linarith

/-- **The rate improves if the patches are bounded.** -/
theorem memLp_of_bounded_patches (h : IsH2Solution mol E w g) (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / 2) (hδ' : 0 < δ') (hD : 0 ≤ D)
    (hφ : IsCutoff (coneRegion e ν κ R) (coneInterior e ν κ R) C ψ φ) {B : ℝ}
    (hk : ∀ k, MemLp (fun x => Real.exp (e.escapeExponent D δ' κ ν k x) • φ x • w x) 2 volume)
    (hB : ∀ k, ∫ x, ‖Real.exp (e.escapeExponent D δ' κ ν k x) • φ x • w x‖ ^ 2 ≤ B) :
    MemLp (fun x => Real.exp ((D + δ' / 2) * ‖e.leaving x‖) • w x) 2
      (volume.restrict {x | e.leaving x ∈ roundCone ν (κ / 8) ∧
        ‖e.staying x‖ < κ / 4 * ‖e.leaving x‖}) := by
  -- The limit of the weights.
  set P : Config n → ℝ := fun x => D * ‖e.leaving x‖ +
    δ' * ((1 - 4 / κ) * ‖e.leaving x‖ + 4 / κ * ⟪ν, e.leaving x⟫_ℝ) with hP
  have h1 : MemLp (fun x => Real.exp (P x) • φ x • w x) 2 volume := by
    refine (memLp_of_tendsto hk (ae_of_all _ fun x => ?_) hB).1
    refine ((Real.continuous_exp.tendsto _).comp ?_).smul_const _
    exact tendsto_const_nhds.add ((tendsto_escapeWeight (4 / κ) ν (e.leaving x)).const_mul δ')
  set S : Set (Config n) := {x | e.leaving x ∈ roundCone ν (κ / 8) ∧
    ‖e.staying x‖ < κ / 4 * ‖e.leaving x‖} with hS
  have hSm : MeasurableSet S := by
    have s1 : IsOpen {x : Config n | (1 - κ / 8) * ‖e.leaving x‖ < ⟪ν, e.leaving x⟫_ℝ} :=
      isOpen_lt (continuous_const.mul e.continuous_leaving.norm)
        ((innerSL ℝ ν).continuous.comp e.continuous_leaving)
    have s2 : IsOpen {x : Config n | ‖e.staying x‖ < κ / 4 * ‖e.leaving x‖} :=
      isOpen_lt e.continuous_staying.norm (continuous_const.mul e.continuous_leaving.norm)
    exact (s1.inter s2).measurableSet
  have hw := h.hasH1Gradient.memLp
  have h2 := (h1.norm.add (hw.norm.const_mul (Real.exp ((D + δ' / 2) * (2 * R))))).restrict S
  have h3 : Continuous fun x => Real.exp ((D + δ' / 2) * ‖e.leaving x‖) :=
    Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)
  refine h2.mono (h3.aestronglyMeasurable.smul hw.aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem hSm] with x hx
  obtain ⟨hx1, hx2⟩ := hx
  change (1 - κ / 8) * ‖e.leaving x‖ < ⟪ν, e.leaving x⟫_ℝ at hx1
  refine le_trans ?_ (le_abs_self _)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hr := norm_nonneg (e.leaving x)
  by_cases h4 : ‖x‖ ≤ 2 * R
  · have h5 := (norm_leaving_le e x).trans h4
    have h6 : Real.exp ((D + δ' / 2) * ‖e.leaving x‖) ≤ Real.exp ((D + δ' / 2) * (2 * R)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 (by linarith))
    exact (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  · have h5 : x ∈ coneInterior e ν κ R := by
      refine ⟨not_le.1 h4, lt_of_le_of_lt ?_ hx1⟩
      have h6 := e.norm_le_add x
      have h7 : ‖x‖ ≤ (1 + κ / 4) * ‖e.leaving x‖ := by linarith
      refine (mul_le_mul_of_nonneg_left h7 (by linarith)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hr
      nlinarith [sq_nonneg κ]
    have h6 : (D + δ' / 2) * ‖e.leaving x‖ ≤ P x := by
      have h7 : 4 / κ * ((1 - κ / 8) * ‖e.leaving x‖) = (4 / κ - 1 / 2) * ‖e.leaving x‖ := by
        field_simp
        ring
      have h8 := mul_le_mul_of_nonneg_left hx1.le (by positivity : 0 ≤ 4 / κ)
      rw [h7] at h8
      have h9 : 1 / 2 * ‖e.leaving x‖ ≤ (1 - 4 / κ) * ‖e.leaving x‖ +
        4 / κ * ⟪ν, e.leaving x⟫_ℝ := by linarith
      have h10 := mul_le_mul_of_nonneg_left h9 hδ'.le
      simp only [hP]
      linarith
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    change _ ≤ ‖Real.exp (P x) • φ x • w x‖
    rw [hφ.eq_one x h5, one_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h6) (norm_nonneg _)

end MolecularGround
