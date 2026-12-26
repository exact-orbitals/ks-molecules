module

public import MolecularGround.Analysis.ComponentControl
public import MolecularGround.Analysis.ScalarFlatProof
public import MolecularGround.Analysis.FarWeight

/-!
# The flat estimate for one component

Let `φ(y)` solve `H_q φ = L φ`. The component of `v(X, y)` along `φ` is a function `g(X)` with the
equation `-½Δg = ⟨φ, -½Δv + (W(y) - L) v⟩`. The flat estimate for `-½Δ + ½D²` gives a bound of `g`
with the weight `exp(D|X| + f(X))`, and the constant in it gets as small as we want with the power
of `|X|` in this weight (`Division.exists_flat_component_le`).
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- A weight that is continuous on a compact set, times a function in `L²` that vanishes off this
set. -/
lemma memLp_smul_of_isCompact {ι : Type*} [Fintype ι] {s : Set (EuclideanSpace ℝ ι)}
    (hs : IsCompact s) {w : EuclideanSpace ℝ ι → ℝ} (hw : ContinuousOn w s)
    {z : EuclideanSpace ℝ ι → ℂ} (hz : MemLp z 2 volume) (h0 : ∀ᵐ x, x ∉ s → z x = 0) :
    MemLp (fun x => w x • z x) 2 volume := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hw
  have h1 : (fun x => s.indicator w x • z x) =ᵐ[volume] fun x => w x • z x := by
    filter_upwards [h0] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
    · rw [hx hxs, smul_zero, smul_zero]
  have h2 : AEStronglyMeasurable (s.indicator w) volume :=
    (aestronglyMeasurable_indicator_iff hs.measurableSet).2
      (hw.aestronglyMeasurable hs.measurableSet)
  refine (hz.of_le_mul (c := |M|) (h2.smul hz.aestronglyMeasurable) ?_).ae_eq h1
  refine ae_of_all _ fun x => ?_
  rw [Pi.smul_apply', norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    exact (hM x hxs).trans (le_abs_self _)
  · rw [Set.indicator_of_notMem hxs, norm_zero]
    exact abs_nonneg _

/-- One more power of `|x|/R` in the weight. -/
lemma exp_flatExponent_add_one {ι : Type*} [Fintype ι] {η : EuclideanSpace ℝ ι → ℝ}
    {D B σ R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    Real.exp (flatExponent D (B + 1) σ R η x) =
      R⁻¹ * (‖x‖ * Real.exp (D * ‖x‖ + flatExponent 0 B σ R η x)) := by
  have h1 : flatExponent D (B + 1) σ R η x =
      Real.log (‖x‖ / R) + (D * ‖x‖ + flatExponent 0 B σ R η x) := by
    simp only [flatExponent]
    ring
  rw [h1, Real.exp_add, Real.exp_log (div_pos (norm_pos_iff.2 hx) hR)]
  ring

namespace Division

variable (e : Division n m q)

lemma memLp_residual {mol : Molecule} {L : ℝ} {v lv : Config n → ℂ}
    {dv : Fin n × Fin 3 → Config n → ℂ} (h : HasH2Laplacian v dv lv) :
    MemLp (e.residual mol L v lv) 2 volume := by
  have h1 : MemLp (fun x => mol.coulombEnergy (e.staying x) • v x) 2 volume :=
    h.hasH1Gradient.memLp_coulombEnergy_select (e.injective.comp Sum.inr_injective)
  have h2 := (h.memLp_laplacian.const_smul (-(1 / 2 : ℝ))).add
    (h1.sub (h.hasH1Gradient.memLp.const_smul L))
  convert h2 using 1
  funext x
  simp only [residual, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

/-- The exponent of the flat estimate is continuous on the support of `v`. -/
lemma continuousOn_flatExponent {η : Config m → ℝ} (hη : IsFlatAngularWeight η) (D B σ : ℝ)
    {R : ℝ} (hR : 0 < R) {v : Config n → ℂ} (hv : ∀ x, v x ≠ 0 → R ≤ ‖e.leaving x‖) :
    ContinuousOn (e.exponent D (flatExponent 0 B σ R η)) (tsupport v) ∧
      ∀ x ∈ tsupport v, R ≤ ‖e.leaving x‖ := by
  have h1 : tsupport v ⊆ {x | R ≤ ‖e.leaving x‖} :=
    closure_minimal (fun x hx => hv x hx) (isClosed_le continuous_const e.continuous_leaving.norm)
  have h2 : ∀ x ∈ tsupport v, e.leaving x ∈ ({0}ᶜ : Set (Config m)) := fun x hx h3 =>
    absurd (h1 hx) (by
      simp only [Set.mem_ofPred_eq, not_le]
      rw [show e.leaving x = 0 from h3, norm_zero]
      exact hR)
  exact ⟨((continuous_const.mul e.continuous_leaving.norm).continuousOn).add
    ((flatExponent_smooth hη hR).continuousOn.comp e.continuous_leaving.continuousOn h2), h1⟩

/-- **The flat estimate for a component.** -/
theorem exists_flat_component_le (hm : 1 ≤ m) {D : ℝ} (hD : 0 < D) {η : Config m → ℝ}
    (hη : IsFlatAngularWeight η) :
    ∃ c > 0, ∃ B₀ > 0, ∀ B ≥ B₀, ∃ σ₀ > 0, ∀ σ ∈ Set.Ioc 0 σ₀, ∃ R₀ > 0, ∀ R ≥ R₀,
      ∀ (mol : Molecule) (L : ℝ) (φ lφ : Config q → ℝ) (dφ : Fin q × Fin 3 → Config q → ℝ)
        (v lv : Config n → ℂ) (dv : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian φ dφ lφ →
      lφ =ᵐ[volume] (fun y => 2 * ((mol.coulombEnergy y - L) * φ y)) →
      HasH2Laplacian v dv lv → HasCompactSupport v → (∀ x, v x ≠ 0 → R ≤ ‖e.leaving x‖) →
      c * B * ∫ X, ‖e.realComponent φ
          (fun x => Real.exp (e.exponent D (flatExponent 0 B σ R η) x) • v x) X‖ ^ 2 ≤
        ∫ X, ‖e.realComponent φ (fun x =>
          (‖e.leaving x‖ * Real.exp (e.exponent D (flatExponent 0 B σ R η) x)) •
            (e.residual mol L v lv x + (D ^ 2 / 2) • v x)) X‖ ^ 2 := by
  obtain ⟨c, hc, B₀, hB₀, h⟩ := scalarFlatEstimate (Fin m × Fin 3) ℂ D hD η hη
  refine ⟨c, hc, B₀, hB₀, fun B hB => ?_⟩
  obtain ⟨σ₀, hσ₀, h⟩ := h (B + 1) (by linarith)
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  obtain ⟨R₀, hR₀, h⟩ := h σ hσ
  refine ⟨R₀, hR₀, fun R hR mol L φ lφ dφ v lv dv hφ hφL hv hvc hvR => ?_⟩
  have hres : MemLp (e.residual mol L v lv) 2 volume := e.memLp_residual hv
  have hR0 : 0 < R := hR₀.trans_le hR
  have hB0 : 0 < B := hB₀.trans_le hB
  have hφ2 := hφ.hasH1Gradient.memLp
  have hv2 := hv.hasH1Gradient.memLp
  set F : Config m → ℝ := fun X => D * ‖X‖ + flatExponent 0 B σ R η X with hF
  have hFe : ∀ x, e.exponent D (flatExponent 0 B σ R η) x = F (e.leaving x) := fun x => rfl
  simp only [hFe]
  -- The support of the component.
  have hg0 : ∀ X, e.realComponent φ v X ≠ 0 → ∃ y, v (e.join X y) ≠ 0 := by
    intro X hX
    by_contra hc
    push Not at hc
    exact hX (by simp [realComponent, hc])
  have hgR : ∀ X, e.realComponent φ v X ≠ 0 → R ≤ ‖X‖ := by
    intro X hX
    obtain ⟨y, hy⟩ := hg0 X hX
    simpa only [e.leaving_join] using hvR _ hy
  have hgc : HasCompactSupport (e.realComponent φ v) := by
    refine HasCompactSupport.intro (hvc.isCompact.image e.continuous_leaving) fun X hX => ?_
    by_contra h1
    obtain ⟨y, hy⟩ := hg0 X h1
    exact hX ⟨_, subset_tsupport _ hy, e.leaving_join X y⟩
  have h1 := h R hR _ _ _ (e.hasH2Laplacian_realComponent_residual hφ hφL hv) hgc hgR
  -- A weight in `X` in front of a component.
  have hw : ∀ (w : Config m → ℝ) (z : Config n → ℂ) (X : Config m),
      e.realComponent φ (fun x => w (e.leaving x) • z x) X = w X • e.realComponent φ z X := by
    intro w z X
    simp only [realComponent, e.leaving_join]
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y => smul_comm _ _ _)
  have hne : ∀ᵐ X : Config m, X ≠ 0 := by
    filter_upwards [(isRelative_posL (⟨0, hm⟩ : Fin m)).ae_ne 0] with X hX hX0
    exact hX (by rw [hX0, map_zero, sub_zero])
  -- The right side of the estimate.
  set r : Config n → ℂ := fun x => e.residual mol L v lv x + (D ^ 2 / 2) • v x with hr
  have hr2 : MemLp r 2 volume := hres.add (hv2.const_smul (D ^ 2 / 2))
  have h2 : (fun X => Real.exp (flatExponent D (B + 1) σ R η X) •
      (-(1 / 2 : ℝ) • -(2 : ℝ) • e.realComponent φ (e.residual mol L v lv) X +
        (D ^ 2 / 2) • e.realComponent φ v X)) =ᵐ[volume]
      R⁻¹ • e.realComponent φ (fun x => (‖e.leaving x‖ * Real.exp (F (e.leaving x))) • r x) := by
    filter_upwards [hne, (e.memLp_realComponent hφ2 hres).1, (e.memLp_realComponent hφ2 hv2).1]
      with X hX i1 i2
    have h3 : e.realComponent φ r X =
        e.realComponent φ (e.residual mol L v lv) X + (D ^ 2 / 2) • e.realComponent φ v X := by
      have h4 : ∫ y, (φ y • e.residual mol L v lv (e.join X y) +
          (D ^ 2 / 2) • φ y • v (e.join X y)) = _ := integral_add i1 (i2.smul (D ^ 2 / 2))
      simp only [realComponent]
      rw [← integral_smul, ← h4]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hr, smul_add]
      rw [smul_comm (φ y)]
    rw [Pi.smul_apply, hw (fun X => ‖X‖ * Real.exp (F X)) r X, h3,
      exp_flatExponent_add_one hR0 hX]
    simp only [hF]
    module
  -- The left side.
  have h3 : ∀ X, ‖(√B * R⁻¹) • e.realComponent φ (fun x => Real.exp (F (e.leaving x)) • v x) X‖ ≤
      ‖(flatMassWeight (B + 1) σ R ‖X‖ * Real.exp (flatExponent D (B + 1) σ R η X)) •
        e.realComponent φ v X‖ := by
    intro X
    rw [hw (fun X => Real.exp (F X)) v X]
    by_cases hX : e.realComponent φ v X = 0
    · simp [hX]
    have hXR := hgR X hX
    have hX0 : 0 < ‖X‖ := hR0.trans_le hXR
    rw [exp_flatExponent_add_one hR0 (norm_pos_iff.1 hX0), smul_smul, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by
      unfold flatMassWeight; positivity)]
    have h4 : √B ≤ √(B + 1 + σ * R * (R / ‖X‖) ^ (1 / 4 : ℝ) / 4) := by
      refine Real.sqrt_le_sqrt ?_
      have := mul_nonneg (mul_nonneg hσ.1.le hR0.le)
        (Real.rpow_nonneg (div_nonneg hR0.le hX0.le) (1 / 4 : ℝ))
      linarith
    have h5 : flatMassWeight (B + 1) σ R ‖X‖ * (R⁻¹ * (‖X‖ * Real.exp (F X))) =
        √(B + 1 + σ * R * (R / ‖X‖) ^ (1 / 4 : ℝ) / 4) * R⁻¹ * Real.exp (F X) := by
      unfold flatMassWeight
      field_simp
    change _ ≤ flatMassWeight (B + 1) σ R ‖X‖ * (R⁻¹ * (‖X‖ * Real.exp (F X)))
    rw [h5]
    gcongr
  -- The two functions are in `L²`.
  have hFc : ContinuousOn (fun x => F (e.leaving x)) (tsupport v) :=
    (e.continuousOn_flatExponent hη D B σ hR0 hvR).1
  have hv0 : ∀ x ∉ tsupport v, v x = 0 := fun x => image_eq_zero_of_notMem_tsupport
  have k1 : MemLp (fun x => Real.exp (F (e.leaving x)) • v x) 2 volume :=
    memLp_smul_of_isCompact hvc.isCompact (Real.continuous_exp.comp_continuousOn hFc) hv2
      (ae_of_all _ hv0)
  have k2 : MemLp (fun x => (‖e.leaving x‖ * Real.exp (F (e.leaving x))) • r x) 2 volume := by
    refine memLp_smul_of_isCompact hvc.isCompact (e.continuous_leaving.norm.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hFc)) hr2 ?_
    filter_upwards [ae_shifted_eq_zero (mol := mol) (E := 0) hv (isClosed_tsupport v) hv0]
      with x hx hxs
    have h4 := hx hxs
    simp only [Molecule.shifted, hv0 x hxs, smul_zero, add_zero] at h4
    simp only [hr, residual, hv0 x hxs, smul_zero, add_zero, h4]
  have k1' := (e.memLp_realComponent hφ2 k1).2.1
  have k2' := (e.memLp_realComponent hφ2 k2).2.1
  -- Conclusion.
  have h4 := h1.trans (le_of_eq (by rw [eLpNorm_congr_ae h2]))
  have h5 : eLpNorm ((√B * R⁻¹) • e.realComponent φ
      fun x => Real.exp (F (e.leaving x)) • v x) 2 volume ≤ _ :=
    eLpNorm_mono (k1'.const_smul (√B * R⁻¹)).aestronglyMeasurable h3
  have h6 := (mul_le_mul_right (pow_le_pow_left₀ zero_le h5 2) (ENNReal.ofReal c)).trans h4
  rw [eLpNorm_sq_eq_ofReal (k1'.const_smul (√B * R⁻¹)),
    eLpNorm_sq_eq_ofReal (k2'.const_smul R⁻¹), ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)] at h6
  simp only [Pi.smul_apply, norm_smul, mul_pow] at h6
  rw [integral_const_mul, integral_const_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    mul_pow, Real.sq_sqrt hB0.le] at h6
  have h7 : 0 < (R⁻¹) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h7
  linarith

end Division

end MolecularGround
