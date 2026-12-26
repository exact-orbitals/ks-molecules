module

public import MolecularGround.Analysis.ConeFamily

/-!
# Components of the averages

The component of an average `∫ b(X) u(X, y) dX` along a function `f(y)` in `L²` is the integral of
`b` against `Division.component e f u X = ∫ conj f(y) u(X, y) dy`. So it is differentiable in the
scale (`Division.hasDerivAt_family`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)} {γ : Config m → ℝ} {e : Division n m q} {D : ℝ}

namespace Division

/-- The component of `u(X, ·)` along `f`. -/
def component (e : Division n m q) (f : Config q → ℂ) (u : Config n → ℂ) (X : Config m) : ℂ :=
  ∫ y, conj (f y) * u (e.join X y)

variable {f : Config q → ℂ} {u : Config n → ℂ}

/-- The product of `f(y)`, `u(X, y)` and a bounded function of `X` with compact support. -/
lemma integrable_component (e : Division n m q) (hf : MemLp f 2 volume) (hu : MemLp u 2 volume)
    {K : Set (Config m)} (hK : IsCompact K) :
    Integrable (fun p : Config m × Config q => conj (f p.2) * u (e.join p.1 p.2))
      ((volume.restrict K).prod volume) := by
  have h1 : MemLp (fun p : Config m × Config q => u (e.join p.1 p.2)) 2 (volume.prod volume) :=
    hu.comp_measurePreserving e.measurePreserving_join
  have h2 : MemLp (fun p : Config m × Config q => u (e.join p.1 p.2)) 2
      ((volume.restrict K).prod volume) := by
    refine h1.mono_measure ?_
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hK' : IsFiniteMeasure (volume.restrict K : Measure (Config m)) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have h3 : MemLp (fun p : Config m × Config q => conj (f p.2)) 2
      ((volume.restrict K).prod volume) := by
    have h4 : MemLp (fun p : Config m × Config q => f p.2) 2 ((volume.restrict K).prod volume) :=
      hf.comp_snd _
    exact h4.star
  exact h3.integrable_mul h2

lemma locallyIntegrable_component (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) :
    LocallyIntegrable (e.component f u) volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  exact (e.integrable_component hf hu hK).integral_prod_left

/-- **The component of an average.** -/
lemma inner_average (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) {ζ : Config m → ℝ}
    (hζ : IsTest ζ) :
    ∫ y, conj (f y) * e.average ζ u y = ∫ X, ζ X • e.component f u X := by
  have h1 := e.integrable_component hf hu hζ.compact.isCompact
  have h2 : Integrable (fun p : Config m × Config q => ζ p.1 • (conj (f p.2) * u (e.join p.1 p.2)))
      (volume.prod volume) := by
    obtain ⟨B, hB⟩ := hζ.compact.exists_bound_of_continuous hζ.smooth.continuous
    have h4 : Integrable (fun p : Config m × Config q =>
        (ζ p.1 : ℂ) * (conj (f p.2) * u (e.join p.1 p.2)))
        ((volume.restrict (tsupport ζ)).prod volume) :=
      h1.bdd_mul ((Complex.continuous_ofReal.comp
        (hζ.smooth.continuous.comp continuous_fst)).aestronglyMeasurable)
        (ae_of_all _ fun p => (Complex.norm_real _).trans_le (hB p.1))
    have h5 : (volume.restrict (tsupport ζ)).prod (volume : Measure (Config q)) =
        (volume.prod volume).restrict (tsupport ζ ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h5] at h4
    simp only [Complex.real_smul]
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h4
    refine ⟨subset_tsupport ζ fun h => hp ?_, Set.mem_univ _⟩
    simp only [h, Complex.ofReal_zero, zero_mul]
  have h3 : ∀ y, conj (f y) * e.average ζ u y =
      ∫ X, ζ X • (conj (f y) * u (e.join X y)) := fun y => by
    rw [average, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => mul_smul_comm _ _ _)
  simp only [h3, component, ← integral_smul]
  exact (integral_integral_swap h2).symm

/-- The dilations by bounded factors of a test function vanish outside of one compact subset of the
cone. -/
lemma _root_.MolecularGround.OpenTest.exists_dilate_support {ι : Type*} [Fintype ι]
    {𝒞 : Set (EuclideanSpace ℝ ι)} (h : IsOpenCone 𝒞) (a : OpenTest 𝒞) (l₀ : ℝ) :
    ∃ K ⊆ 𝒞, IsCompact K ∧ ∀ l ∈ Metric.ball l₀ 1, ∀ x ∉ K, OpenTest.dilate h l a x = 0 := by
  refine ⟨(fun p : ℝ × EuclideanSpace ℝ ι => Real.exp p.1 • p.2) ''
    (Metric.closedBall l₀ 1 ×ˢ tsupport a), ?_, ?_, fun l hl x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h.exp_smul_mem _ (a.2.2 hp.2)
  · exact ((isCompact_closedBall l₀ 1).prod a.isCompact).image (by fun_prop)
  · rw [OpenTest.dilate_apply, a.eq_zero, mul_zero]
    refine fun h1 => hx ⟨(l, Real.exp (-l) • x), ⟨Metric.ball_subset_closedBall hl, h1⟩, ?_⟩
    simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- The integral of a locally integrable function against the scaled test functions is
differentiable in the scale. -/
lemma hasDerivAt_integral_scaled (h : IsConeExponent 𝒞 γ) {P : Config m → ℂ}
    (hP : LocallyIntegrable P volume) (a : OpenTest 𝒞) (l₀ : ℝ) :
    HasDerivAt (fun l => ∫ X, (h.scaled D l a) X • P X)
      (-∫ X, (h.scaled D l₀ (OpenTest.divergence h.cone (OpenTest.mulNorm h.cone a))) X • P X)
      l₀ := by
  set c := OpenTest.divergence h.cone (OpenTest.mulNorm h.cone a) with hc
  obtain ⟨K, hK𝒞, hK, h1⟩ := OpenTest.exists_dilate_support h.cone c l₀
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    ((h.contDiffOn_expansionWeight D).continuousOn.mono hK𝒞)
  obtain ⟨M, hM⟩ := c.exists_derivBound 0
  have hint : ∀ b : OpenTest 𝒞, Integrable fun X => b X • P X := fun b =>
    hP.integrable_smul_left_of_hasCompactSupport b.smooth.continuous b.isTest.compact
  have hM0 := hM.nonneg
  set d : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hd
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
    (F := fun l X => (h.scaled D l a) X • P X) (F' := fun l X => (-(h.scaled D l c) X) • P X)
    (x₀ := l₀) (s := Metric.ball l₀ 1)
    (bound := K.indicator fun X => A * (Real.exp (d * (|l₀| + 1)) * M) * ‖P X‖)
    (Metric.ball_mem_nhds l₀ one_pos) (Eventually.of_forall fun l => (hint _).aestronglyMeasurable)
    (hint _) ?_ (ae_of_all _ fun X l hl => ?_) ?_ (ae_of_all _ fun X l hl => ?_)
  · refine h2.2.congr_deriv ?_
    simp only [neg_smul, integral_neg]
  · simp only [neg_smul]
    exact (hint _).neg.aestronglyMeasurable
  · by_cases hX : X ∈ K
    · rw [Set.indicator_of_mem hX, norm_smul, norm_neg]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      change ‖expansionWeight D γ X * (Real.exp (-(d * l)) * c (Real.exp (-l) • X))‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos (-(d * l))).le]
      refine mul_le_mul (hA X hX) ?_ (by positivity) ((norm_nonneg _).trans (hA X hX))
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hM _) (norm_nonneg _) (Real.exp_pos _).le
      have h3 : |l| ≤ |l₀| + 1 := by
        have h4 := abs_sub_abs_le_abs_sub l l₀
        have h5 : |l - l₀| < 1 := by simpa [Real.dist_eq] using hl
        linarith
      have h4 : 0 ≤ d := Nat.cast_nonneg _
      nlinarith [neg_abs_le l]
    · rw [Set.indicator_of_notMem hX]
      change ‖(-(expansionWeight D γ X * (OpenTest.dilate h.cone l c) X)) • P X‖ ≤ 0
      rw [h1 l hl X hX]
      simp
  · exact (integrable_indicator_iff hK.measurableSet).2
      (((locallyIntegrable_iff.1 hP) K hK).norm.const_mul _)
  · have h3 := (OpenTest.hasDerivAt_dilate h.cone l a X).const_mul (expansionWeight D γ X)
    refine (h3.smul_const (P X)).congr_deriv ?_
    rw [mul_neg]
    rfl

/-- **The derivative of the family in the scale.** -/
theorem hasDerivAt_family (h : IsConeExponent 𝒞 γ) (hu : MemLp u 2 volume)
    (hu' : e.IsAveraged 𝒞 u) (b : Lp ℂ 2 (volume : Measure (Config q))) (a : OpenTest 𝒞) (l : ℝ) :
    HasDerivAt (fun l => innerWith b (e.family h D u l a))
      (-innerWith b (e.family h D u l
        (OpenTest.divergence h.cone (OpenTest.mulNorm h.cone a)))) l := by
  have h1 : ∀ l a, innerWith b (e.family h D u l a) =
      ∫ X, (h.scaled D l a) X • e.component b u X := fun l a => by
    rw [← e.inner_average (Lp.memLp b) hu (h.scaled D l a).isTest, innerWith_apply, L2.inner_def]
    refine integral_congr_ae ((hu'.avg_ae (h.scaled D l a)).mono fun y hy => ?_)
    change inner ℂ _ ((e.family h D u l a).toFun y) = _
    rw [Division.family, hy, RCLike.inner_apply, mul_comm]
  simp only [h1]
  exact hasDerivAt_integral_scaled h (locallyIntegrable_component (Lp.memLp b) hu) a l

end Division

end MolecularGround
