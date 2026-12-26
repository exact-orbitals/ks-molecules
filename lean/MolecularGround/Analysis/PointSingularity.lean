module

public import MolecularGround.Analysis.LocalSobolevBootstrap
public import MolecularGround.Analysis.ScalarLocalAngular

/-!
# A bounded solution near a point that is left out

In four dimensions a bounded function that solves `Δ u = l` off a point, with a bounded `l`,
solves the equation across the point (`HasWeakLaplacianIn.of_diff_singleton`): a cutoff at the
scale `1/R` costs `R²` in its second derivatives and lives on a ball of volume `R⁻⁴`.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- A smooth function on an open set solves the weak equation with its own Laplacian. -/
theorem hasWeakLaplacianIn_of_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {u l : EuclideanSpace ℝ ι → ℂ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hl : ∀ x ∈ Ω, Δ u x = l x) : HasWeakLaplacianIn Ω u l := by
  intro η hη hs
  obtain ⟨ζ, h1, h2, -, V, h3, h4, h5⟩ := exists_cutoff_eq_one hΩ hη.compact hs
  have h6 : HasWeakLaplacianIn (V ∩ Ω) (fun x => ζ x • u x) (Δ fun x => ζ x • u x) :=
    fun η hη _ => (h1.smul_of_contDiffOn hΩ h2 hu).hasH2Laplacian_of_compact.weak η hη
  refine h6.congr_on (fun x hx => ?_) (fun x hx => ?_) η hη (subset_inter h4 hs)
  · simp [h5 x hx.1]
  · rw [← hl x hx.2]
    refine (scalar_laplacian_congr ?_).symm
    filter_upwards [h3.mem_nhds hx.1] with y hy
    simp [h5 y hy]

/-- A cutoff of a test function at the scale `1/R`: its Laplacian is at most a constant times
`R²` and lives on the ball of radius `1/R`. -/
private lemma exists_laplacian_cutoff_le {χ η : EuclideanSpace ℝ (Fin 4) → ℝ} (hχ : IsTest χ)
    (hη : IsTest η) (hs : tsupport χ ⊆ ball 0 1) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x, |Δ (fun x => χ (R • x) • η x) x| ≤ C * R ^ 2 ∧
      |χ (R • x) • η x| ≤ C * R ^ 2 ∧ (x ∉ closedBall 0 R⁻¹ →
        Δ (fun x => χ (R • x) • η x) x = 0 ∧ χ (R • x) • η x = 0) := by
  have hb : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℝ}, IsTest f → ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C :=
    fun hf => by
      obtain ⟨C, h⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
      exact ⟨C, (norm_nonneg _).trans (h 0), h⟩
  obtain ⟨a, ha, ha'⟩ := hb hχ
  obtain ⟨b, hb0, hb'⟩ := hb hη
  obtain ⟨c, hc, hc'⟩ := hb hη.laplacian
  obtain ⟨d, hd, hd'⟩ := hb hχ.laplacian
  choose e he he' using fun i => hb (hχ.partialDeriv i)
  choose g hg hg' using fun i => hb (hη.partialDeriv i)
  have hR : ∀ R : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => χ (R • x) := fun R =>
    hχ.smooth.comp (contDiff_const_smul R)
  have h1 : ∀ (R : ℝ) x, Δ (fun x => χ (R • x)) x = R ^ 2 * Δ χ (R • x) := fun R x => by
    rw [laplacian_eq_sum_partialDeriv (hR R), laplacian_eq_sum_partialDeriv hχ.smooth,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [funext fun y => partialDeriv_comp_smul R χ i y]
    have h2 := partialDeriv_smul (differentiableAt_const R)
      (((hχ.partialDeriv i).smooth.comp (contDiff_const_smul R)).differentiable (by simp) x) i
    simp only [Function.comp_def, smul_eq_mul] at h2 ⊢
    rw [h2, partialDeriv_comp_smul R (partialDeriv i χ) i x]
    simp [partialDeriv]
    ring
  have h2 : ∀ (R : ℝ) x, Δ (fun x => χ (R • x) • η x) x = χ (R • x) * Δ η x +
      2 * ∑ i, R * partialDeriv i χ (R • x) * partialDeriv i η x +
        R ^ 2 * Δ χ (R • x) * η x := fun R x => by
    rw [laplacian_smul_eq (hR R) hη.smooth, h1]
    simp only [partialDeriv_comp_smul, smul_eq_mul]
  refine ⟨a * c + 2 * ∑ i, e i * g i + d * b + a * b, by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (he i) (hg i)
    positivity, fun R hR1 x => ⟨?_, ?_, fun hx => ?_⟩⟩
  · rw [h2]
    have hS := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (he i) (hg i)
    have h3 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have h4 : |χ (R • x) * Δ η x| ≤ a * c := by
      rw [abs_mul]; exact mul_le_mul (ha' _) (hc' _) (abs_nonneg _) ha
    have h5 : |∑ i, R * partialDeriv i χ (R • x) * partialDeriv i η x| ≤
        R * ∑ i, e i * g i := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ R), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (he' i _) (hg' i _) (abs_nonneg _) (he i))
        (by linarith)
    have h6 : |R ^ 2 * Δ χ (R • x) * η x| ≤ R ^ 2 * (d * b) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hd' _) (hb' _) (abs_nonneg _) hd)
        (by positivity)
    have h7 : R * ∑ i, e i * g i ≤ R ^ 2 * ∑ i, e i * g i :=
      mul_le_mul_of_nonneg_right (by nlinarith) hS
    have h8 : a * c ≤ a * c * R ^ 2 := le_mul_of_one_le_right (by positivity) h3
    have h9 : 0 ≤ a * b * R ^ 2 := by positivity
    rw [abs_le] at *
    constructor <;> nlinarith
  · have hS := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (he i) (hg i)
    rw [smul_eq_mul, abs_mul]
    have h3 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    refine (mul_le_mul (ha' _) (hb' _) (abs_nonneg _) ha).trans
      ((le_add_of_nonneg_left (by positivity)).trans (le_mul_of_one_le_right (by positivity) h3))
  · have hR0 : 0 < R := by linarith
    have h3 : R • x ∉ tsupport χ := fun h => hx <| by
      have h4 := hs h
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR0.le] at h4
      rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' hR0]
      exact h4.le
    rw [h2, laplacian_eq_zero_of_notMem_tsupport h3, image_eq_zero_of_notMem_tsupport h3]
    simp [partialDeriv_eq_zero_of_notMem_tsupport h3]

private lemma of_diff_singleton_of_bounded {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {u l : EuclideanSpace ℝ (Fin 4) → ℂ} {M : ℝ}
    (h : HasWeakLaplacianIn (Ω \ {0}) u l) (hu : AEStronglyMeasurable u volume)
    (hl : AEStronglyMeasurable l volume) (huM : ∀ x, ‖u x‖ ≤ M) (hlM : ∀ x, ‖l x‖ ≤ M) :
    HasWeakLaplacianIn Ω u l := by
  intro η hη hs
  obtain ⟨χ, h1, h2, h3, V, h4, h5, h6⟩ := exists_cutoff_eq_one
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := 1)) isCompact_singleton
    (singleton_subset_iff.2 (mem_ball_self one_pos))
  obtain ⟨C, hC, hb⟩ := exists_laplacian_cutoff_le h1 hη h2
  have hM : 0 ≤ M := (norm_nonneg _).trans (huM 0)
  set v := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hv : ∀ R : ℝ, 1 ≤ R → volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 4)) R⁻¹) =
      R⁻¹ ^ 4 * v := fun R hR => by
    rw [measureReal_def, Measure.addHaar_closedBall _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [v, measureReal_def]
  have hsmall : ∀ (R : ℝ) (f : EuclideanSpace ℝ (Fin 4) → ℝ) (w : EuclideanSpace ℝ (Fin 4) → ℂ),
      1 ≤ R → (∀ x, |f x| ≤ C * R ^ 2) → (∀ x ∉ closedBall 0 R⁻¹, f x = 0) →
      (∀ x, ‖w x‖ ≤ M) → ‖∫ x, f x • w x‖ ≤ C * M * v * R⁻¹ ^ 2 := by
    intro R f w hR hf hf0 hw
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf0 x hx, zero_smul]]
    refine (norm_setIntegral_le_of_norm_le_const (C := C * R ^ 2 * M) measure_closedBall_lt_top
      fun x _ => ?_).trans ?_
    · rw [norm_smul]
      exact mul_le_mul (hf x) (hw x) (norm_nonneg _) (by positivity)
    · rw [hv R hR]
      have : R * R⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      refine le_of_eq ?_
      calc _ = C * M * v * R⁻¹ ^ 2 * (R * R⁻¹) ^ 2 := by ring
        _ = _ := by rw [this]; ring
  have hint : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℝ} {w : EuclideanSpace ℝ (Fin 4) → ℂ}, IsTest f →
      AEStronglyMeasurable w volume → (∀ x, ‖w x‖ ≤ M) → Integrable fun x => f x • w x :=
    fun hf hw hwM => (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).smul_bdd M
      hw (ae_of_all _ hwM)
  have key : ∀ R : ℝ, 1 ≤ R → ‖(∫ x, Δ η x • u x) - ∫ x, η x • l x‖ ≤
      2 * (C * M * v) * R⁻¹ ^ 2 := by
    intro R hR
    set θ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => χ (R • x) • η x
    have hθ : IsTest θ := hη.smul (h1.smooth.comp (contDiff_const_smul R))
    have h7 : IsTest fun x => η x - θ x := by
      refine ⟨hη.smooth.sub hθ.smooth, hη.compact.sub hθ.compact⟩
    have hR0 : R ≠ 0 := by positivity
    have h8 : tsupport (fun x => η x - θ x) ⊆ Ω \ {0} := by
      refine subset_sdiff_singleton (subset_trans ?_ hs) fun h0 => ?_
      · refine closure_mono fun x hx => ?_
        by_contra h10
        exact hx (by simp [θ, Function.notMem_support.1 h10])
      · rw [tsupport, mem_closure_iff_nhds] at h0
        obtain ⟨x, hx, hx'⟩ := h0 ((fun x => R • x) ⁻¹' V) ((h4.preimage
          (continuous_const_smul R)).mem_nhds (by simpa using h5 rfl))
        exact hx' (by simp [θ, h6 _ hx])
    have h10 := h _ h7 h8
    have h11 : ∀ x, Δ (fun x => η x - θ x) x = Δ η x - Δ θ x := fun x => by
      exact ContDiffAt.laplacian_sub (hη.smooth.contDiffAt.of_le (by simp))
        (hθ.smooth.contDiffAt.of_le (by simp))
    simp only [h11, sub_smul] at h10
    rw [integral_sub (hint hη.laplacian hu huM) (hint hθ.laplacian hu huM),
      integral_sub (hint hη hl hlM) (hint hθ hl hlM)] at h10
    have h12 : (∫ x, Δ η x • u x) - ∫ x, η x • l x =
        (∫ x, Δ θ x • u x) - ∫ x, θ x • l x := by
      linear_combination h10
    rw [h12]
    have h13 := hsmall R (Δ θ) u hR (fun x => (hb R hR x).1)
      (fun x hx => ((hb R hR x).2.2 hx).1) huM
    have h14 := hsmall R θ l hR (fun x => (hb R hR x).2.1)
      (fun x hx => ((hb R hR x).2.2 hx).2) hlM
    refine (norm_sub_le _ _).trans ((add_le_add h13 h14).trans (le_of_eq (by ring)))
  have h9 : Tendsto (fun R : ℝ => 2 * (C * M * v) * R⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (2 * (C * M * v))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto h9
    ((eventually_ge_atTop 1).mono key)))

/-- **A bounded solution off a point is a solution across the point.** -/
theorem HasWeakLaplacianIn.of_diff_singleton {s : ℝ} {u l : EuclideanSpace ℝ (Fin 4) → ℂ}
    (h : HasWeakLaplacianIn (ball 0 s \ {0}) u l) (hu : ContinuousOn u (closedBall 0 s))
    (hl : ContinuousOn l (closedBall 0 s)) : HasWeakLaplacianIn (ball 0 s) u l := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ s).exists_bound_of_continuousOn hu
  obtain ⟨N, hN⟩ := (isCompact_closedBall _ s).exists_bound_of_continuousOn hl
  have h1 : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℂ},
      EqOn ((closedBall 0 s).indicator f) f (ball 0 s) :=
    fun {f x} hx => indicator_of_mem (ball_subset_closedBall hx) f
  have h2 : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℂ}, ContinuousOn f (closedBall 0 s) →
      AEStronglyMeasurable ((closedBall 0 s).indicator f) volume := fun hf =>
    (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2
      (hf.aestronglyMeasurable measurableSet_closedBall)
  have h3 : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℂ} {C}, (∀ x ∈ closedBall 0 s, ‖f x‖ ≤ C) →
      ∀ x, ‖(closedBall 0 s).indicator f x‖ ≤ max C 0 := fun {f C} hf x => by
    by_cases hx : x ∈ closedBall 0 s
    · rw [indicator_of_mem hx]; exact (hf x hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, norm_zero]; exact le_max_right _ _
  refine (of_diff_singleton_of_bounded (M := max (max M 0) (max N 0))
    (h.congr_on (h1.mono sdiff_subset) (h1.mono sdiff_subset)) (h2 hu) (h2 hl)
    (fun x => (h3 hM x).trans (le_max_left _ _))
    (fun x => (h3 hN x).trans (le_max_right _ _))).congr_on h1.symm h1.symm

end MolecularGround
