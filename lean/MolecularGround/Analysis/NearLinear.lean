module

public import MolecularGround.Analysis.Moments

/-!
# Solutions near a nucleus form a linear space

The equation `h u = F` near the origin and the moments of `u` are linear in `u` and `F`, and they
only see the values in the ball of radius `r`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z B : ℝ} {V : R3 → ℝ} {u u' F F' : R3 → ℂ}

lemma SolvesNear.congr (h : SolvesNear Z V r u F) (hu : ∀ᵐ y, ‖y‖ ≤ r → u y = u' y)
    (hF : ∀ᵐ y, ‖y‖ ≤ r → F y = F' y) : SolvesNear Z V r u' F' := fun η hη h0 => by
  refine (integral_congr_ae ?_).trans ((h η hη h0).trans (integral_congr_ae ?_))
  · filter_upwards [hu] with y hy
    rcases lt_or_ge r ‖y‖ with h1 | h1
    · rw [laplacian_eq_zero_of_notMem h0 h1, h0 y h1.le]; simp
    · rw [hy h1]
  · filter_upwards [hF] with y hy
    rcases lt_or_ge r ‖y‖ with h1 | h1
    · rw [h0 y h1.le]; simp
    · rw [hy h1]

lemma SolvesNear.add_smul (hr : 0 < r) (hV : Measurable V) (hVb : ∀ y, |V y| ≤ B)
    (h : SolvesNear Z V r u F) (h' : SolvesNear Z V r u' F') (hu : MemLp u 2 volume)
    (hu' : MemLp u' 2 volume) (hF : IntegrableOn F (Metric.closedBall 0 r) volume)
    (hF' : IntegrableOn F' (Metric.closedBall 0 r) volume) (c : ℂ) :
    SolvesNear Z V r (fun y => u y + c * u' y) fun y => F y + c * F' y := fun η hη h0 => by
  have hw : MemLp (fun y => -(1 / 2) * Δ η y - (Z / ‖y‖ + V y) * η y) 2 volume := by
    have hφ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ η) := Complex.ofRealCLM.contDiff.comp hη.smooth
    obtain ⟨⟨C, h1⟩, h2⟩ := exists_nuclearOperator_le (Z := Z) hr (fun y _ => hVb y) hφ
      fun y hy => by simp [h0 y hy]
    refine (Complex.reCLM.comp_memLp' (memLp_of_le_inv
      (aestronglyMeasurable_nuclearOperator hV hφ) h1 h2)).ae_eq (ae_of_all _ fun y => ?_)
    rw [Function.comp_apply, nuclearOperator,
      (hη.smooth.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left]
    simp
  have key : ∀ {w : R3 → ℝ} {f g : R3 → ℂ}, Integrable (fun y => w y • f y) →
      Integrable (fun y => w y • g y) →
      ∫ y, w y • (f y + c * g y) = (∫ y, w y • f y) + c * ∫ y, w y • g y :=
    fun {w f g} hf hg => by
      rw [← integral_const_mul, ← integral_add hf (hg.const_mul c)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Complex.real_smul]
      ring
  obtain ⟨C, hC⟩ := hη.smooth.continuous.bounded_above_of_compact_support hη.compact
  have hball : ∀ {F : R3 → ℂ}, IntegrableOn F (Metric.closedBall 0 r) volume →
      Integrable fun y => η y • F y := fun {F} hF => by
    simpa only [Complex.real_smul] using integrable_mul_of_ball (b := fun y => (η y : ℂ)) (C := C)
      (Complex.continuous_ofReal.comp hη.smooth.continuous).aestronglyMeasurable
      (fun y => by simpa using hC y) (fun y hy => by simp [h0 y hy.le]) hF
  rw [key (L2Limit.integrable_smul hw hu) (L2Limit.integrable_smul hw hu'),
    key (hball hF) (hball hF'), h η hη h0, h' η hη h0]

lemma solvesNear_zero : SolvesNear Z V r (fun _ => 0) fun _ => 0 := fun η _ _ => by simp

lemma SolvesNear.const_mul (hr : 0 < r) (hV : Measurable V) (hVb : ∀ y, |V y| ≤ B)
    (h : SolvesNear Z V r u F) (hu : MemLp u 2 volume) (hF : MemLp F 2 volume) (c : ℂ) :
    SolvesNear Z V r (fun y => c * u y) fun y => c * F y := by
  simpa using SolvesNear.add_smul hr hV hVb solvesNear_zero h MemLp.zero' hu
    (integrableOn_ball MemLp.zero') (integrableOn_ball hF) c

lemma SolvesNear.sum {ι : Type*} (s : Finset ι) (hr : 0 < r) (hV : Measurable V)
    (hVb : ∀ y, |V y| ≤ B) {u F : ι → R3 → ℂ} (h : ∀ i, SolvesNear Z V r (u i) (F i))
    (hu : ∀ i, MemLp (u i) 2 volume) (hF : ∀ i, MemLp (F i) 2 volume) (c : ι → ℂ) :
    SolvesNear Z V r (fun y => ∑ i ∈ s, c i * u i y) fun y => ∑ i ∈ s, c i * F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using solvesNear_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_comm (c i * _)]
    exact ih.add_smul hr hV hVb (h i) (memLp_finsetSum _ fun j _ => (hu j).const_mul _) (hu i)
      (integrableOn_ball (memLp_finsetSum _ fun j _ => (hF j).const_mul _))
      (integrableOn_ball (hF i)) (c i)

lemma moment_congr (hr : 0 < r) (hu : ∀ᵐ y, ‖y‖ ≤ r → u y = u' y) (i j k q : ℕ) :
    moment 𝓕 r u i j k q = moment 𝓕 r u' i j k q := by
  funext κ
  refine integral_congr_ae ?_
  filter_upwards [hu] with y hy
  rcases lt_or_ge r ‖y‖ with h1 | h1
  · rw [(hasSimplePole_momentKernel hr i j k q).zero y h1]; simp
  · rw [hy h1]

lemma moment_add_mul (hr : 0 < r) (hu : MemLp u 2 volume) (hu' : MemLp u' 2 volume) (c : ℂ)
    (i j k q : ℕ) (κ : ℝ) : moment 𝓕 r (fun y => u y + c * u' y) i j k q κ =
      moment 𝓕 r u i j k q κ + c * moment 𝓕 r u' i j k q κ := by
  have h := hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k q
  rw [moment, moment, moment, laplaceIntegral, laplaceIntegral, laplaceIntegral,
    ← integral_const_mul, ← integral_add (h.integrable_exp hu κ)
      ((h.integrable_exp hu' κ).const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

lemma moment_const_mul (c : ℂ) (i j k q : ℕ) (κ : ℝ) :
    moment 𝓕 r (fun y => c * u y) i j k q κ = c * moment 𝓕 r u i j k q κ := by
  rw [moment, moment, laplaceIntegral, laplaceIntegral, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

/-- With one more factor `|y|` it is enough that the functions are integrable near the origin. -/
lemma moment_succ_add_mul (hr : 0 < r) (hF : IntegrableOn F (Metric.closedBall 0 r) volume)
    (hF' : IntegrableOn F' (Metric.closedBall 0 r) volume) (c : ℂ) (i j k q : ℕ) (κ : ℝ) :
    moment 𝓕 r (fun y => F y + c * F' y) i j k (q + 1) κ =
      moment 𝓕 r F i j k (q + 1) κ + c * moment 𝓕 r F' i j k (q + 1) κ := by
  have h0 := (hasSimplePole_momentKernel (𝓕 := 𝓕) hr i j k (q + 1)).zero
  have h1 := fun {F : R3 → ℂ} (hF : IntegrableOn F (Metric.closedBall 0 r) volume) =>
    integrable_exp_smul (r := r) (integrable_moment_succ (𝓕 := 𝓕) hr hF i j k q)
      (fun y hy => by rw [h0 y hy, zero_mul]) κ
  rw [moment, moment, moment, laplaceIntegral, laplaceIntegral, laplaceIntegral,
    ← integral_const_mul, ← integral_add (h1 hF) ((h1 hF').const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Complex.real_smul]
  ring

end MolecularGround
