module

public import MolecularGround.Analysis.CoerciveProblem
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Topology

/-!
# Continuation in small steps

A family `W s` in a Hilbert space is known for small real `s`. It solves a coercive problem on each
of finitely many subspaces, with a second small parameter `t`, and a partition of the identity puts
the parts together. The operators are holomorphic in both parameters. Then `W` continues to a
holomorphic family in a neighborhood of a whole segment (`IsContinuationProblem.exists_family`). The
size of a step in `t` is fixed, so finitely many steps are enough.
-/

open InnerProductSpace Metric Set Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- Two holomorphic functions on a convex set that agree for small real numbers agree. -/
lemma eqOn_of_eventually_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) (h0 : (0 : ℂ) ∈ U)
    {f g : ℂ → F} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU)
    hc.isPreconnected h0 ?_
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact h1.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

/-- The points closer than `ρ` to the segment from `0` to `a e`. -/
def stadium (ρ : ℝ) (e : ℂ) (a : ℝ) : Set ℂ := thickening ρ (segment ℝ 0 (a • e))

lemma isOpen_stadium {ρ a : ℝ} {e : ℂ} : IsOpen (stadium ρ e a) := isOpen_thickening

lemma convex_stadium {ρ a : ℝ} {e : ℂ} : Convex ℝ (stadium ρ e a) :=
  (convex_segment _ _).thickening ρ

lemma mem_stadium {ρ a s : ℝ} {e z : ℂ} (hs : 0 ≤ s) (hsa : s ≤ a) (hz : ‖z - s • e‖ < ρ) :
    z ∈ stadium ρ e a := by
  refine mem_thickening_iff.2 ⟨s • e, ?_, by rwa [dist_eq_norm]⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_smul]
    exact left_mem_segment ℝ _ _
  · have ha := hs.trans_le hsa
    refine ⟨1 - s / a, s / a, sub_nonneg.2 ((div_le_one ha).2 hsa), by positivity, by ring, ?_⟩
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ha.ne']

lemma exists_of_mem_stadium {ρ a : ℝ} {e z : ℂ} (ha : 0 ≤ a) (hz : z ∈ stadium ρ e a) :
    ∃ s, 0 ≤ s ∧ s ≤ a ∧ ‖z - s • e‖ < ρ := by
  obtain ⟨y, ⟨b, c, hb, hc, hbc, rfl⟩, hy⟩ := mem_thickening_iff.1 hz
  refine ⟨c * a, by positivity, by nlinarith, ?_⟩
  rwa [dist_eq_norm, smul_zero, zero_add, smul_smul] at hy

variable {H μ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype μ]

/-- The data of a continuation. `W s` is in `𝒥` for small real `s`. For small real `s` and `t` the
problem of `M m s t` on `W s + 𝒦 m` has a solution that is `W (s + t)` as far as `Θ m` sees. -/
structure IsContinuationProblem (𝒥 : Submodule ℂ H) (𝒦 : μ → Submodule ℂ H) (ω : ℂ) (O : Set ℂ)
    (r : ℝ) (M : μ → ℂ → ℂ → H →L[ℂ] H) (Θ : μ → H →L[ℂ] H) (W : ℝ → H) : Prop where
  isClosed : ∀ m, IsClosed (𝒦 m : Set H)
  le : ∀ m, 𝒦 m ≤ 𝒥
  coercive : ∀ m, ∀ z ∈ O, ∀ ζ ∈ ball (0 : ℂ) r, IsCoerciveOn (𝒦 m) ω (M m z ζ)
  differentiable_left : ∀ m, ∀ ζ ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun z => M m z ζ) O
  differentiable_right : ∀ m, ∀ z ∈ O, DifferentiableOn ℂ (M m z) (ball 0 r)
  partition : ∀ v ∈ 𝒥, ∑ m, Θ m v = v
  mapsTo : ∀ m, ∀ v ∈ 𝒥, Θ m v ∈ 𝒥
  real : ∃ ε > 0, ∀ s : ℝ, |s| < ε → W s ∈ 𝒥 ∧ ∀ t : ℝ, |t| < ε → ∀ m, ∃ w, w - W s ∈ 𝒦 m ∧
    (∀ φ ∈ 𝒦 m, ⟪φ, M m s t w⟫_ℂ = 0) ∧ Θ m w = Θ m (W (s + t))

namespace IsContinuationProblem

variable {𝒥 : Submodule ℂ H} {𝒦 : μ → Submodule ℂ H} {ω : ℂ} {O : Set ℂ} {r : ℝ}
  {M : μ → ℂ → ℂ → H →L[ℂ] H} {Θ : μ → H →L[ℂ] H} {W : ℝ → H}

/-- `u` continues `W` to the set `U`. -/
structure IsFamilyOn (𝒥 : Submodule ℂ H) (W : ℝ → H) (U : Set ℂ) (u : ℂ → H) : Prop where
  differentiableOn : DifferentiableOn ℂ u U
  mem : ∀ z ∈ U, u z ∈ 𝒥
  real : ∀ᶠ s : ℝ in 𝓝 0, u s = W s

/-- **The local solutions are the family.** -/
lemma theta_solution_eq (h : IsContinuationProblem 𝒥 𝒦 ω O r M Θ W) (hO : IsOpen O)
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hU0 : (0 : ℂ) ∈ U) (hUO : U ⊆ O)
    {u : ℂ → H} (hu : IsFamilyOn 𝒥 W U u) (m : μ) {z ζ : ℂ} (hz : z ∈ U) (hzζ : z + ζ ∈ U)
    (hζ : ζ ∈ ball (0 : ℂ) r) [CompleteSpace (𝒦 m)] :
    Θ m (coerciveSolution (𝒦 m) (M m z ζ) (u z)) = Θ m (u (z + ζ)) := by
  obtain ⟨ε, hε, hreal⟩ := h.real
  -- Both parameters are real.
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ ball (0 : ℂ) r ∧ (t : ℂ) ∈ U ∧ ∀ z ∈ U, z + t ∈ U →
      Θ m (coerciveSolution (𝒦 m) (M m z t) (u z)) = Θ m (u (z + t)) := by
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 hu.real
    have hcont : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, |t| < min ε (δ / 2) := by
      have := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hcont.eventually (ball_mem_nhds 0 hr), hcont.eventually (hU.mem_nhds hU0), h2]
      with t ht1 ht2 ht3
    refine ⟨ht1, ht2, fun z hz hzt => ?_⟩
    have hV : IsOpen (U ∩ (fun y => y + (t : ℂ)) ⁻¹' U) :=
      hU.inter (hU.preimage (by fun_prop))
    have hVc : Convex ℝ (U ∩ (fun y => y + (t : ℂ)) ⁻¹' U) :=
      hUc.inter (hUc.translate_preimage_left (t : ℂ))
    refine eqOn_of_eventually_real hV hVc ⟨hU0, by simpa using ht2⟩
      (f := fun z => Θ m (coerciveSolution (𝒦 m) (M m z t) (u z))) (g := fun z => Θ m (u (z + t)))
      (fun y hy => ?_) (fun y hy => ?_) ?_ ⟨hz, hzt⟩
    · have h3 := differentiableAt_coerciveSolution (M := fun z => M m z t)
        (h.coercive m y (hUO hy.1) t ht1)
        ((h.differentiable_left m t ht1).differentiableAt (hO.mem_nhds (hUO hy.1)))
        (hu.differentiableOn.differentiableAt (hU.mem_nhds hy.1))
      exact ((Θ m).differentiableAt.comp y h3).differentiableWithinAt
    · have h3 := (hu.differentiableOn.differentiableAt (hU.mem_nhds hy.2)).comp y
        ((differentiableAt_id (𝕜 := ℂ)).add_const (t : ℂ))
      exact ((Θ m).differentiableAt.comp y h3).differentiableWithinAt
    · filter_upwards [h2, hcont.eventually (hU.mem_nhds hU0)] with s hs hsU
      have hs1 : |s| < ε := hs.trans_le (min_le_left _ _)
      have ht4 : |t| < ε := ht3.trans_le (min_le_left _ _)
      obtain ⟨-, h4⟩ := hreal s hs1
      obtain ⟨w, hw1, hw2, hw3⟩ := h4 t ht4 m
      have h5 : u s = W s := hδu (by
        rw [dist_zero_right, Real.norm_eq_abs]
        linarith [hs.trans_le (min_le_right _ _)])
      have h6 : u (s + t) = W (s + t) := by
        have := hδu (y := s + t) (by
          rw [dist_zero_right, Real.norm_eq_abs]
          linarith [abs_add_le s t, hs.trans_le (min_le_right _ _),
            ht3.trans_le (min_le_right _ _)])
        rwa [Complex.ofReal_add] at this
      rw [h5, h6, ← hw3]
      exact congrArg _ (eq_coerciveSolution (h.coercive m s (hUO hsU) t ht1) hw1 hw2).symm
  -- The second parameter is complex.
  have hV : IsOpen (ball (0 : ℂ) r ∩ (fun y => z + y) ⁻¹' U) :=
    isOpen_ball.inter (hU.preimage (by fun_prop))
  have hVc : Convex ℝ (ball (0 : ℂ) r ∩ (fun y => z + y) ⁻¹' U) :=
    (convex_ball _ _).inter (hUc.translate_preimage_right z)
  refine eqOn_of_eventually_real hV hVc ⟨mem_ball_self hr, by simpa using hz⟩
    (f := fun ζ => Θ m (coerciveSolution (𝒦 m) (M m z ζ) (u z))) (g := fun ζ => Θ m (u (z + ζ)))
    (fun y hy => ?_) (fun y hy => ?_) ?_ ⟨hζ, hzζ⟩
  · have h3 := differentiableAt_coerciveSolution (h.coercive m z (hUO hz) y hy.1)
      ((h.differentiable_right m z (hUO hz)).differentiableAt (isOpen_ball.mem_nhds hy.1))
      (differentiableAt_const (u z))
    exact ((Θ m).differentiableAt.comp y h3).differentiableWithinAt
  · have h3 := (hu.differentiableOn.differentiableAt (hU.mem_nhds hy.2)).comp y
      ((differentiableAt_id (𝕜 := ℂ)).const_add z)
    exact ((Θ m).differentiableAt.comp y h3).differentiableWithinAt
  · have hcont : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => z + (t : ℂ) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h1, hcont.eventually (hU.mem_nhds hz)] with t ht htz
    exact ht.2.2 z hz htz

omit [CompleteSpace H] in
/-- **One step.** From a value `v` at `z` that is known, the parts of the local solutions add up to
a holomorphic function near `z`. -/
lemma differentiableOn_step (h : IsContinuationProblem 𝒥 𝒦 ω O r M Θ W) {z : ℂ} (hz : z ∈ O)
    {v : H} (hv : v ∈ 𝒥) [∀ m, CompleteSpace (𝒦 m)] :
    DifferentiableOn ℂ (fun ζ => ∑ m, Θ m (coerciveSolution (𝒦 m) (M m z ζ) v)) (ball 0 r) ∧
      ∀ ζ, ∑ m, Θ m (coerciveSolution (𝒦 m) (M m z ζ) v) ∈ 𝒥 := by
  refine ⟨fun ζ hζ => ?_, fun ζ => 𝒥.sum_mem fun m _ => h.mapsTo m _ ?_⟩
  · refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun m _ => ?_)
    exact (Θ m).differentiableAt.comp ζ (differentiableAt_coerciveSolution (h.coercive m z hz ζ hζ)
      ((h.differentiable_right m z hz).differentiableAt (isOpen_ball.mem_nhds hζ))
      (differentiableAt_const v))
  · have h1 := h.le m (coerciveSolution_sub_mem (𝒦 := 𝒦 m) (M m z ζ) v)
    simpa using 𝒥.add_mem h1 hv

/-- **Continuation along a segment.** -/
theorem exists_family (h : IsContinuationProblem 𝒥 𝒦 ω O r M Θ W) (hO : IsOpen O) {ρ T : ℝ}
    {e : ℂ} (hρ : 0 < ρ) (hρr : 4 * ρ ≤ r) (he : ‖e‖ = 1) (hT : 0 ≤ T) (hTO : stadium ρ e T ⊆ O) :
    ∃ u : ℂ → H, IsFamilyOn 𝒥 W (stadium ρ e T) u := by
  classical
  have hr : 0 < r := by linarith
  have : ∀ m, CompleteSpace (𝒦 m) := fun m => (h.isClosed m).completeSpace_coe
  have hsub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → stadium ρ e a ⊆ stadium ρ e b := fun ha hab z hz => by
    obtain ⟨s, hs, hsa, hz⟩ := exists_of_mem_stadium ha hz
    exact mem_stadium hs (hsa.trans hab) hz
  have h0 : ∀ {a : ℝ}, 0 ≤ a → (0 : ℂ) ∈ stadium ρ e a := fun ha =>
    mem_stadium le_rfl ha (by simpa using hρ)
  -- The start.
  have hstart : ∃ u, IsFamilyOn 𝒥 W (stadium ρ e 0) u := by
    obtain ⟨ε, hε, hreal⟩ := h.real
    have h1 := hTO (h0 hT)
    have h2 : W 0 ∈ 𝒥 := (hreal 0 (by simpa using hε)).1
    obtain ⟨h3, h4⟩ := h.differentiableOn_step h1 h2
    refine ⟨_, h3.mono fun z hz => ?_, fun z _ => h4 z, ?_⟩
    · obtain ⟨s, hs, hs0, hz⟩ := exists_of_mem_stadium le_rfl hz
      rw [le_antisymm hs0 hs, zero_smul, sub_zero] at hz
      rw [mem_ball_zero_iff]
      linarith
    · have hcont : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto 0
      have h5 : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds hε)
      filter_upwards [hcont.eventually (ball_mem_nhds 0 hr), h5] with t ht1 ht2
      have h6 : W t ∈ 𝒥 := (hreal t ht2).1
      rw [← h.partition _ h6]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨w, hw1, hw2, hw3⟩ := (hreal 0 (by simpa using hε)).2 t ht2 m
      rw [Complex.ofReal_zero] at hw2
      rw [← eq_coerciveSolution (h.coercive m 0 h1 t ht1) hw1 hw2, hw3, zero_add]
  -- One step.
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ a + r / 2 → b ≤ T →
      (∃ u, IsFamilyOn 𝒥 W (stadium ρ e a) u) → ∃ u, IsFamilyOn 𝒥 W (stadium ρ e b) u := by
    rintro a b ha hab hba hbT ⟨u, hu⟩
    have haO : stadium ρ e a ⊆ O := (hsub ha (hab.trans hbT)).trans hTO
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, z₀ = a • e := ⟨_, rfl⟩
    have hz₀a : z₀ ∈ stadium ρ e a := mem_stadium ha le_rfl (by rwa [hz₀, sub_self, norm_zero])
    obtain ⟨v, h3, h4, hagree⟩ : ∃ v : ℂ → H, DifferentiableOn ℂ v (ball 0 r) ∧ (∀ ζ, v ζ ∈ 𝒥) ∧
        ∀ z ∈ stadium ρ e a, z - z₀ ∈ ball (0 : ℂ) r → u z = v (z - z₀) := by
      obtain ⟨h3, h4⟩ := h.differentiableOn_step (haO hz₀a) (hu.mem z₀ hz₀a)
      refine ⟨_, h3, h4, fun z hz hzr => ?_⟩
      rw [← h.partition _ (hu.mem z hz)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h.theta_solution_eq hO hr isOpen_stadium convex_stadium (h0 ha) haO hu m hz₀a
        (by rwa [add_sub_cancel]) hzr, add_sub_cancel]
    refine ⟨fun z => if z ∈ stadium ρ e a then u z else v (z - z₀),
      fun z hz => ?_, fun z hz => ?_, ?_⟩
    · by_cases hza : z ∈ stadium ρ e a
      · refine DifferentiableAt.differentiableWithinAt ?_
        refine (hu.differentiableOn.differentiableAt
          (isOpen_stadium.mem_nhds hza)).congr_of_eventuallyEq
          ?_
        filter_upwards [isOpen_stadium.mem_nhds hza] with y hy
        rw [ite_eq_left hy]
      · have hzr : z - z₀ ∈ ball (0 : ℂ) r := by
          obtain ⟨s, hs, hsb, hzs⟩ := exists_of_mem_stadium (ha.trans hab) hz
          have has : a < s := not_le.1 fun hsa => hza (mem_stadium hs hsa hzs)
          rw [mem_ball_zero_iff]
          have h5 : z - z₀ = (z - s • e) + (s - a) • e := by rw [hz₀, sub_smul]; abel
          rw [h5]
          refine (norm_add_le _ _).trans_lt ?_
          rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
          linarith
        have hW : ∀ᶠ y in 𝓝 z, y - z₀ ∈ ball (0 : ℂ) r :=
          (continuous_id.sub continuous_const).continuousAt.eventually_mem
            (isOpen_ball.mem_nhds hzr)
        have h6 : DifferentiableAt ℂ (fun y => v (y - z₀)) z :=
          (h3.differentiableAt (isOpen_ball.mem_nhds hzr)).comp z
            ((differentiableAt_id (𝕜 := ℂ)).sub_const z₀)
        refine DifferentiableAt.differentiableWithinAt (h6.congr_of_eventuallyEq ?_)
        filter_upwards [hW] with y hy
        split_ifs with hya
        · exact hagree y hya hy
        · rfl
    · split_ifs with hza
      · exact hu.mem z hza
      · exact h4 _
    · have hcont : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto 0
      filter_upwards [hu.real, hcont.eventually (isOpen_stadium.mem_nhds (h0 ha))] with t ht ht0
      exact (ite_eq_left ht0).trans ht
  -- Finitely many steps.
  have hall : ∀ k : ℕ, ∃ u, IsFamilyOn 𝒥 W (stadium ρ e (min (k * (r / 2)) T)) u := by
    intro k
    induction k with
    | zero => simpa [min_eq_left hT] using hstart
    | succ k ih =>
      refine hstep _ _ (le_min (by positivity) hT) (min_le_min_right _ ?_) ?_ (min_le_right _ _) ih
      · push_cast
        nlinarith
      · rcases le_total ((k : ℝ) * (r / 2)) T with h1 | h1
        · rw [min_eq_left h1]
          refine (min_le_left _ _).trans ?_
          push_cast
          linarith
        · rw [min_eq_right h1]
          linarith [min_le_right (((k + 1 : ℕ) : ℝ) * (r / 2)) T]
  obtain ⟨k, hk⟩ := exists_nat_ge (T / (r / 2))
  have h1 := hall k
  rwa [min_eq_right ((div_le_iff₀ (by positivity)).1 hk)] at h1

end IsContinuationProblem

end MolecularGround
