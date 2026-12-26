module

public import MolecularGround.Analysis.HomogeneousMoments
public import MolecularGround.Analysis.ScalarPolarMeasure

/-!
# A function in a level whose moments all vanish

A continuous homogeneous function whose integrals against all monomials with the weight `e^{-|y|}`
are zero is zero (`eq_zero_of_homogeneousMoment`), by polar coordinates and the theorem of Stone and
Weierstrass on the sphere. So a function in a level is zero if its moments decay faster than every
power (`IsInLevel.eq_zero_of_moments`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped Pointwise

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r : ℝ}

instance : IsFiniteMeasure (scalarSphereMeasure (Fin 3)) :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure R3).toSphere)

/-- The integral of a homogeneous function in polar coordinates. -/
lemma exists_integral_sphere (d : ℕ) : ∃ K : ℂ, K ≠ 0 ∧ ∀ f : R3 → ℂ,
    (∀ s > 0, ∀ y, f (s • y) = (s ^ d : ℝ) * f y) →
      laplaceIntegral f 1 = (∫ ω, f ω ∂scalarSphereMeasure (Fin 3)) * K := by
  have key : ∀ f : R3 → ℂ, (∀ s > 0, ∀ y, f (s • y) = (s ^ d : ℝ) * f y) →
      laplaceIntegral f 1 = (∫ ω, f ω ∂scalarSphereMeasure (Fin 3)) *
        ∫ t : ScalarRadius, ((Real.exp (-t) * (t : ℝ) ^ d : ℝ) : ℂ)
          ∂Measure.volumeIoiPow (Fintype.card (Fin 3) - 1) := fun f hf => by
    rw [laplaceIntegral, scalar_integral_polar (Fin 3)]
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (integral_prod_mul
      (fun ω : ScalarSphere (Fin 3) => f ω)
      fun t : ScalarRadius => ((Real.exp (-t) * (t : ℝ) ^ d : ℝ) : ℂ))
    have hω : ‖(p.1 : R3)‖ = 1 := by simp
    rw [scalarPolarPoint_smul, hf _ p.2.property, norm_smul, hω, mul_one, one_mul,
      Real.norm_of_nonneg p.2.property.le, Complex.real_smul]
    push_cast
    ring
  refine ⟨_, fun h0 => ?_, key⟩
  have h1 := key (fun y => ((‖y‖ ^ d : ℝ) : ℂ)) fun s hs y => by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]; push_cast; ring
  rw [h0, mul_zero] at h1
  have h2 := (integral_rpow_norm_mul_exp (s := d) (by
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    linarith) one_pos).2
  have h3 : laplaceIntegral (fun y => ((‖y‖ ^ d : ℝ) : ℂ)) 1 =
      ((∫ y : R3, ‖y‖ ^ (d : ℝ) * Real.exp (-(1 * ‖y‖)) : ℝ) : ℂ) := by
    rw [laplaceIntegral, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.real_smul, Real.rpow_natCast]
    push_cast
    ring
  rw [h3, h2, Complex.ofReal_eq_zero] at h1
  have h4 : 0 < volume.real (ball (0 : R3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h5 : 0 < Real.Gamma ((d : ℝ) + 3) := Real.Gamma_pos_of_pos (by positivity)
  simp at h1
  rcases h1 with h1 | h1
  · exact h4.ne' h1
  · exact h5.ne' h1

/-- The monomials on the sphere span a dense algebra. -/
lemma integral_sphere_eq_zero {g : R3 → ℂ} (hg : Continuous g)
    (h : ∀ i j k, ∫ ω : ScalarSphere (Fin 3), 𝓕.mono i j k ω * g ω ∂scalarSphereMeasure (Fin 3) = 0)
    (φ : C(ScalarSphere (Fin 3), ℂ)) : ∫ ω, φ ω * g ω ∂scalarSphereMeasure (Fin 3) = 0 := by
  have hc : ∀ v : Fin 3 → ℂ, Continuous fun ω : ScalarSphere (Fin 3) => linearForm v ω := fun v =>
    (Frame.contDiff_linearForm v).continuous.comp continuous_subtype_val
  set X : C(ScalarSphere (Fin 3), ℂ) := ⟨fun ω => 𝓕.ξ ω, hc _⟩
  set Y : C(ScalarSphere (Fin 3), ℂ) := ⟨fun ω => 𝓕.η ω, hc _⟩
  set T : C(ScalarSphere (Fin 3), ℂ) := ⟨fun ω => 𝓕.t ω, hc _⟩
  have hX' : ∀ ω, X ω = 𝓕.ξ ω := fun _ => rfl
  have hY' : ∀ ω, Y ω = 𝓕.η ω := fun _ => rfl
  have hT' : ∀ ω, T ω = 𝓕.t ω := fun _ => rfl
  set A := StarAlgebra.adjoin ℂ {X, Y, T}
  have hX : X ∈ A := StarAlgebra.subset_adjoin _ _ (by simp)
  have hT : T ∈ A := StarAlgebra.subset_adjoin _ _ (by simp)
  have hY : Y ∈ A := StarAlgebra.subset_adjoin _ _ (by simp)
  have hsep : A.SeparatesPoints := fun x y hxy => by
    by_contra hcon
    simp only [Set.mem_image, not_exists, not_and, not_not, ne_eq] at hcon
    have h1 : 𝓕.ξ x = 𝓕.ξ y := hcon X ⟨X, hX, rfl⟩
    have h2 : 𝓕.t x = 𝓕.t y := hcon T ⟨T, hT, rfl⟩
    refine hxy (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_)))
    have h3 := 𝓕.norm_sq ((x : R3) - y)
    rw [Frame.ξ, linearForm_sub, Frame.t, linearForm_sub] at h3
    rw [Frame.ξ, Frame.ξ] at h1
    rw [Frame.t, Frame.t] at h2
    rw [h1, h2, sub_self, sub_self] at h3
    simpa using h3
  have hint : ∀ ψ : C(ScalarSphere (Fin 3), ℂ),
      Integrable (fun ω => ψ ω * g ω) (scalarSphereMeasure (Fin 3)) := fun ψ =>
    (ψ.continuous.mul (hg.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∀ ψ ∈ Submonoid.closure ({X, Y, T} ∪ star {X, Y, T}),
      ∃ i j k, ∀ ω : ScalarSphere (Fin 3), ψ ω = 𝓕.mono i j k ω := fun ψ hψ => by
    have h1 : ∀ x : R3, star (𝓕.ξ x) = 𝓕.η x := fun x => by
      rw [Complex.star_def, 𝓕.ξ_eq, 𝓕.η_eq]
      simp [sub_eq_add_neg]
    have h2 : ∀ x : R3, star (𝓕.t x) = 𝓕.t x := fun x => by
      rw [Complex.star_def, 𝓕.t_eq, Complex.conj_ofReal]
    have h3 : ∀ {χ : C(ScalarSphere (Fin 3), ℂ)} {χ' : ScalarSphere (Fin 3) → ℂ}, star χ = χ' →
        ∀ ω, χ ω = star (χ' ω) := fun h ω => by
      rw [← h, ContinuousMap.star_apply, star_star]
    induction hψ using Submonoid.closure_induction with
    | mem ψ hψ =>
      rcases hψ with (rfl | rfl | rfl) | hψ
      · exact ⟨1, 0, 0, fun ω => by simp [hX', Frame.mono]⟩
      · exact ⟨0, 1, 0, fun ω => by simp [hY', Frame.mono]⟩
      · exact ⟨0, 0, 1, fun ω => by simp [hT', Frame.mono]⟩
      · rcases Set.mem_star.1 hψ with h4 | h4 | h4
        · refine ⟨0, 1, 0, fun ω => ?_⟩
          rw [h3 (congrArg _ h4) ω, hX', h1]
          simp [Frame.mono]
        · refine ⟨1, 0, 0, fun ω => ?_⟩
          rw [h3 (congrArg _ h4) ω, hY', ← h1, star_star]
          simp [Frame.mono]
        · refine ⟨0, 0, 1, fun ω => ?_⟩
          rw [h3 (congrArg _ h4) ω, hT', h2]
          simp [Frame.mono]
    | one => exact ⟨0, 0, 0, fun ω => by simp [Frame.mono]⟩
    | mul ψ ψ' _ _ h4 h5 =>
      obtain ⟨i, j, k, h4⟩ := h4
      obtain ⟨i', j', k', h5⟩ := h5
      refine ⟨i + i', j + j', k + k', fun ω => ?_⟩
      rw [ContinuousMap.mul_apply, h4, h5]
      simp only [Frame.mono]
      ring
  have hA : ∀ ψ ∈ A, ∫ ω, ψ ω * g ω ∂scalarSphereMeasure (Fin 3) = 0 := fun ψ hψ => by
    have h1 : ψ ∈ Submodule.span ℂ
        (Submonoid.closure ({X, Y, T} ∪ star {X, Y, T}) : Set C(ScalarSphere (Fin 3), ℂ)) := by
      rw [← Algebra.adjoin_eq_span]
      exact hψ
    clear hψ
    induction h1 using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨i, j, k, h2⟩ := hmono ψ hψ
      simp only [h2, h]
    | zero => simp
    | add ψ ψ' _ _ h2 h3 =>
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hint ψ) (hint ψ'), h2, h3, add_zero]
    | smul a ψ _ h2 =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, h2, mul_zero]
  have hφ : φ ∈ closure (A : Set C(ScalarSphere (Fin 3), ℂ)) := by
    have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
    rw [← StarSubalgebra.topologicalClosure_coe, this]
    trivial
  set I := ∫ ω : ScalarSphere (Fin 3), ‖g ω‖ ∂scalarSphereMeasure (Fin 3)
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨ψ, hψ, h1⟩ := Metric.mem_closure_iff.1 hφ (ε / (I + 1)) (by positivity)
  rw [← sub_zero (∫ ω, φ ω * g ω ∂scalarSphereMeasure (Fin 3)), ← hA ψ hψ,
    ← integral_sub (hint φ) (hint ψ), zero_add]
  have h2 : ∀ ω, ‖φ ω * g ω - ψ ω * g ω‖ ≤ ε / (I + 1) * ‖g ω‖ := fun ω => by
    rw [← sub_mul, norm_mul, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((ContinuousMap.dist_apply_le_dist ω).trans h1.le)
      (norm_nonneg _)
  refine (norm_integral_le_of_norm_le ((hg.comp continuous_subtype_val).norm.const_mul _
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ h2)).trans ?_
  rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

/-- **A homogeneous function is fixed by its integrals against the monomials.** -/
theorem eq_zero_of_homogeneousMoment {g : R3 → ℂ} {n : ℕ} (hg : Continuous g)
    (hs : ∀ (s : ℝ) y, 0 ≤ s → g (s • y) = s ^ n * g y)
    (h : ∀ i j k, homogeneousMoment 𝓕 g i j k 1 = 0) : g = 0 := by
  have h1 : ∀ i j k, ∫ ω : ScalarSphere (Fin 3), 𝓕.mono i j k ω * g ω
      ∂scalarSphereMeasure (Fin 3) = 0 := fun i j k => by
    obtain ⟨K, hK, h2⟩ := exists_integral_sphere (i + j + k + n)
    have h3 := h2 (fun y => 𝓕.mono i j k y * g y) fun s hs' y => by
      rw [mono_smul, hs s y hs'.le]; push_cast; ring
    have h4 : homogeneousMoment 𝓕 g i j k 1 =
        laplaceIntegral (fun y => 𝓕.mono i j k y * g y) 1 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_norm_pos] with y hy
      rw [pow_one, mul_inv_cancel₀ hy.ne', Complex.ofReal_one, one_mul (𝓕.mono i j k y)]
    rw [← h4, h] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_right hK
  obtain ⟨K, -, h2⟩ := exists_integral_sphere (n + n)
  have h3 := h2 (fun y => star (g y) * g y) fun s hs' y => by
    rw [hs s y hs'.le, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have h7 : ∫ ω : ScalarSphere (Fin 3), star (g ω) * g ω ∂scalarSphereMeasure (Fin 3) = 0 :=
    integral_sphere_eq_zero hg h1 ⟨fun ω => star (g ω), (hg.comp continuous_subtype_val).star⟩
  rw [h7, zero_mul] at h3
  obtain ⟨B, hB, h4⟩ := exists_le_of_homogeneous hg hs
  have h5 : laplaceIntegral (fun y => star (g y) * g y) 1 =
      ((∫ y, Real.exp (-(1 * ‖y‖)) * ‖g y‖ ^ 2 : ℝ) : ℂ) := by
    rw [laplaceIntegral, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.star_def, Complex.conj_mul', Complex.real_smul]
    push_cast
    rfl
  have h6 : Integrable fun y => Real.exp (-(1 * ‖y‖)) * ‖g y‖ ^ 2 := by
    refine ((integral_rpow_norm_mul_exp (s := (2 * n : ℕ)) (by
      have : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
      linarith) one_pos).1.const_mul (B ^ 2)).mono'
      (by fun_prop : Continuous fun y => Real.exp (-(1 * ‖y‖)) * ‖g y‖ ^ 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast]
    calc _ ≤ Real.exp (-(1 * ‖y‖)) * (B * ‖y‖ ^ n) ^ 2 := by gcongr; exact h4 y
      _ = _ := by ring
  rw [h5, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun y => by positivity) h6] at h3
  refine hg.ae_eq_iff_eq volume continuous_zero |>.1 ?_
  filter_upwards [h3] with y hy
  simpa [(Real.exp_pos _).ne'] using hy

/-- **The expansion of the moments of a function in a level.** -/
theorem IsInLevel.exists_moment_series {mol : Molecule} {b : ℝ} {u : R3 → ℂ}
    (hu : IsInLevel mol b u) (hr : 0 < r) (i j k q : ℕ) : ∃ c : ℕ → ℂ, ∀ M, ∃ B, ∀ κ : ℝ, 1 ≤ κ →
      ‖moment 𝓕 r u i j k q κ - ∑ n ∈ Finset.range M,
        c n * (κ⁻¹ : ℝ) ^ (i + j + k + q + 2 + n)‖ ≤ B * κ⁻¹ ^ (i + j + k + q + 2 + M) := by
  obtain ⟨g, hg, hs, h1, -⟩ := hu.exists_homogeneous_expansion
  exact ⟨_, fun M =>
    MolecularGround.exists_moment_series hr hu.continuous hg hs M (h1 r M) i j k q⟩

/-- **A function in a level whose moments decay faster than every power is zero.** -/
theorem IsInLevel.eq_zero_of_moments {mol : Molecule} {b : ℝ} {u : R3 → ℂ} (hr : 0 < r)
    (hu : IsInLevel mol b u) (h : ∀ i j k (E : ℕ),
      Tendsto (fun κ : ℝ => (κ : ℂ) ^ E * moment 𝓕 r u i j k 1 κ) atTop (𝓝 0)) : u = 0 := by
  obtain ⟨g, hg, hs, h1, h2⟩ := hu.exists_homogeneous_expansion
  refine h2 fun n => eq_zero_of_homogeneousMoment (𝓕 := 𝓕) (hg n) (hs n) fun i j k => ?_
  have h3 := fun M => MolecularGround.exists_moment_series (𝓕 := 𝓕) hr hu.continuous
    hg hs M (h1 r M) i j k 1
  induction n using Nat.strong_induction_on with
  | _ n ih => exact tendsto_nhds_unique (tendsto_of_series h3 ih) (h i j k _)

end MolecularGround
