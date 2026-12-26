module

public import MolecularGround.Analysis.FormDensity
public import MolecularGround.Analysis.PositiveSolutions
public import MolecularGround.Proofs.OrbitalForm

/-!
# The lowest occupied orbital has no zero

Let `φ` be an occupied orbital with the lowest energy `ε`. The form `½ ∫ |∇a|² + ∫ (v - ε) a²` is
nonnegative on bounded functions `a` in `H¹` with compact support. It tends to zero on `χ |φ|` for
cutoffs `χ` that tend to one. So `|φ|` satisfies the equation of `φ`
(`IsOrbitalSolution.abs`). The potential is bounded above on compact sets. So `|φ|` has a positive
lower bound on every ball (`IsOrbitalSolution.exists_pos_le`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal ContDiff Laplacian

public section

namespace MolecularGround

/-- `φ` in `H¹` is bounded on compact sets and solves `-½ Δφ + v φ = ε φ`, tested against bounded
functions in `H¹` with compact support. -/
structure IsOrbitalSolution (v φ : R3 → ℝ) (dφ : Fin 3 → R3 → ℝ) (ε : ℝ) : Prop where
  hasH1Gradient : HasH1Gradient φ dφ
  bounded : LocallyMemLp Set.univ φ ∞
  equation : ∀ a da, IsLocalH1 Set.univ a da → HasCompactSupport a →
    1 / 2 * (∫ x, ∑ k, da k x * dφ k x) + ∫ x, v x * (a x * φ x) = ε * ∫ x, a x * φ x

variable {v φ : R3 → ℝ} {dφ : Fin 3 → R3 → ℝ} {ε : ℝ}

lemma IsOrbitalSolution.isLocalH1 (h : IsOrbitalSolution v φ dφ ε) : IsLocalH1 Set.univ φ dφ :=
  .of_hasH1Gradient h.hasH1Gradient h.bounded

variable {a b : R3 → ℝ} {da db : Fin 3 → R3 → ℝ}

/-- **The form of a solution times a test function** `ζ` is small if `∇ζ` is small. -/
lemma IsOrbitalSolution.form_smul_mem_Icc (h : IsOrbitalSolution v φ dφ ε)
    (hv : LocallyIntegrable v volume) {ζ : R3 → ℝ} (hζ : IsTest ζ) {c : ℝ}
    (hc : ∀ i x, |partialDeriv i ζ x| ≤ c) :
    ∫ x, formDensity v ε (fun x => ζ x * φ x) (fun i x => ζ x * dφ i x + partialDeriv i ζ x * φ x)
      (fun x => ζ x * φ x) (fun i x => ζ x * dφ i x + partialDeriv i ζ x * φ x) x ∈
      Set.Icc 0 (3 / 2 * c ^ 2 * ∫ x, φ x ^ 2) := by
  have hL : IsLocalH1 Set.univ ζ _ := .of_contDiff hζ.smooth
  have h1 := hL.mul isOpen_univ h.isLocalH1
  have h2 := hL.mul isOpen_univ h1
  obtain ⟨i1, e1⟩ := integral_formDensity hv ε h2 hζ.compact.mul_right h.isLocalH1
  rw [h.equation _ _ h2 hζ.compact.mul_right, sub_self] at e1
  have i2 := (integral_formDensity hv ε h1 hζ.compact.mul_right h1).1
  have i3 : Integrable fun x => φ x ^ 2 := by
    simpa using h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have h3 : ∀ i x, partialDeriv i ζ x ^ 2 * φ x ^ 2 ≤ c ^ 2 * φ x ^ 2 := fun i x =>
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hc i x)).1 (abs_le.1 (hc i x)).2)
      (sq_nonneg _)
  constructor
  · rw [← e1]
    refine integral_mono i1 i2 fun x => ?_
    simp only [formDensity, Fin.sum_univ_three]
    nlinarith [mul_nonneg (sq_nonneg (partialDeriv 0 ζ x)) (sq_nonneg (φ x)),
      mul_nonneg (sq_nonneg (partialDeriv 1 ζ x)) (sq_nonneg (φ x)),
      mul_nonneg (sq_nonneg (partialDeriv 2 ζ x)) (sq_nonneg (φ x))]
  · refine (integral_mono i2 (i1.add (i3.const_mul (3 / 2 * c ^ 2))) fun x => ?_).trans_eq (by
      simp only [Pi.add_apply]
      rw [integral_add i1 (i3.const_mul _), e1, zero_add, integral_const_mul])
    simp only [formDensity, Pi.add_apply, Fin.sum_univ_three]
    nlinarith [h3 0 x, h3 1 x, h3 2 x]

/-- **The length of an orbital with the lowest energy** solves the same equation. -/
theorem IsOrbitalSolution.abs (h : IsOrbitalSolution v φ dφ ε) (hv : LocallyIntegrable v volume)
    (hpos : ∀ a da, IsLocalH1 Set.univ a da → HasCompactSupport a →
      ε * ∫ x, a x ^ 2 ≤ 1 / 2 * (∫ x, ∑ k, da k x ^ 2) + ∫ x, v x * a x ^ 2) :
    IsOrbitalSolution v (fun x => ‖φ x‖) (fun k x => ‖φ x‖⁻¹ * ⟪φ x, dφ k x⟫_ℝ) ε := by
  set g : R3 → ℝ := fun x => ‖φ x‖ with hg
  set dg : Fin 3 → R3 → ℝ := fun k x => ‖φ x‖⁻¹ * ⟪φ x, dφ k x⟫_ℝ with hdg
  have hg1 : HasH1Gradient g dg := h.hasH1Gradient.norm
  have hgb : LocallyMemLp Set.univ g ∞ := h.bounded.norm
  have hgL : IsLocalH1 Set.univ g dg := .of_hasH1Gradient hg1 hgb
  have hφL := h.isLocalH1
  refine ⟨hg1, hgb, fun a da ha hc => ?_⟩
  obtain ⟨χ, C, hC, hχ, hχ1, hχe, hχd, -⟩ := exists_cutoff (Fin 3)
  have hχL := fun k => IsLocalH1.of_contDiff (Ω := Set.univ) (hχ k).smooth
  have hz : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  -- the form on the functions `χ |φ|`
  have hA := fun k => (hχL k).mul isOpen_univ hgL
  have hAc : ∀ k, HasCompactSupport fun x => χ k x * g x := fun k => (hχ k).compact.mul_right
  have e1 : ∀ k x, g x * dg k x = φ x * dφ k x := fun k x => by
    by_cases hx : φ x = 0
    · simp [hg, hdg, hx]
    · simp only [hg, hdg, Real.inner_apply]
      rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hx)]
  have e2 : ∀ k x, dg k x ^ 2 ≤ dφ k x ^ 2 := fun k x => sq_le_sq.2 (by
    simp only [hdg, abs_mul, abs_inv, abs_norm, Real.inner_apply]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _) le_rfl)
  have e3 : ∀ x, g x ^ 2 = φ x ^ 2 := fun x => by simp only [hg, Real.norm_eq_abs, sq_abs]
  let δ : ℕ → ℝ := fun k => 3 / 2 * (C / (k + 1)) ^ 2 * ∫ x, φ x ^ 2
  have q0 : ∀ k, ∫ x, formDensity v ε (fun x => χ k x * g x)
      (fun i x => χ k x * dg i x + partialDeriv i (χ k) x * g x) (fun x => χ k x * g x)
      (fun i x => χ k x * dg i x + partialDeriv i (χ k) x * g x) x ≤ δ k := fun k => by
    refine le_trans (integral_mono (integral_formDensity hv ε (hA k) (hAc k) (hA k)).1
      (integral_formDensity hv ε ((hχL k).mul isOpen_univ hφL) (hχ k).compact.mul_right
        ((hχL k).mul isOpen_univ hφL)).1 fun x => ?_) (h.form_smul_mem_Icc hv (hχ k) (hχd k)).2
    have t1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      show (χ k x * dg i x + partialDeriv i (χ k) x * g x) ^ 2 ≤
        (χ k x * dφ i x + partialDeriv i (χ k) x * φ x) ^ 2 by
        nlinarith [mul_le_mul_of_nonneg_left (e2 i x) (sq_nonneg (χ k x)),
          congrArg (χ k x * partialDeriv i (χ k) x * ·) (e1 i x),
          congrArg (partialDeriv i (χ k) x ^ 2 * ·) (e3 x)]
    simp only [formDensity, ← sq, mul_pow, e3] at t1 ⊢
    linarith
  -- the mixed terms
  obtain ⟨b1, b2⟩ := integral_formDensity hv ε ha hc hgL
  obtain ⟨c1, -⟩ := integral_formDensity hv ε ha hc ha
  set Q := ∫ x, formDensity v ε a da a da x
  have d1 := fun k => integral_formDensity hv ε ha hc (hA k)
  have key : ∀ k (s : ℝ), 0 ≤ δ k + 2 * s * (∫ x, formDensity v ε a da (fun x => χ k x * g x)
      (fun i x => χ k x * dg i x + partialDeriv i (χ k) x * g x) x) + s ^ 2 * Q := fun k s => by
    have n1 := (hA k).add (ha.const_smul s)
    have n2 : HasCompactSupport fun x => χ k x * g x + s • a x :=
      (hAc k).add (hc.smul_left (f := fun _ => s))
    obtain ⟨n3, n4⟩ := integral_formDensity hv ε n1 n2 n1
    have n5 := hpos _ _ n1 n2
    simp only [← sq] at n4
    have n6 := integral_formDensity_add hv ε (hA k) (hAc k) ha hc s
    have n7 := q0 k
    linarith
  -- the limit
  have l1 : Tendsto (fun k => ∫ x, formDensity v ε a da (fun x => χ k x * g x)
      (fun i x => χ k x * dg i x + partialDeriv i (χ k) x * g x) x) atTop
      (𝓝 (∫ x, formDensity v ε a da g dg x)) := by
    have i1 : ∀ i, Integrable fun x => |da i x * g x| := fun i =>
      ((ha.hasH1Gradient hc).memLp_gradient i |>.integrable_mul hg1.memLp).abs
    have i2 : Integrable fun x => |formDensity v ε a da g dg x| +
        1 / 2 * (C * ∑ i, |da i x * g x|) :=
      b1.abs.add (((integrable_finsetSum _ fun i _ => i1 i).const_mul C).const_mul (1 / 2))
    have t0 : ∀ k x, formDensity v ε a da (fun x => χ k x * g x)
        (fun i x => χ k x * dg i x + partialDeriv i (χ k) x * g x) x =
        χ k x * formDensity v ε a da g dg x +
          1 / 2 * ∑ i, partialDeriv i (χ k) x * (da i x * g x) := fun k x => by
      simp only [formDensity, Fin.sum_univ_three]
      ring
    have hd : ∀ i x, Tendsto (fun k => partialDeriv i (χ k) x) atTop (𝓝 0) := fun i x =>
      squeeze_zero_norm (fun k => hχd k i x) hz
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (d1 k).1.aestronglyMeasurable) i2 (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [t0]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x)
      · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
          (by norm_num)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hχd k i x).trans (div_le_self hC
          (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))) (abs_nonneg _)
    · simp only [t0]
      have h1 : Tendsto (fun k => χ k x) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((hχe x).mono fun k hk => hk.symm)
      have h2 := (h1.mul_const (formDensity v ε a da g dg x)).add
        ((tendsto_finsetSum Finset.univ fun i _ => (hd i x).mul_const (da i x * g x)).const_mul
          (1 / 2))
      simpa only [one_mul, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] using h2
  have l2 : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ((hz.pow 2).const_mul (3 / 2)).mul_const (∫ x, φ x ^ 2)
  have l3 : ∀ s : ℝ, 0 ≤ 2 * s * (∫ x, formDensity v ε a da g dg x) + s ^ 2 * Q := fun s => by
    have := (l2.add (l1.const_mul (2 * s))).add_const (s ^ 2 * Q)
    rw [zero_add] at this
    exact ge_of_tendsto' this fun k => key k s
  have l4 : ∫ x, formDensity v ε a da g dg x = 0 := by
    set B := ∫ x, formDensity v ε a da g dg x
    by_contra hB
    have h1 := l3 (-B / (|Q| + 1))
    have h2 : 0 < |Q| + 1 := by positivity
    have h3 : 2 * (-B / (|Q| + 1)) * B + (-B / (|Q| + 1)) ^ 2 * Q =
        B ^ 2 * (Q - 2 * (|Q| + 1)) / (|Q| + 1) ^ 2 := by
      field_simp
      ring
    rw [h3] at h1
    have h4 : B ^ 2 * (Q - 2 * (|Q| + 1)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith [le_abs_self Q, abs_nonneg Q])
    exact absurd h1 (not_le.2 (div_neg_of_neg_of_pos h4 (by positivity)))
  rw [l4] at b2
  linarith

/-- A solution with a positive sign has a positive lower bound on every ball. -/
theorem IsOrbitalSolution.exists_pos_le (h : IsOrbitalSolution v φ dφ ε)
    (hv : LocallyIntegrable v volume)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C) (h0 : ∀ᵐ x, 0 ≤ φ x)
    (hne : ¬ φ =ᵐ[volume] 0) (R : ℝ) : ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ φ x := by
  have hφ := h.hasH1Gradient.memLp.locallyIntegrable one_le_two
  refine exists_pos_le_of_supersolution hφ h0 hne (fun R => ?_) R
  obtain ⟨C, hC⟩ := hvb (closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨2 * (C - ε), fun η hη hη0 hηs => ?_⟩
  have hηL : IsLocalH1 Set.univ η fun i => partialDeriv i η := .of_contDiff hη.smooth
  have hm := hηL.mul isOpen_univ h.isLocalH1
  have h1 := h.equation η _ hηL hη.compact
  have i1 : Integrable fun x => v x * (η x * φ x) :=
    integrable_mul_of_bounded hv (hm.memLp_top hη.compact.mul_right) hη.compact.mul_right
  have i2 : Integrable fun x => η x * φ x := hη.integrable_mul hφ
  have h2 : ∫ x, v x * (η x * φ x) ≤ C * ∫ x, η x * φ x := by
    rw [← integral_const_mul]
    refine integral_mono_ae i1 (i2.const_mul C) ?_
    filter_upwards [hC, h0] with x h3 h4
    by_cases hx : x ∈ tsupport η
    · exact mul_le_mul_of_nonneg_right (h3 (ball_subset_closedBall (hηs hx)))
        (mul_nonneg (hη0 x) h4)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h3 : ∫ x, Δ η x * φ x = -∫ x, ∑ k, partialDeriv k η x * dφ k x := by
    have i3 : ∀ k, Integrable fun x => partialDeriv k (partialDeriv k η) x * φ x := fun k =>
      ((hη.partialDeriv k).partialDeriv k).integrable_mul hφ
    have i4 : ∀ k, Integrable fun x => partialDeriv k η x * dφ k x := fun k =>
      (hη.partialDeriv k).integrable_mul
        ((h.hasH1Gradient.memLp_gradient k).locallyIntegrable one_le_two)
    simp only [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_mul]
    rw [integral_finsetSum _ fun k _ => i3 k, integral_finsetSum _ fun k _ => i4 k,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => h.hasH1Gradient.weak _ (hη.partialDeriv k) k
  rw [h3]
  linarith

namespace SolvesOrbitalEquations

variable {N : ℕ} {ρ : R3 → ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ}
  {ε : ℕ → ℝ} {μ : ℝ}

/-- The occupied orbitals are solutions. -/
lemma isOrbitalSolution (h : SolvesOrbitalEquations ρ v γ g F ε μ) (hρ : Continuous ρ) {i : ℕ}
    (hi : γ.occupation i ≠ 0) : IsOrbitalSolution v (γ.orbital i) (g i) (ε i) :=
  ⟨h.gradient i hi, h.density.locallyMemLp_orbital hρ hi, fun a da ha hc =>
    h.equation i hi a da (ha.memLp_top hc) hc (ha.hasH1Gradient hc)⟩

/-- Some occupied orbital has the lowest energy. -/
lemma exists_lowest (h : SolvesOrbitalEquations ρ v γ g F ε μ) (h1N : 1 ≤ N) :
    ∃ i, γ.occupation i ≠ 0 ∧ ε i ≤ μ ∧ ∀ j ∈ F, ε i ≤ ε j := by
  by_cases hF : F.Nonempty
  · obtain ⟨i, hi, hi'⟩ := F.exists_min_image ε hF
    have h0 : γ.occupation i ≠ 0 := by rw [(h.mem_iff i).1 hi]; norm_num
    exact ⟨i, h0, (h.energy_le i h0).1, hi'⟩
  · obtain ⟨j, hj⟩ : ∃ j, γ.occupation j ≠ 0 := by
      by_contra! h0
      have := γ.trace.unique (hasSum_zero.congr_fun h0)
      simp at this
      omega
    exact ⟨j, hj, (h.energy_le j hj).1, fun i hi => (hF ⟨i, hi⟩).elim⟩

/-- Bessel's inequality for occupied orbitals. -/
lemma sum_sq_integral_le (h : SolvesOrbitalEquations ρ v γ g F ε μ) {a : R3 → ℝ}
    (ha : MemLp a 2 volume) : ∑ i ∈ F, (∫ x, a x * γ.orbital i x) ^ 2 ≤ ∫ x, a x ^ 2 := by
  have h0 : ∀ i : F, γ.occupation i ≠ 0 := fun i => by rw [(h.mem_iff i).1 i.2]; norm_num
  have ho : Orthonormal ℝ fun i : F => (γ.memLp i (h0 i)).toLp (γ.orbital i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_integral_of_ae (γ.memLp i (h0 i)).coeFn_toLp (γ.memLp j (h0 j)).coeFn_toLp,
      γ.orthonormal i j (h0 i) (h0 j)]
    simp only [Subtype.coe_inj]
  have h1 := ho.sum_inner_products_le (ha.toLp a) (s := Finset.univ)
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae ha.coeFn_toLp ha.coeFn_toLp] at h1
  rw [← Finset.sum_coe_sort]
  simp only [Real.inner_apply, sq] at h1 ⊢
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  rw [inner_eq_integral_of_ae (γ.memLp i (h0 i)).coeFn_toLp ha.coeFn_toLp, Real.norm_eq_abs,
    ← sq, ← sq, sq_abs]
  simp only [Real.inner_apply, mul_comm]

/-- **The lowest orbital.** Its length solves the same equation, and has a positive lower bound on
every ball. -/
theorem exists_positive_orbital (h : SolvesOrbitalEquations ρ v γ g F ε μ) (hρ : Continuous ρ)
    (h1N : 1 ≤ N) : ∃ i, γ.occupation i ≠ 0 ∧
      IsOrbitalSolution v (fun x => ‖γ.orbital i x‖)
        (fun k x => ‖γ.orbital i x‖⁻¹ * ⟪γ.orbital i x, g i k x⟫_ℝ) (ε i) ∧
      ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ ‖γ.orbital i x‖ := by
  obtain ⟨i, hi, h1, h2⟩ := h.exists_lowest h1N
  have h3 := (h.isOrbitalSolution hρ hi).abs h.locallyIntegrable fun a da ha hc => by
    have h4 := h.lower_bound a da (ha.memLp_top hc) hc (ha.hasH1Gradient hc)
    have h5 := h.sum_sq_integral_le (ha.hasH1Gradient hc).memLp
    have h6 : (ε i - μ) * ∑ j ∈ F, (∫ x, a x * γ.orbital j x) ^ 2 ≤
        ∑ j ∈ F, (ε j - μ) * (∫ x, a x * γ.orbital j x) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (by linarith [h2 j hj]) (sq_nonneg _)
    have h7 := mul_le_mul_of_nonpos_left h5 (sub_nonpos.2 h1)
    linarith
  refine ⟨i, hi, h3, h3.exists_pos_le h.locallyIntegrable h.bddAbove
    (ae_of_all _ fun x => norm_nonneg _) fun h4 => ?_⟩
  have h5 := γ.orthonormal i i hi hi
  rw [ite_eq_left rfl, integral_eq_zero_of_ae] at h5
  · exact zero_ne_one h5
  · filter_upwards [h4] with x hx
    rw [Pi.zero_apply, norm_eq_zero] at hx
    simp [hx]

end SolvesOrbitalEquations

end MolecularGround
