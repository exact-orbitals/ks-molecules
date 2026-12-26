module

public import MolecularGround.Analysis.DistancePowers
public import MolecularGround.Analysis.PatchCutoff
public import MolecularGround.Analysis.PatchSource

/-!
# All moments of a localized solution

Let `u` solve `(H - E) u = f` in a cone of directions `𝒰`, where `f` decays faster than `e^{-D|X|}`
and `u` is smaller than `e^{-D|X|}` times every power of `|X|`. Near a direction `ν` of `𝒰` there is
a function `W` in `H²` with `W = u` for large `|X|`. The functions `W` and `∇W` have the weights
`|X|^p e^{D|X| + s|y|}` for all `p`, with one `s > 0` (`exists_localized_moments`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {E D : ℝ} {u f : Config n → ℂ} {e : Division n m q}

/-- The positions with `|X| ≥ r` where the direction of `X` is close to `ν`. -/
def leavingRegion (e : Division n m q) (ν : Config m) (κ r : ℝ) : Set (Config n) :=
  {x | r ≤ ‖e.leaving x‖ ∧ (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ}

lemma isClosed_leavingRegion (e : Division n m q) (ν : Config m) (κ r : ℝ) :
    IsClosed (leavingRegion e ν κ r) :=
  (isClosed_le continuous_const e.continuous_leaving.norm).inter
    (isClosed_le (continuous_const.mul e.continuous_leaving.norm)
      (continuous_const.inner e.continuous_leaving))

lemma coneRegion_subset_leavingRegion (e : Division n m q) {ν : Config m} (hν : ‖ν‖ = 1)
    {κ R : ℝ} (hκ1 : κ ≤ 1 / 2) (hR : 0 ≤ R) :
    coneRegion e ν κ R ⊆ leavingRegion e ν κ (R / 2) := fun x hx => by
  have h1 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
    simpa [hν] using real_inner_le_norm ν (e.leaving x)
  have h2 := norm_leaving_le e x
  exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩

/-- A smaller weight. -/
lemma memLp_smul_of_weight_le {w w' : Config n → ℝ} {S : Set (Config n)} (hS : MeasurableSet S)
    (h : MemLp (fun x => w' x • u x) 2 (volume.restrict S)) (hu : AEStronglyMeasurable u volume)
    (hw : Measurable w) {C : ℝ} (h1 : ∀ x ∈ S, |w x| ≤ C * |w' x|) :
    MemLp (fun x => w x • u x) 2 (volume.restrict S) := by
  refine h.of_le_mul (c := C) (hw.aestronglyMeasurable.smul hu.restrict) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1 x hx) (norm_nonneg _)

/-- A power is smaller than an exponential. -/
lemma pow_le_mul_exp {c : ℝ} (hc : 0 < c) (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ p ≤ c⁻¹ ^ p * p.factorial * Real.exp (c * r) := by
  have h1 := Real.pow_div_factorial_le_exp (c * r) (by positivity) p
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c⁻¹ ^ p)
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul] at h2
  linarith

lemma measurable_powWeight (e : Division n m q) (p : ℕ) (t s : ℝ) : Measurable fun x : Config n =>
    ‖e.leaving x‖ ^ p * Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) :=
  ((e.continuous_leaving.norm.pow p).mul (Real.continuous_exp.comp
    ((continuous_const.mul e.continuous_leaving.norm).add
      (continuous_const.mul e.continuous_staying.norm)))).measurable

/-- **All moments of the solution** near a direction. -/
theorem exists_memLp_pow_region (hu : AEStronglyMeasurable u volume) {𝒰 : Set (Config m)}
    {ν : Config m} {κ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcone : ∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒰)
    (h1 : ∀ K ⊆ 𝒰, IsCompact K → ∀ B, ∃ C, HasPolynomialBound e D K u 0 B C)
    (h2 : ∀ K ⊆ 𝒰, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C) :
    ∃ s > 0, ∀ p : ℕ, MemLp (fun x => (‖e.leaving x‖ ^ p *
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • u x) 2
        (volume.restrict (leavingRegion e ν κ r)) := by
  set K : Set (Config m) :=
    {X | r ≤ ‖X‖ ∧ (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ ∧ ‖X‖ ≤ Real.exp 1} with hK
  have cK : IsCompact K := by
    refine (isCompact_closedBall (0 : Config m) (Real.exp 1)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le (continuous_const.mul continuous_norm)
          (continuous_const.inner continuous_id)).inter
            (isClosed_le continuous_norm continuous_const))) fun X hX => ?_
    rw [mem_closedBall_zero_iff]
    exact hX.2.2
  have hK𝒰 : K ⊆ 𝒰 := fun X hX => hcone X (norm_pos_iff.1 (hr.trans_le hX.1)) hX.2.1
  obtain ⟨w, hw, B, C, h3⟩ := h2 K hK𝒰 cK
  refine ⟨w / 2, half_pos hw, fun p => HasPolynomialBound.memLp_pow hu cK.measurableSet
    (h1 K hK𝒰 cK) h3 (fun X hX => hX.2.2) (fun x hx => ?_) p⟩
  have hx0 : 0 < ‖e.leaving x‖ := hr.trans_le hx.1
  rcases le_total ‖e.leaving x‖ 1 with h4 | h4
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero, neg_zero, Real.exp_zero, one_smul]
    exact ⟨hx.1, hx.2, h4.trans (Real.one_le_exp zero_le_one)⟩
  · have h5 := Real.log_nonneg h4
    have h6 := Nat.floor_le h5
    have h7 := Nat.lt_floor_add_one (Real.log ‖e.leaving x‖)
    set k := ⌊Real.log ‖e.leaving x‖⌋₊ with hk
    have h8 : ‖Real.exp (-k) • e.leaving x‖ = Real.exp (Real.log ‖e.leaving x‖ - k) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_neg_add, Real.exp_add,
        Real.exp_log hx0]
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [h8]
      exact hr1.trans (Real.one_le_exp (by linarith))
    · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, inner_smul_right, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le
    · rw [h8]
      exact Real.exp_le_exp.2 (by linarith)

/-- **All moments of a localized solution and of its gradient.** -/
theorem exists_localized_moments (hs : SolvesWithSource mol E u f) {𝒰 : Set (Config m)}
    (hD : 0 ≤ D) {ν : Config m} (hν : ‖ν‖ = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hcone : ∀ X, X ≠ 0 → (1 - κ) * ‖X‖ ≤ ⟪ν, X⟫_ℝ → X ∈ 𝒰) (hcap : unitCap ν κ ⊆ 𝒰)
    (h1 : ∀ K ⊆ 𝒰, IsCompact K → ∀ B, ∃ C, HasPolynomialBound e D K u 0 B C)
    (h2 : ∀ K ⊆ 𝒰, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C)
    (hf : HasFasterDecay e D 𝒰 f) :
    ∃ (W l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH2Laplacian W g l ∧
      (∀ x, 1 / 8 < ‖e.leaving x‖ → (1 - κ / 2) * ‖e.leaving x‖ < ⟪ν, e.leaving x⟫_ℝ →
        W x = u x ∧ mol.shifted E W l x = f x) ∧
      ∃ s > 0,
        (∀ p : ℕ, MemLp (fun x => (‖e.leaving x‖ ^ p *
          Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • u x) 2
            (volume.restrict (leavingRegion e ν κ (1 / 16)))) ∧
        MemLp (fun x => Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) • f x) 2
          (volume.restrict (leavingRegion e ν κ (1 / 16))) ∧
        ∀ (p : ℕ) (i : Fin n × Fin 3), MemLp (fun x => (‖e.leaving x‖ ^ p *
          Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • g i x) 2
            (volume.restrict (coneRegion e ν (κ / 16) 1)) := by
  obtain ⟨gu, hgu⟩ := hs.memH1
  have mu := hgu.memLp.aestronglyMeasurable
  have mf := hs.locallyIntegrable.aestronglyMeasurable
  have mZ := (isClosed_leavingRegion e ν κ (1 / 16)).measurableSet
  obtain ⟨s₁, hs₁, hm⟩ := exists_memLp_pow_region (r := 1 / 16) mu (by norm_num) (by norm_num)
    hcone h1 h2
  obtain ⟨c, hc, hfc⟩ := hf _ hcap (isCompact_unitCap ν κ)
  have hZ : leavingRegion e ν κ (1 / 16) ⊆ {x | e.leaving x ∈ coneOver (unitCap ν κ)} :=
    fun x hx => mem_coneOver_unitCap (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hx.1)) hx.2
  replace hfc := hfc.mono_measure (Measure.restrict_mono hZ le_rfl)
  obtain ⟨W, l, g, hW, hWu⟩ := hs.exists_localized_leaving e ν hκ (by norm_num : (0 : ℝ) < 1 / 16)
    (by
      refine (eLpNorm_mono mf.restrict fun x => ?_).trans_lt hfc
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity)))
  set s := min s₁ c with hsdef
  have hs0 : 0 < s := lt_min hs₁ hc
  have hu' : ∀ p : ℕ, MemLp (fun x => (‖e.leaving x‖ ^ p *
      Real.exp (D * ‖e.leaving x‖ + s * ‖e.staying x‖)) • u x) 2
        (volume.restrict (leavingRegion e ν κ (1 / 16))) := fun p => by
    refine memLp_smul_of_weight_le mZ (hm p) mu (measurable_powWeight e p D s) (C := 1)
      fun x _ => ?_
    rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have := min_le_left s₁ c
    gcongr
  have hf' : MemLp (fun x => Real.exp ((D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖) • f x) 2
      (volume.restrict (leavingRegion e ν κ (1 / 16))) := by
    refine memLp_smul_of_weight_le mZ hfc mf (by simpa using measurable_powWeight e 0 (D + s) s)
      (C := 1) fun x _ => ?_
    rw [one_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.exp_pos _).le]
    have := min_le_right s₁ c
    gcongr
  refine ⟨W, l, g, hW, fun x hx hx' => hWu x (by linarith) hx', s, hs0, hu', hf', fun p i => ?_⟩
  -- The gradient.
  obtain ⟨ψ, φ, C, hC, hφ, -⟩ := exists_isCutoff e ν (by positivity : 0 < κ / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  set Ω := coneRegion e ν (κ / 4) (1 / 4) with hΩ
  have mΩ : MeasurableSet Ω := (isClosed_coneRegion e ν _ _).measurableSet
  have hΩ1 : ∀ x ∈ Ω, 1 / 8 ≤ ‖e.leaving x‖ ∧ (1 - κ / 4) * ‖e.leaving x‖ ≤
      ⟪ν, e.leaving x⟫_ℝ := fun x hx => by
    have := coneRegion_subset_leavingRegion e hν (by linarith) (by norm_num) hx
    exact ⟨by linarith [this.1], this.2⟩
  have hΩZ : Ω ⊆ leavingRegion e ν κ (1 / 16) := fun x hx =>
    ⟨by linarith [(hΩ1 x hx).1], by nlinarith [hΩ1 x hx]⟩
  have hΩW : ∀ x ∈ Ω, W x = u x ∧ mol.shifted E W l x = f x := fun x hx => by
    have h3 := hΩ1 x hx
    have h4 : ⟪ν, e.leaving x⟫_ℝ ≤ ‖e.leaving x‖ := by
      simpa [hν] using real_inner_le_norm ν (e.leaving x)
    have h5 : (1 - κ / 4) * ‖x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := hx.2
    have h6 : 1 / 4 ≤ ‖x‖ := hx.1
    exact hWu x (by nlinarith) (by nlinarith)
  have hWm : MemLp (fun x => e.powerWeight p D s x • W x) 2 (volume.restrict Ω) := by
    refine (memLp_smul_of_weight_le mΩ ((hu' p).mono_measure (Measure.restrict_mono hΩZ le_rfl)) mu
      (e.contDiff_powerWeight p D s).continuous.measurable
      (C := (1 / (1 / 8) + 1) ^ p * Real.exp (D + s)) fun x hx => ?_).ae_eq ?_
    · rw [abs_of_nonneg (e.powerWeight_pos p D s x).le, abs_of_nonneg (by positivity)]
      exact e.powerWeight_le p hD hs0.le (by norm_num) (hΩ1 x hx).1
    · filter_upwards [ae_restrict_mem mΩ] with x hx
      rw [(hΩW x hx).1]
  have hSm : MemLp (fun x => e.powerWeight p D s x • mol.shifted E W l x) 2
      (volume.restrict Ω) := by
    refine (memLp_smul_of_weight_le mΩ (hf'.mono_measure (Measure.restrict_mono hΩZ le_rfl)) mf
      (e.contDiff_powerWeight p D s).continuous.measurable
      (C := (1 / (1 / 8) + 1) ^ p * Real.exp (D + s) * (s⁻¹ ^ p * p.factorial))
      fun x hx => ?_).ae_eq ?_
    · rw [abs_of_nonneg (e.powerWeight_pos p D s x).le, abs_of_nonneg (by positivity)]
      refine (e.powerWeight_le p hD hs0.le (by norm_num) (hΩ1 x hx).1).trans ?_
      rw [mul_assoc (_ * _) (_ * _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h3 : (D + s) * ‖e.leaving x‖ + s * ‖e.staying x‖ =
          s * ‖e.leaving x‖ + (D * ‖e.leaving x‖ + s * ‖e.staying x‖) := by ring
      rw [h3, Real.exp_add (s * _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_mul_exp hs0 p (norm_nonneg _)) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem mΩ] with x hx
      rw [(hΩW x hx).2]
  have h3 := e.memLp_pow_gradient hW hφ.smooth (C := 1 + C * C) (fun x => ?_) (fun i x => ?_) mΩ
    hφ.eq_zero (fun i x hx => hφ.deriv_eq_zero i x (Or.inl hx)) p hD hs0.le hWm hSm i
  · refine (h3.restrict _).of_le_mul (c := 1)
      ((measurable_powWeight e p D s).aestronglyMeasurable.smul
        (hW.hasH1Gradient.memLp_gradient i).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem (isClosed_coneRegion e ν (κ / 16) 1).measurableSet] with x hx
    have h4 : φ x = 1 := by
      have h5 : (1 - κ / 16) * ‖x‖ ≤ ⟪ν, e.leaving x⟫_ℝ := hx.2
      have h6 : 1 ≤ ‖x‖ := hx.1
      exact hφ.eq_one x ⟨by linarith, by nlinarith⟩
    rw [h4, one_mul, one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (e.powerWeight_pos p D s x).le]
    exact mul_le_mul_of_nonneg_right (e.le_powerWeight p hD hs0.le x) (norm_nonneg _)
  · rw [abs_of_nonneg (hφ.nonneg x)]
    exact (hφ.le_one x).trans (by nlinarith)
  · exact (hφ.deriv_le i x).trans
      ((mul_le_mul_of_nonneg_left (hφ.root_le x) hC).trans (by linarith))

end MolecularGround
