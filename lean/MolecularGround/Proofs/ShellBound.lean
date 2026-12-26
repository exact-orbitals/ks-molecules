module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.ShellBound
public import MolecularGround.Proofs.ShellWeights
public import MolecularGround.Proofs.WeightedIdentity

/-!
# The bound on shells

Let `F` be a weight as in `IsShellWeight`, which exists by `exists_isShellWeight`. Let `u = e^F Ψ`,
and let `h` be `shellRate`. The weighted inequality has no error from a cutoff, since the rate of
`F` is less than `D`. It bounds the integral of `h |u|²` outside a ball by the integrals of
`h |∇u|²` and `h |u|²` with a singular potential. These are again at most a constant times the
integral of `h |u|²`, by the energy bound for the weight `F + log √h` and Hardy's inequality
(`exists_rate_energy`). A large gain of the weight absorbs them, and only the integral over the ball
remains (`exists_rate_bound`). On the shell of radius `ρ` the rate `D - 1/ρ` loses only a constant
(`shellBound`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {n : ℕ} {E C : ℝ} {w : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

/-! ## The rate as a part of the weight -/

/-- The logarithm of the square root of `shellRate`. -/
def logRate (x : Config n) : ℝ := -(5 / 12) * Real.log (1 + ‖x‖ ^ 2)

lemma exp_logRate_sq (x : Config n) : Real.exp (logRate x) ^ 2 = shellRate x := by
  rw [shellRate, logRate, Real.rpow_def_of_pos (by positivity), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma contDiff_logRate : ContDiff ℝ ∞ (logRate : Config n → ℝ) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => by positivity)

lemma abs_partialDeriv_logRate_le (i : Fin n × Fin 3) (x : Config n) :
    |partialDeriv i logRate x| ≤ 1 := by
  have h0 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h1 := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log h0.ne').const_mul
    (-(5 / 12) : ℝ)
  have h2 : partialDeriv i logRate x = -(5 / 6) * (x i / (1 + ‖x‖ ^ 2)) := by
    rw [partialDeriv, show (logRate : Config n → ℝ) = fun x => -(5 / 12) * Real.log (1 + ‖x‖ ^ 2)
      from rfl, h1.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  have h3 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [h2, abs_mul, abs_div, abs_of_pos h0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
  have h4 : |x i| / (1 + ‖x‖ ^ 2) ≤ 1 := by
    rw [div_le_one h0]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  linarith

lemma shellRate_pos (x : Config n) : 0 < shellRate x := Real.rpow_pos_of_pos (by positivity) _

lemma shellRate_le_one (x : Config n) : shellRate x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)

/-- The gradient of `u`, the singular potential and `u` itself, with the factor `h`. -/
def rateEnergy (mol : Molecule) (F : Config n → ℝ) (w : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) (x : Config n) : ℝ :=
  shellRate x * (∑ i, ‖weightedGradient F w g i x‖ ^ 2 +
    (1 + mol.nearness x ^ 2) * ‖Real.exp (F x) • w x‖ ^ 2)

/-- These terms are at most a constant times the integral of `h |u|²`. -/
lemma exists_rate_energy (mol : Molecule) (n : ℕ) (E C : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), IsH2Solution mol E w g →
    ∀ F : Config n → ℝ, ContDiff ℝ ∞ F → (∀ x, ∑ i, partialDeriv i F x ^ 2 ≤ C) →
      HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) →
      Integrable (rateEnergy mol F w g) ∧
        ∫ x, rateEnergy mol F w g x ≤ A * ∫ x, shellRate x * ‖Real.exp (F x) • w x‖ ^ 2 := by
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  obtain ⟨C₁, hC₁, h1⟩ := exists_weighted_energy_solution mol n E (2 * C + 2 * N)
  obtain ⟨A₀, hA⟩ := exists_isHardyWeight_nearness mol n
  have hA0 := hA.nonneg
  refine ⟨(2 + A₀) * C₁ + (2 * N + 1), by positivity, fun w g hw F hF hFC hu => ?_⟩
  set F' : Config n → ℝ := fun x => F x + logRate x with hF'
  have hd : ∀ i x, partialDeriv i F' x = partialDeriv i F x + partialDeriv i logRate x :=
    fun i x => partialDeriv_add (hF.differentiable (by simp) x)
      (contDiff_logRate.differentiable (by simp) x) i
  have he : ∀ x, Real.exp (F' x) • w x = Real.exp (logRate x) • Real.exp (F x) • w x := fun x => by
    rw [hF', Real.exp_add, mul_comm, mul_smul]
  have hL : ∀ x : Config n, Real.exp (logRate x) ≤ 1 := fun x => by
    have h2 := exp_logRate_sq x
    have h3 := shellRate_le_one x
    have h4 := Real.exp_pos (logRate x)
    nlinarith
  have hu' : MemLp (fun x => Real.exp (F' x) • w x) 2 volume := by
    simp only [he]
    refine hu.memLp.mono ((Real.continuous_exp.comp
      contDiff_logRate.continuous).aestronglyMeasurable.smul hu.memLp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hL x)
  obtain ⟨h2, h3⟩ := h1 w g hw F' (hF.add contDiff_logRate) (fun x => by
    refine (Finset.sum_le_sum fun i _ => ?_ : _ ≤ ∑ i : Fin n × Fin 3,
      (2 * partialDeriv i F x ^ 2 + 2)).trans ?_
    · have h4 := abs_le.1 (abs_partialDeriv_logRate_le i x)
      rw [hd]
      nlinarith [sq_nonneg (partialDeriv i F x - partialDeriv i logRate x)]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      linarith [hFC x]) hu'
  obtain ⟨h4, h5⟩ := hA.hardy _ _ h2
  have hn : ∀ x, shellRate x * ‖Real.exp (F x) • w x‖ ^ 2 = ‖Real.exp (F' x) • w x‖ ^ 2 :=
    fun x => by rw [he, norm_smul (Real.exp (logRate x)), Real.norm_of_nonneg (Real.exp_nonneg _),
      mul_pow, exp_logRate_sq]
  have hgr : ∀ i x, shellRate x * ‖weightedGradient F w g i x‖ ^ 2 ≤
      2 * ‖weightedGradient F' w g i x‖ ^ 2 + 2 * ‖Real.exp (F' x) • w x‖ ^ 2 := fun i x => by
    have h6 : Real.exp (logRate x) • weightedGradient F w g i x =
        weightedGradient F' w g i x - partialDeriv i logRate x • Real.exp (F' x) • w x := by
      rw [weightedGradient, weightedGradient, hd, hF', Real.exp_add]
      module
    have h7 := norm_sub_le (weightedGradient F' w g i x)
      (partialDeriv i logRate x • Real.exp (F' x) • w x)
    have h8 : ‖partialDeriv i logRate x • Real.exp (F' x) • w x‖ ≤ ‖Real.exp (F' x) • w x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_partialDeriv_logRate_le i x)
    rw [← exp_logRate_sq, ← Real.norm_of_nonneg (Real.exp_nonneg (logRate x)), ← mul_pow,
      ← norm_smul, h6]
    refine (pow_le_pow_left₀ (norm_nonneg _) (h7.trans (add_le_add_right h8 _)) 2).trans ?_
    nlinarith [sq_nonneg (‖weightedGradient F' w g i x‖ - ‖Real.exp (F' x) • w x‖)]
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have i1 := integrable_finsetSum Finset.univ fun i _ => (sq (h2.memLp_gradient i)).const_mul 2
  have i2 := (sq hu').const_mul (2 * N + 1)
  have i3 := sq h4
  have hle : ∀ x, rateEnergy mol F w g x ≤ ∑ i, 2 * ‖weightedGradient F' w g i x‖ ^ 2 +
      (2 * N + 1) * ‖Real.exp (F' x) • w x‖ ^ 2 +
      ‖mol.nearness x • Real.exp (F' x) • w x‖ ^ 2 := fun x => by
    have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgr i x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h6
    rw [norm_smul (mol.nearness x), mul_pow, Real.norm_eq_abs, sq_abs, ← hn, rateEnergy]
    rw [← hn] at h6
    linarith
  have h0 : ∀ x, 0 ≤ rateEnergy mol F w g x := fun x =>
    mul_nonneg (shellRate_pos x).le (by positivity)
  have hm : AEStronglyMeasurable (rateEnergy mol F w g) volume := by
    have hs : Continuous (shellRate : Config n → ℝ) := by
      simp only [funext fun x => (exp_logRate_sq x).symm]
      exact (Real.continuous_exp.comp contDiff_logRate.continuous).pow 2
    refine hs.aestronglyMeasurable.mul (AEStronglyMeasurable.add ?_ ?_)
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hu.memLp_gradient i).aestronglyMeasurable.norm.pow 2
    · exact (((measurable_nearness mol).pow_const 2).const_add 1).aestronglyMeasurable.mul
        (hu.memLp.aestronglyMeasurable.norm.pow 2)
  have i4 := (i1.add i2).add i3
  refine ⟨i4.mono' hm (ae_of_all _ fun x => ?_), (integral_mono_of_nonneg (ae_of_all _ h0) i4
    (ae_of_all _ hle)).trans ?_⟩
  · rw [Real.norm_of_nonneg (h0 x)]
    exact hle x
  · rw [integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul,
      integral_finsetSum _ fun i _ => (sq (h2.memLp_gradient i)).const_mul 2]
    simp only [integral_const_mul, hn, ← Finset.mul_sum]
    nlinarith

/-! ## The bound of the weighted integral -/

lemma sum_norm_sq_eq (z : Fin n × Fin 3 → ℂ) :
    ∑ i, ‖z i‖ ^ 2 = ‖reV z‖ ^ 2 + ‖imV z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_sq_eq_re_im]
  simp only [reV, imV, Real.norm_eq_abs, sq_abs]

/-- If the gain is larger than the errors, then only the integral over the ball remains. -/
lemma IsShellWeight.integral_le {F : Config n → ℝ} {A B K : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hF : IsShellWeight mol C (C * A + 1) B K F) (hw : IsH2Solution mol E w g)
    (hu : MemLp (fun x => Real.exp (F x) • w x) 2 volume)
    (hR : HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) →
      Integrable (rateEnergy mol F w g) ∧
        ∫ x, rateEnergy mol F w g x ≤ A * ∫ x, shellRate x * ‖Real.exp (F x) • w x‖ ^ 2) :
    Integrable (fun x => shellRate x * ‖Real.exp (F x) • w x‖ ^ 2) ∧
    ∫ x, shellRate x * ‖Real.exp (F x) • w x‖ ^ 2 ≤
      (C * A + 1 + |K|) * ∫ x, if B ≤ ‖x‖ then 0 else ‖Real.exp (F x) • w x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hF.tame
  obtain ⟨h1, h2⟩ := weighted_inequality weightedIdentity hw hM hu
  obtain ⟨i1, h3⟩ := hR h1
  have i0 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hs : Continuous (shellRate : Config n → ℝ) := by
    simp only [funext fun x => (exp_logRate_sq x).symm]
    exact (Real.continuous_exp.comp contDiff_logRate.continuous).pow 2
  have i2 : Integrable fun x => shellRate x * ‖Real.exp (F x) • w x‖ ^ 2 :=
    i0.bdd_mul hs.aestronglyMeasurable (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (shellRate_pos x).le]
      exact shellRate_le_one x)
  have i3 : Integrable fun x => if B ≤ ‖x‖ then 0 else ‖Real.exp (F x) • w x‖ ^ 2 := by
    have := i0.indicator (measurableSet_lt continuous_norm.measurable
      (measurable_const : Measurable fun _ : Config n => B))
    refine this.congr (ae_of_all _ fun x => ?_)
    by_cases hx : B ≤ ‖x‖
    · simp [hx]
    · simp [hx, not_le.1 hx]
  refine ⟨i2, ?_⟩
  have h4 : ∀ᵐ x, (C * A + 1) * (shellRate x * ‖Real.exp (F x) • w x‖ ^ 2) -
      (C * A + 1 + |K|) * (if B ≤ ‖x‖ then 0 else ‖Real.exp (F x) • w x‖ ^ 2) -
        C * rateEnergy mol F w g x ≤ weightedDensity mol F w g x := by
    filter_upwards [hF.potential_ge] with x hx
    have h5 := hF.hessian_ge x (reV fun i => weightedGradient F w g i x)
    have h6 := hF.hessian_ge x (imV fun i => weightedGradient F w g i x)
    have h7 := sq_nonneg ‖Real.exp (F x) • w x‖
    have h8 := mul_le_mul_of_nonneg_right hx h7
    rw [weightedDensity_eq hM.smooth, rateEnergy, sum_norm_sq_eq]
    have h9 : 0 ≤ C * A := mul_nonneg hC hA
    split_ifs at h8 ⊢
    · linarith
    · have h10 := mul_le_mul_of_nonneg_right (shellRate_le_one x) h7
      have h11 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ C * A + 1)
      have h12 := mul_le_mul_of_nonneg_right (le_abs_self K) h7
      linarith
  have i4 : Integrable (weightedDensity mol F w g) := by
    refine (hM.isTameOn Set.univ).integrable_weightedDensity (by simp) h1 (by simp)
  have h5 := (integral_mono_ae (((i2.const_mul _).sub (i3.const_mul _)).sub (i1.const_mul C)) i4
    h4).trans h2
  rw [integral_sub' ((i2.const_mul _).sub (i3.const_mul _)) (i1.const_mul C),
    integral_sub' (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h5
  nlinarith [mul_le_mul_of_nonneg_left h3 hC]

/-- **The weighted integral** is bounded for all rates `D'` close to `D` at once. -/
theorem exists_rate_bound (mol : Molecule) (n : ℕ) (E : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ K₀ K : ℝ, 0 ≤ K₀ ∧ ∀ (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      IsH2Solution mol E w g → ∀ D' ∈ Set.Ico (D / 2) D,
      MemLp (fun x => Real.exp (D' * ‖x‖) • w x) 2 volume → ∃ F : Config n → ℝ,
        (∀ x, D' * ‖x‖ - K * (1 + ‖x‖) ^ (1 / 3 : ℝ) ≤ F x) ∧
        Integrable (fun x => shellRate x * ‖Real.exp (F x) • w x‖ ^ 2) ∧
        ∫ x, shellRate x * ‖Real.exp (F x) • w x‖ ^ 2 ≤ K₀ * ∫ x, ‖w x‖ ^ 2 := by
  obtain ⟨C, hC, hW⟩ := exists_isShellWeight mol n hD
  obtain ⟨A, hA, hE⟩ := exists_rate_energy mol n E C
  obtain ⟨B, K, hW⟩ := hW (C * A + 1)
  refine ⟨(C * A + 1 + |K|) * Real.exp (D * (1 + |B|)) ^ 2, K, by positivity,
    fun w g hw D' hD' hdec => ?_⟩
  obtain ⟨F, hF, hb⟩ := hW D' hD'
  obtain ⟨M, hM⟩ := hF.tame
  have hw2 : MemLp w 2 volume := hw.hasH1Gradient.memLp
  have hD0 : 0 ≤ D' := by linarith [hD'.1]
  have hu : MemLp (fun x => Real.exp (F x) • w x) 2 volume := by
    refine (hdec.const_smul (Real.exp D')).mono ((Real.continuous_exp.comp
      hM.smooth.continuous).aestronglyMeasurable.smul hw2.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply]
    rw [smul_smul, ← Real.exp_add, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [(hb x).2]
  obtain ⟨h1, h2⟩ := hF.integral_le hC hA hw hu (hE w g hw F hM.smooth hF.gradient_le)
  refine ⟨F, fun x => (hb x).1, h1, h2.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by dsimp only; split_ifs <;> positivity)
    (((memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).1 hw2).const_mul _)
    (ae_of_all _ fun x => ?_)
  dsimp only
  split_ifs with hx
  · positivity
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    have h3 : F x ≤ D * (1 + |B|) := (hb x).2.trans
      (mul_le_mul hD'.2.le (by linarith [le_abs_self B]) (by positivity) hD.le)
    gcongr

/-! ## Shells -/

/-- **The bound on shells.** -/
theorem shellBound : ShellBound := by
  intro mol _ n E D Ψ _ hΨ hD _ hdec
  obtain ⟨K₀, K, hK₀, hK⟩ := exists_rate_bound mol n E hD
  set m : ℝ := K₀ * ∑ σ, ∫ x, ‖Ψ σ x‖ ^ 2 with hm
  have hm0 : 0 ≤ m := mul_nonneg hK₀ (Finset.sum_nonneg fun σ _ =>
    integral_nonneg fun x => sq_nonneg _)
  refine ⟨3 * |K| + 6 + m, by linarith [abs_nonneg K], fun σ ρ hρ => ?_⟩
  obtain ⟨g, hg⟩ := (hΨ.solution σ).exists_isH2Solution
  -- The rate for this shell.
  set D' := max (D / 2) (D - 1 / ρ) with hD'
  have hρ0 : 0 < ρ := by linarith
  have hD1 : D' ∈ Set.Ico (D / 2) D :=
    ⟨le_max_left _ _, max_lt (by linarith) (by linarith [one_div_pos.2 hρ0])⟩
  obtain ⟨F, hF, hi, hI⟩ := hK _ g hg D' hD1 (hdec D' hD1.2 σ)
  have hI' : ∫ x, shellRate x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2 ≤ m :=
    hI.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun σ => ∫ x, ‖Ψ σ x‖ ^ 2) (fun σ _ => integral_nonneg fun x => sq_nonneg _)
      (Finset.mem_univ σ)) hK₀)
  set s := ρ ^ (1 / 3 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hρ (by norm_num)
  have hs3 : s ^ 3 = ρ := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  set S : Set (Config n) := {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ} with hS
  have hSm : MeasurableSet S := (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  -- The bound at one point of the shell.
  have h1 : ∀ x ∈ S, ‖Real.exp (D * ‖x‖) • Ψ σ x‖ ^ 2 ≤ Real.exp ((3 * |K| + 6) * s) ^ 2 *
      (shellRate x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2) := fun x hx => by
    have h2 : D * ‖x‖ ≤ F x + 3 * |K| * s + 2 := by
      have h3 : (D - D') * ‖x‖ ≤ 2 := by
        have h4 : D - D' ≤ 1 / ρ := by linarith [le_max_right (D / 2) (D - 1 / ρ)]
        calc (D - D') * ‖x‖ ≤ 1 / ρ * (2 * ρ) :=
              mul_le_mul h4 hx.2 (norm_nonneg _) (by positivity)
          _ = 2 := by field_simp
      have h5 : (1 + ‖x‖) ^ (1 / 3 : ℝ) ≤ 3 * s := by
        have h6 : 1 + ‖x‖ ≤ (3 * s) ^ 3 := by
          rw [mul_pow, hs3]
          linarith [hx.2]
        refine (Real.rpow_le_rpow (by positivity) h6 (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have h7 := mul_le_mul (le_abs_self K) h5 (by positivity) (abs_nonneg K)
      linarith [hF x]
    have h3 : 1 ≤ Real.exp (4 * s) ^ 2 * shellRate x := by
      have h4 : (1 + ‖x‖ ^ 2) ^ (5 / 6 : ℝ) ≤ Real.exp (4 * s) ^ 2 := by
        have h5 : 1 + ‖x‖ ^ 2 ≤ 5 * s ^ 6 := by
          have : s ^ 6 = ρ ^ 2 := by rw [← hs3]; ring
          rw [this]
          nlinarith [hx.2, norm_nonneg x]
        have h6 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        have h7 : 5 ≤ Real.exp s ^ 2 := by
          have h8 := Real.exp_one_gt_d9
          have h9 := Real.exp_le_exp.2 hs1
          nlinarith
        calc (1 + ‖x‖ ^ 2) ^ (5 / 6 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
          _ = 1 + ‖x‖ ^ 2 := Real.rpow_one _
          _ ≤ Real.exp s ^ 2 * Real.exp s ^ 6 := h5.trans (mul_le_mul h7
              (pow_le_pow_left₀ (by positivity) h6 6) (by positivity) (by positivity))
          _ = _ := by
            rw [← pow_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
      rw [shellRate, Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact h4
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, mul_pow]
    have h4 : Real.exp (D * ‖x‖) * Real.exp (4 * s) ≤
        Real.exp ((3 * |K| + 6) * s) * Real.exp (F x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (D * ‖x‖) ^ 2 * ‖Ψ σ x‖ ^ 2
        ≤ Real.exp (D * ‖x‖) ^ 2 * ‖Ψ σ x‖ ^ 2 * (Real.exp (4 * s) ^ 2 * shellRate x) :=
          le_mul_of_one_le_right (by positivity) h3
      _ = (Real.exp (D * ‖x‖) * Real.exp (4 * s)) ^ 2 * (shellRate x * ‖Ψ σ x‖ ^ 2) := by ring
      _ ≤ (Real.exp ((3 * |K| + 6) * s) * Real.exp (F x)) ^ 2 * (shellRate x * ‖Ψ σ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 2)
            (mul_nonneg (shellRate_pos x).le (sq_nonneg _))
      _ = _ := by ring
  -- The integral over the shell.
  have hf : AEStronglyMeasurable (fun x => Real.exp (D * ‖x‖) • Ψ σ x) (volume.restrict S) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable.smul
      hg.hasH1Gradient.memLp.aestronglyMeasurable).restrict
  refine ennreal_le_of_sq_le ?_
  have hi2 := hi.const_mul (Real.exp ((3 * |K| + 6) * s) ^ 2)
  calc eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ σ x) 2 (volume.restrict S) ^ 2
      = ∫⁻ x in S, ENNReal.ofReal (‖Real.exp (D * ‖x‖) • Ψ σ x‖ ^ 2) := by
        rw [eLpNorm_two_sq hf]
        simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp ((3 * |K| + 6) * s) ^ 2 *
          (shellRate x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2)) :=
        setLIntegral_mono' hSm fun x hx => ENNReal.ofReal_le_ofReal (h1 x hx)
    _ ≤ ENNReal.ofReal (∫ x, Real.exp ((3 * |K| + 6) * s) ^ 2 *
          (shellRate x * ‖Real.exp (F x) • Ψ σ x‖ ^ 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun x =>
          mul_nonneg (sq_nonneg _) (mul_nonneg (shellRate_pos x).le (sq_nonneg _)))]
        exact setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (Real.exp ((3 * |K| + 6 + m) * s) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, add_mul _ m, Real.exp_add, mul_pow]
        refine mul_le_mul_of_nonneg_left (hI'.trans ?_) (sq_nonneg _)
        have h2 := Real.add_one_le_exp (m * s)
        nlinarith [mul_le_mul_of_nonneg_left hs1 hm0]
    _ = _ := ENNReal.ofReal_pow (Real.exp_nonneg _) 2

end MolecularGround
