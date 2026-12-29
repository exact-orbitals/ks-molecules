module

public import MolecularGround.Fractional.SectorStrictBinding
public import MolecularGround.Analysis.Cutoffs
public import MolecularGround.Proofs.Binding
public import MolecularGround.Proofs.LocalCompactness

/-! Quantitative localization of a ground-state core for the charged-shell trial. -/

open MeasureTheory Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

private def coreBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

private def coreAngleBase (x : Config n) : ℝ :=
  Real.pi / 2 * (1 - coreBump (‖x‖ ^ 2))

private lemma coreAngleBase_smooth : ContDiff ℝ ∞ (coreAngleBase (n := n)) :=
  contDiff_const.mul (contDiff_const.sub (coreBump.contDiff.comp (contDiff_norm_sq ℝ)))

private lemma coreAngleBase_eq_zero {x : Config n} (hx : ‖x‖ ≤ 1 / 2) : coreAngleBase x = 0 := by
  have h := coreBump.one_of_mem_closedBall (x := ‖x‖ ^ 2) (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    have hh := pow_le_pow_left₀ (norm_nonneg x) hx 2
    exact hh.trans_eq (by norm_num [coreBump]))
  simp [coreAngleBase, h]

private lemma coreAngleBase_eq_halfPi {x : Config n} (hx : 1 ≤ ‖x‖) :
    coreAngleBase x = Real.pi / 2 := by
  have h := coreBump.zero_of_le_dist (x := ‖x‖ ^ 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    exact (show coreBump.rOut = 1 from rfl).trans_le
      (by simpa using pow_le_pow_left₀ zero_le_one hx 2))
  simp [coreAngleBase, h]

private def coreAngle (R : ℝ) (x : Config n) : ℝ :=
  coreAngleBase (R⁻¹ • x)

private def coreCos (R : ℝ) (x : Config n) : ℝ := Real.cos (coreAngle R x)
private def coreSin (R : ℝ) (x : Config n) : ℝ := Real.sin (coreAngle R x)

private lemma coreAngle_smooth (R : ℝ) : ContDiff ℝ ∞ (coreAngle (n := n) R) :=
  coreAngleBase_smooth.comp (contDiff_const_smul _)

private lemma coreCos_smooth (R : ℝ) : ContDiff ℝ ∞ (coreCos (n := n) R) :=
  Real.contDiff_cos.comp (coreAngle_smooth R)

private lemma coreSin_smooth (R : ℝ) : ContDiff ℝ ∞ (coreSin (n := n) R) :=
  Real.contDiff_sin.comp (coreAngle_smooth R)

private lemma coreAngle_permute (R : ℝ) (π : Equiv.Perm (Fin n)) (x : Config n) :
    coreAngle R (permute π x) = coreAngle R x := by
  simp only [coreAngle, coreAngleBase, norm_smul, norm_permute]

private lemma coreCos_eq_one {R : ℝ} (hR : 0 < R) {x : Config n} (hx : ‖x‖ ≤ R / 2) :
    coreCos R x = 1 := by
  have hs : ‖R⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
    linarith
  rw [coreCos, coreAngle, coreAngleBase_eq_zero hs, Real.cos_zero]

private lemma coreCos_eq_zero {R : ℝ} (hR : 0 < R) {x : Config n} (hx : R ≤ ‖x‖) :
    coreCos R x = 0 := by
  have hs : 1 ≤ ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), le_inv_mul_iff₀ hR, mul_one]
    exact hx
  rw [coreCos, coreAngle, coreAngleBase_eq_halfPi hs, Real.cos_pi_div_two]

private lemma coreCos_isTest {R : ℝ} (hR : 0 < R) : IsTest (coreCos (n := n) R) := by
  refine ⟨coreCos_smooth R, HasCompactSupport.intro (isCompact_closedBall (0 : Config n) R)
    (fun x hx => ?_)⟩
  have h : ¬ ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  exact coreCos_eq_zero hR (lt_of_not_ge h).le

private lemma coreAngleBase_grad_sq_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : Config n, ∑ p, partialDeriv p coreAngleBase x ^ 2 ≤ C := by
  have hd (p : Fin n × Fin 3) (x : Config n) (hx : x ∉ Metric.closedBall 0 1) :
      partialDeriv p coreAngleBase x = 0 := by
    have h := partialDeriv_eq_zero_of_notMem Metric.isClosed_closedBall
      (f := fun y : Config n => coreAngleBase y - Real.pi / 2)
      (fun y hy => by
        rw [coreAngleBase_eq_halfPi (by
          have hh : ¬ ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
          exact (lt_of_not_ge hh).le), sub_self]) p x hx
    rwa [partialDeriv, fderiv_sub_const] at h
  let g (x : Config n) := ∑ p, partialDeriv p coreAngleBase x ^ 2
  have hs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Config n) 1)
      (fun x hx => by simp [g, hd _ x hx])
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
    (continuous_finsetSum _ fun p _ => (contDiff_partialDeriv coreAngleBase_smooth p).continuous.pow 2)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  exact ((le_abs_self _).trans (hC x)).trans (le_max_left _ _)

private lemma coreAngle_grad_sq_bound {C : ℝ}
    (hC : ∀ x : Config n, ∑ p, partialDeriv p coreAngleBase x ^ 2 ≤ C)
    (R : ℝ) (x : Config n) :
    ∑ p, partialDeriv p (coreAngle R) x ^ 2 ≤ C / R ^ 2 := by
  have hd (p : Fin n × Fin 3) :
      partialDeriv p (coreAngle R) x = R⁻¹ * partialDeriv p coreAngleBase (R⁻¹ • x) :=
    partialDeriv_comp_smul R⁻¹ coreAngleBase p x
  simp_rw [hd, mul_pow, ← Finset.mul_sum]
  rw [div_eq_mul_inv, mul_comm C, inv_pow]
  exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (sq_nonneg _))

private lemma partialDeriv_coreCos (R : ℝ) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (coreCos R) x = -Real.sin (coreAngle R x) * partialDeriv p (coreAngle R) x := by
  change partialDeriv p (fun y => Real.cos (coreAngle R y)) x = _
  simp [partialDeriv, fderiv_cos ((coreAngle_smooth R).differentiable (by simp) x)]

private lemma partialDeriv_coreSin (R : ℝ) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (coreSin R) x = Real.cos (coreAngle R x) * partialDeriv p (coreAngle R) x := by
  change partialDeriv p (fun y => Real.sin (coreAngle R y)) x = _
  simp [partialDeriv, fderiv_sin ((coreAngle_smooth R).differentiable (by simp) x)]

private lemma coreCos_isBoundedSmooth {C : ℝ}
    (hC : ∀ x : Config n, ∑ p, partialDeriv p coreAngleBase x ^ 2 ≤ C)
    (R : ℝ) : IsBoundedSmooth (coreCos (n := n) R) := by
  refine ⟨coreCos_smooth R, ⟨1, fun x => Real.abs_cos_le_one _⟩,
    ⟨Real.sqrt (C / R ^ 2), fun p x => ?_⟩⟩
  rw [partialDeriv_coreCos, abs_mul, abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
  have hp : partialDeriv p (coreAngle R) x ^ 2 ≤ C / R ^ 2 := by
    refine (Finset.single_le_sum
      (f := fun q : Fin n × Fin 3 => partialDeriv q (coreAngle R) x ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)).trans (coreAngle_grad_sq_bound hC R x)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hp

private lemma coreSin_isBoundedSmooth {C : ℝ}
    (hC : ∀ x : Config n, ∑ p, partialDeriv p coreAngleBase x ^ 2 ≤ C)
    (R : ℝ) : IsBoundedSmooth (coreSin (n := n) R) := by
  refine ⟨coreSin_smooth R, ⟨1, fun x => Real.abs_sin_le_one _⟩,
    ⟨Real.sqrt (C / R ^ 2), fun p x => ?_⟩⟩
  rw [partialDeriv_coreSin, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
  have hp : partialDeriv p (coreAngle R) x ^ 2 ≤ C / R ^ 2 := by
    refine (Finset.single_le_sum
      (f := fun q : Fin n × Fin 3 => partialDeriv q (coreAngle R) x ^ 2)
      (fun q _ => sq_nonneg _) (Finset.mem_univ p)).trans (coreAngle_grad_sq_bound hC R x)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hp


private lemma coreCut_gradientCost_le {C : ℝ}
    (hC : ∀ x : Config n, ∑ q, partialDeriv q coreAngleBase x ^ 2 ≤ C)
    {R : ℝ} {a : Config n → ℝ} (ha : IsBoundedSmooth a)
    (haD : ∀ q x, |partialDeriv q a x| ≤ |partialDeriv q (coreAngle R) x|)
    {f : Config n → ℂ} (hf : MemLp f 2 volume) :
    (∑ q, ∫ x, ‖partialDeriv q a x • f x‖ ^ 2) ≤
      (C / R ^ 2) * ∫ x, ‖f x‖ ^ 2 := by
  have hi (q : Fin n × Fin 3) : Integrable (fun x => ‖partialDeriv q a x • f x‖ ^ 2) :=
    (ha.memLp_deriv hf q).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ fun q _ => hi q, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun q _ => hi q)
    ((hf.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right
    ((Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => ?_).trans (coreAngle_grad_sq_bound hC R x))
    (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (haD q x) 2

private lemma corePartition_energy {mol : Molecule} (s : State mol n) {C : ℝ}
    (hC : ∀ x : Config n, ∑ q, partialDeriv q coreAngleBase x ^ 2 ≤ C)
    (R : ℝ) :
    let t := s.mul (coreCos_isBoundedSmooth hC R)
      (fun π x => congrArg Real.cos (coreAngle_permute R π x))
    let v := s.mul (coreSin_isBoundedSmooth hC R)
      (fun π x => congrArg Real.sin (coreAngle_permute R π x))
    t.energy + v.energy ≤ s.energy + C / R ^ 2 * s.normSq := by
  intro t v
  let a (i : Fin 2) : Config n → ℝ := if i = 0 then coreCos R else coreSin R
  have ha (i : Fin 2) : IsBoundedSmooth (a i) := by
    by_cases hi : i = 0
    · simpa [a, hi] using coreCos_isBoundedSmooth hC R
    · simpa [a, hi] using coreSin_isBoundedSmooth hC R
  have hPartition (x : Config n) : (∑ i, a i x ^ 2) = 1 := by
    simp [Fin.sum_univ_two, a, coreCos, coreSin]
  have hAbsCos (q : Fin n × Fin 3) (x : Config n) :
      |partialDeriv q (coreCos R) x| ≤ |partialDeriv q (coreAngle R) x| := by
    rw [partialDeriv_coreCos, abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hAbsSin (q : Fin n × Fin 3) (x : Config n) :
      |partialDeriv q (coreSin R) x| ≤ |partialDeriv q (coreAngle R) x| := by
    rw [partialDeriv_coreSin, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hSpin (σ : Spins n) :
      energyForm mol (t.ψ σ) (t.grad σ) + energyForm mol (v.ψ σ) (v.grad σ) ≤
        energyForm mol (s.ψ σ) (s.grad σ) + C / R ^ 2 * ∫ x, ‖s.ψ σ x‖ ^ 2 := by
    have h := (s.hasH1Gradient σ).sum_energyForm_smul (mol := mol) ha hPartition
    simp only [Fin.sum_univ_two, a, ite_true, one_ne_zero, ite_false] at h
    change energyForm mol (t.ψ σ) (t.grad σ) + energyForm mol (v.ψ σ) (v.grad σ) = _ at h
    have h0 := coreCut_gradientCost_le hC (coreCos_isBoundedSmooth hC R) hAbsCos
      (s.hasH1Gradient σ).memLp
    have h1 := coreCut_gradientCost_le hC (coreSin_isBoundedSmooth hC R) hAbsSin
      (s.hasH1Gradient σ).memLp
    rw [h]
    linarith only [h0, h1]
  rw [t.energy_eq, v.energy_eq, s.energy_eq, State.normSq,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun σ _ => hSpin σ

private lemma corePartition_normSq {mol : Molecule} (s : State mol n) {C : ℝ}
    (hC : ∀ x : Config n, ∑ q, partialDeriv q coreAngleBase x ^ 2 ≤ C)
    (R : ℝ) :
    let t := s.mul (coreCos_isBoundedSmooth hC R)
      (fun π x => congrArg Real.cos (coreAngle_permute R π x))
    let v := s.mul (coreSin_isBoundedSmooth hC R)
      (fun π x => congrArg Real.sin (coreAngle_permute R π x))
    t.normSq + v.normSq = s.normSq := by
  intro t v
  rw [State.normSq, State.normSq, State.normSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_add (t.hasH1Gradient σ).integrable_sq (v.hasH1Gradient σ).integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ‖coreCos R x • s.ψ σ x‖ ^ 2 + ‖coreSin R x • s.ψ σ x‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← add_mul, coreCos, coreSin,
    add_comm (Real.cos (coreAngle R x) ^ 2), Real.sin_sq_add_cos_sq, one_mul]

private lemma coreCos_tendsto_normSq {mol : Molecule} (s : State mol n) {C : ℝ}
    (hC : ∀ x : Config n, ∑ q, partialDeriv q coreAngleBase x ^ 2 ≤ C) :
    Tendsto (fun R : ℝ => (s.mul (coreCos_isBoundedSmooth hC R)
      (fun π x => congrArg Real.cos (coreAngle_permute R π x))).normSq) atTop (𝓝 s.normSq) := by
  unfold State.normSq
  refine tendsto_finsetSum Finset.univ fun σ _ => ?_
  change Tendsto (fun R : ℝ => ∫ x, ‖coreCos R x • s.ψ σ x‖ ^ 2) atTop
    (𝓝 (∫ x, ‖s.ψ σ x‖ ^ 2))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖s.ψ σ x‖ ^ 2)
    (.of_forall fun R => ((coreCos_isBoundedSmooth hC R).memLp
      (s.hasH1Gradient σ).memLp).aestronglyMeasurable.norm.pow 2)
    (.of_forall fun R => ae_of_all _ fun x => ?_) (s.hasH1Gradient σ).integrable_sq
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) 2
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (2 * ‖x‖ + 1)).mono fun R hR => ?_)
    have hp : 0 < R := by linarith [norm_nonneg x]
    have hp' : ‖x‖ ≤ R / 2 := by linarith
    change ‖s.ψ σ x‖ ^ 2 = ‖coreCos R x • s.ψ σ x‖ ^ 2
    rw [coreCos_eq_one hp hp', one_smul]

set_option maxHeartbeats 500000 in
/-- A normalized ground state has compact localized cores with at least half
its mass and excess bounded by `C / R²`. Their gradients have the same support. -/
theorem State.exists_localizedCore_excess {mol : Molecule} (s : State mol n) (hs : s.IsGround) :
    ∃ C ≥ (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∃ t : State mol n,
      (1 / 2 : ℝ) ≤ t.normSq ∧ t.excess s.energy ≤ C / R ^ 2 ∧
      ∀ σ x, R < ‖x‖ → t.ψ σ x = 0 ∧ ∀ q, t.grad σ q x = 0 := by
  obtain ⟨C, hC0, hC⟩ := coreAngleBase_grad_sq_bound n
  have hnorm : s.normSq = 1 := hs.1
  obtain ⟨R₁, h₁⟩ := ((coreCos_tendsto_normSq s hC).eventually
    (lt_mem_nhds (b := s.normSq) (by rw [hnorm]; norm_num : (1 / 2 : ℝ) < s.normSq))).exists_forall_of_atTop
  let R₀ := max R₁ 1
  refine ⟨C, hC0, R₀, zero_lt_one.trans_le (le_max_right _ _), fun R hR₀ => ?_⟩
  have hR : 0 < R := (zero_lt_one.trans_le (le_max_right _ _)).trans_le hR₀
  let t := s.mul (coreCos_isBoundedSmooth hC R)
    (fun π x => congrArg Real.cos (coreAngle_permute R π x))
  let v := s.mul (coreSin_isBoundedSmooth hC R)
    (fun π x => congrArg Real.sin (coreAngle_permute R π x))
  have he : t.energy + v.energy ≤ s.energy + C / R ^ 2 := by
    have h := corePartition_energy s hC R
    change t.energy + v.energy ≤ s.energy + C / R ^ 2 * s.normSq at h
    rwa [hnorm, mul_one] at h
  have hm : t.normSq + v.normSq = 1 := (corePartition_normSq s hC R).trans hnorm
  have hv : 0 ≤ v.excess s.energy := v.excess_nonneg hs.2.le
  refine ⟨t, (h₁ R ((le_max_left _ _).trans hR₀)).le, ?_, fun σ x hx => ?_⟩
  · have h := congrArg (s.energy * ·) hm
    rw [mul_add, mul_one] at h
    simp only [State.excess] at hv ⊢
    linarith
  · have hp : coreCos R x = 0 := coreCos_eq_zero hR hx.le
    have hd (q : Fin n × Fin 3) : partialDeriv q (coreCos R) x = 0 :=
      partialDeriv_eq_zero_of_notMem (K := Metric.closedBall (0 : Config n) R)
        Metric.isClosed_closedBall (fun y hy => coreCos_eq_zero hR (by
          have h : ¬ ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
          exact (lt_of_not_ge h).le)) q x
        (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)
    refine ⟨?_, fun q => ?_⟩
    · change coreCos R x • s.ψ σ x = 0
      rw [hp, zero_smul]
    · change coreCos R x • s.grad σ q x + partialDeriv q (coreCos R) x • s.ψ σ x = 0
      simp [hp, hd]


/-- Use a second cutoff that equals one on a neighborhood of the localized
core to keep the smooth approximants inside the required radius. -/
theorem State.exists_smoothCompact_l2Limit_boundedSupport {mol : Molecule} (t : State mol n)
    {r : ℝ} (hr : 0 < r)
    (ht : ∀ σ x, r < ‖x‖ → t.ψ σ x = 0 ∧ ∀ q, t.grad σ q x = 0) :
    ∃ u : ℕ → Spins n → Config n → ℂ, (∀ k σ, IsTest (u k σ)) ∧
      (∀ k, IsAntisymmetric (u k)) ∧ (∀ k σ x, 3 * r < ‖x‖ → u k σ x = 0) ∧
      (∀ σ, L2Limit Set.univ (fun k => u k σ) (t.ψ σ)) ∧
      ∀ σ q, L2Limit Set.univ (fun k => partialDeriv q (u k σ)) (t.grad σ q) := by
  obtain ⟨v, hv, hvAnti, hvL, hvD⟩ := State.exists_smoothCompact_l2Limit t
  obtain ⟨C, _, hC⟩ := coreAngleBase_grad_sq_bound n
  let a := coreCos (n := n) (3 * r)
  have ha := coreCos_isBoundedSmooth hC (3 * r)
  have ha1 (x : Config n) (hx : ‖x‖ ≤ r) : a x = 1 :=
    coreCos_eq_one (by positivity) (by linarith)
  have haD0 (q : Fin n × Fin 3) (x : Config n) (hx : ‖x‖ ≤ r) : partialDeriv q a x = 0 := by
    refine partialDeriv_eq_zero_of_eq_one (V := {y : Config n | ‖y‖ < 3 * r / 2})
      (isOpen_lt continuous_norm continuous_const) (fun y hy => ?_) ?_ q
    · exact coreCos_eq_one (by positivity) hy.le
    · change ‖x‖ < 3 * r / 2
      linarith
  let u (k : ℕ) (σ : Spins n) (x : Config n) := a x • v k σ x
  have ua (k : ℕ) (σ : Spins n) : IsTest (u k σ) := (hv k σ).smul ha.smooth
  have haψ (σ : Spins n) : (fun x => a x • t.ψ σ x) = t.ψ σ := by
    funext x
    by_cases hx : ‖x‖ ≤ r
    · rw [ha1 x hx, one_smul]
    · rw [(ht σ x (lt_of_not_ge hx)).1, smul_zero]
  have haGrad (σ : Spins n) (q : Fin n × Fin 3) :
      (fun x => a x • t.grad σ q x + partialDeriv q a x • t.ψ σ x) = t.grad σ q := by
    funext x
    by_cases hx : ‖x‖ ≤ r
    · rw [ha1 x hx, haD0 q x hx, zero_smul, add_zero, one_smul]
    · obtain ⟨h₁, h₂⟩ := ht σ x (lt_of_not_ge hx)
      rw [h₁, h₂ q, smul_zero, smul_zero, add_zero]
  obtain ⟨M, hM⟩ := ha.bounded
  obtain ⟨D, hD⟩ := ha.bounded_deriv
  refine ⟨u, ua, fun k π σ => ?_, fun k σ x hx => ?_, fun σ => ?_, fun σ q => ?_⟩
  · filter_upwards [hvAnti k π σ] with x hx
    have he : a (permute π x) = a x := congrArg Real.cos (coreAngle_permute (3 * r) π x)
    change a (permute π x) • v k (σ ∘ π) (permute π x) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) * (a x • v k σ x)
    rw [hx, he]
    simp only [Complex.real_smul]
    ring
  · change a x • v k σ x = 0
    rw [show a x = 0 from coreCos_eq_zero (by positivity) hx.le, zero_smul]
  · rw [← haψ σ]
    exact (hvL σ).smul ha.smooth.continuous.aestronglyMeasurable (fun x _ => hM x)
  · have hder (k : ℕ) (x : Config n) :
        partialDeriv q (u k σ) x =
          a x • partialDeriv q (v k σ) x + partialDeriv q a x • v k σ x := by
      exact partialDeriv_smul (ha.smooth.differentiable (by simp) x)
        ((hv k σ).smooth.differentiable (by simp) x) q
    have h0 := (hvD σ q).smul ha.smooth.continuous.aestronglyMeasurable (fun x _ => hM x)
    have h1 := (hvL σ).smul (contDiff_partialDeriv ha.smooth q).continuous.aestronglyMeasurable
      (fun x _ => hD q x)
    have hU : (fun k x => partialDeriv q (u k σ) x) =
        fun k x => a x • partialDeriv q (v k σ) x + partialDeriv q a x • v k σ x := by
      funext k x
      exact hder k x
    change L2Limit Set.univ (fun k x => partialDeriv q (u k σ) x) (t.grad σ q)
    rw [hU, ← haGrad σ q]
    exact h0.add h1


private lemma core_energyForm_test_smul {mol : Molecule} {u : Config n → ℂ}
    (hu : IsTest u) (c : ℝ) :
    energyForm mol (fun x => c • u x) (fun p => partialDeriv p (fun x => c • u x)) =
      c ^ 2 * energyForm mol u (fun p => partialDeriv p u) := by
  have hd (p : Fin n × Fin 3) (x : Config n) :
      partialDeriv p (fun x => c • u x) x = c • partialDeriv p u x := by
    change fderiv ℝ (c • u) x (EuclideanSpace.single p 1) = _
    rw [fderiv_const_smul (hu.smooth.differentiable (by simp) x), smul_apply, partialDeriv]
  unfold energyForm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- Normalize one of the smooth core approximants, retaining a controlled
support radius and any strictly positive energy tolerance. -/
theorem State.exists_normalized_test_boundedSupport {mol : Molecule} (t : State mol n)
    (hm : 0 < t.normSq) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (ht : ∀ σ x, r < ‖x‖ → t.ψ σ x = 0 ∧ ∀ q, t.grad σ q x = 0) :
    ∃ u : Spins n → Config n → ℂ, (∀ σ, IsTest (u σ)) ∧ sectorNormSq u = 1 ∧
      IsAntisymmetric u ∧ (∀ σ x, u σ x ≠ 0 → ‖x‖ ≤ 3 * r) ∧
      (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) < t.energy / t.normSq + ε := by
  obtain ⟨v, hv, hvAnti, hvS, hvL, hvD⟩ :=
    State.exists_smoothCompact_l2Limit_boundedSupport t hr ht
  let m (k : ℕ) := sectorNormSq (v k)
  let E (k : ℕ) := ∑ σ, energyForm mol (v k σ) (fun p => partialDeriv p (v k σ))
  have hM : Tendsto m atTop (𝓝 t.normSq) :=
    tendsto_finsetSum Finset.univ fun σ _ => (hvL σ).tendsto_integral_sq
  have hE : Tendsto E atTop (𝓝 t.energy) :=
    tendsto_finsetSum Finset.univ fun σ _ => tendsto_coulombEnergyForm
      (fun k => (hv k σ).hasH1Gradient) (t.hasH1Gradient σ) (hvL σ) (hvD σ)
  obtain ⟨k, hkM, hkE⟩ := ((hM.eventually (lt_mem_nhds hm)).and
    ((hE.div hM hm.ne').eventually
      (gt_mem_nhds (lt_add_of_pos_right (t.energy / t.normSq) hε)))).exists
  let c : ℝ := (Real.sqrt (m k))⁻¹
  have hc : c ^ 2 = (m k)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hkM.le]
  let u (σ : Spins n) (x : Config n) := c • v k σ x
  refine ⟨u, fun σ => (hv k σ).smul contDiff_const, ?_, fun π σ => ?_,
    fun σ x hx => ?_, ?_⟩
  · simp only [sectorNormSq, u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      ← Finset.mul_sum]
    change c ^ 2 * m k = 1
    rw [hc, inv_mul_cancel₀ hkM.ne']
  · filter_upwards [hvAnti k π σ] with x hx
    change c • v k (σ ∘ π) (permute π x) = ((Equiv.Perm.sign π : ℤ) : ℂ) * (c • v k σ x)
    rw [hx]
    simp only [Complex.real_smul]
    ring
  · exact le_of_not_gt fun hx' => hx (by change c • v k σ x = 0; rw [hvS k σ x hx', smul_zero])
  · have e : (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) = c ^ 2 * E k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change energyForm mol (fun x => c • v k σ x)
        (fun p => partialDeriv p (fun x => c • v k σ x)) = _
      exact core_energyForm_test_smul (hv k σ) c
    rw [e, hc, mul_comm, ← div_eq_mul_inv]
    exact hkE

/-- At any fixed relative core radius, a ground state gives the compact
smooth normalized trial family needed in the strict charged-shell estimate. -/
theorem State.exists_localizedCore_smooth_energy {mol : Molecule} (s : State mol n) (hs : s.IsGround) :
    ∀ δ > 0, ∃ C ≥ (0 : ℝ), ∃ R₀ : ℝ, ∀ R ≥ R₀,
      ∃ u : Spins n → Config n → ℂ, (∀ σ, IsTest (u σ)) ∧ sectorNormSq u = 1 ∧
        IsAntisymmetric u ∧ (∀ σ y, u σ y ≠ 0 → ∀ i, ‖pos y i‖ ≤ δ * R) ∧
        (∑ σ, energyForm mol (u σ) (fun p => partialDeriv p (u σ))) ≤
          s.energy + C / R ^ 2 := by
  intro δ hδ
  obtain ⟨C, hC, r₀, hr₀, hCore⟩ := State.exists_localizedCore_excess s hs
  refine ⟨9 * (2 * C + 1) / δ ^ 2, by positivity, 3 * r₀ / δ, fun R hR => ?_⟩
  let r := δ * R / 3
  have hrr₀ : r₀ ≤ r := by
    have h := (div_le_iff₀ hδ).mp (show 3 * r₀ / δ ≤ R from hR)
    change r₀ ≤ δ * R / 3
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hr : 0 < r := hr₀.trans_le hrr₀
  have hRpos : 0 < R := (show 0 < 3 * r₀ / δ by positivity).trans_le hR
  obtain ⟨t, htM, htE, htS⟩ := hCore r hrr₀
  have hm : 0 < t.normSq := (by norm_num : (0 : ℝ) < 1 / 2).trans_le htM
  obtain ⟨u, hu, huNorm, huAnti, huS, huE⟩ :=
    State.exists_normalized_test_boundedSupport t hm hr (ε := 1 / r ^ 2) (by positivity) htS
  refine ⟨u, hu, huNorm, huAnti, fun σ y hy i => ?_, ?_⟩
  · have h := (norm_pos_le y i).trans (huS σ y hy)
    change ‖pos y i‖ ≤ δ * R
    dsimp only [r] at h
    linarith
  · have hE : t.energy / t.normSq ≤ s.energy + 2 * (C / r ^ 2) := by
      rw [div_le_iff₀ hm]
      simp only [State.excess] at htE
      have hmul := mul_nonneg (show 0 ≤ C / r ^ 2 from by positivity)
        (show 0 ≤ 2 * t.normSq - 1 from by linarith)
      linarith [show (s.energy + 2 * (C / r ^ 2)) * t.normSq =
        s.energy * t.normSq + 2 * (C / r ^ 2) * t.normSq by ring]
    have hscale : 2 * (C / r ^ 2) + 1 / r ^ 2 = (9 * (2 * C + 1) / δ ^ 2) / R ^ 2 := by
      dsimp only [r]
      field_simp
      ring
    linarith

/-- Strict integer Coulomb binding through the neutral range. -/
theorem groundEnergy_strictBinding (mol : Molecule) (n : ℕ) (hZ : (n : ℝ) < mol.totalCharge) :
    groundEnergy mol (n + 1) < groundEnergy mol n := by
  induction n with
  | zero =>
      obtain ⟨s, hs⟩ := exists_normalizedSectorState mol 0
      have h0 : s.IsGround := by
        refine ⟨hs, ?_⟩
        rw [groundEnergy_vacuum]
        simp [State.energy, Molecule.coulombEnergy]
      exact groundEnergy_succ_lt_of_localizedCore h0.2 hZ
        (State.exists_localizedCore_smooth_energy s h0)
  | succ n ih =>
      have hprev : (n : ℝ) < mol.totalCharge :=
        (by exact_mod_cast Nat.lt_succ_self n : (n : ℝ) < ((n + 1 : ℕ) : ℝ)).trans hZ
      obtain ⟨s, hs⟩ := (binding localCompactness mol n (ih hprev)).1
      exact groundEnergy_succ_lt_of_localizedCore hs.2 hZ
        (State.exists_localizedCore_smooth_energy s hs)

end MolecularGround.Fractional
