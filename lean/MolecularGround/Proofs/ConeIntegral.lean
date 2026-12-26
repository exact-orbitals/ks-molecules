module

public import MolecularGround.Analysis.ConeEstimate
public import MolecularGround.Proofs.Exponents

/-!
# A bound for the weighted norm that does not depend on the weight

For `F = coneWeight c R s` and `N = softNorm (x / R)` this file bounds `∫ |e^F Ψ|² / N` by a
constant that does not depend on the parameters `τ < ρ` and `μ` of the weight
(`exists_integral_bound`). It integrates the pointwise estimate of the weight in the weighted
inequality.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {T : ℝ} {mol : Molecule} {E : ℝ}

/-- The weight has bounded derivatives. -/
lemma exists_isTameWeight_coneWeight (c : Config n) {R : ℝ} (hR : R ≠ 0) (s : SoftSlope T) :
    ∃ M, IsTameWeight (coneWeight c R s) M := by
  obtain ⟨B, hB, hb⟩ := SoftSlope.exists_bilaplacian_le n T
  have h1 : ∀ p q : Fin n × Fin 3, ∃ C, ∀ x : Config n, |hessian s.weight p q x| ≤ C := by
    intro p q
    obtain ⟨C, hC⟩ := (SoftSlope.slow_hessian (T := T) 0 p q).2
    refine ⟨|C|, fun x => (hC s x).trans ?_⟩
    calc C * (softNorm x)⁻¹ ≤ |C| * (softNorm x)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (inv_pos.2 (softNorm_pos x)).le
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg C) (inv_le_one_of_one_le₀ (one_le_softNorm x))
  choose C hC using h1
  set G := 2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have hC0 : ∀ p q, 0 ≤ C p q := fun p q => (abs_nonneg _).trans (hC p q 0)
  have hS0 : 0 ≤ ∑ p, ∑ q, C p q :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hC0 p q
  refine ⟨G + |R⁻¹| * (∑ p, ∑ q, C p q) + |R⁻¹ ^ 3| * B, contDiff_coneWeight c R s,
    fun x => ?_, fun p q x => ?_, fun x => ?_⟩
  · simp only [partialDeriv_coneWeight c s hR]
    have := s.sum_gradient_sq_le c (R⁻¹ • x)
    have h2 : 0 ≤ |R⁻¹| * (∑ p, ∑ q, C p q) + |R⁻¹ ^ 3| * B := by positivity
    linarith
  · rw [hessian_coneWeight c s hR, abs_mul]
    have h2 : |hessian s.weight p q (R⁻¹ • x)| ≤ ∑ p, ∑ q, C p q :=
      (hC p q _).trans ((Finset.single_le_sum (fun q _ => hC0 p q) (Finset.mem_univ q)).trans
        (Finset.single_le_sum (f := fun p => ∑ q, C p q)
          (fun p _ => Finset.sum_nonneg fun q _ => hC0 p q) (Finset.mem_univ p)))
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg R⁻¹)
    have h4 : 0 ≤ |R⁻¹ ^ 3| * B := by positivity
    linarith
  · rw [bilaplacian_coneWeight c s hR, abs_mul]
    have h2 : |Δ (Δ s.weight) (R⁻¹ • x)| ≤ B := (hb s _).trans
      (mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ (one_le_softNorm _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (R⁻¹ ^ 3))
    have h4 : 0 ≤ |R⁻¹| * ∑ p, ∑ q, C p q := by positivity
    linarith

/-- The weight `F - ½ log N`. -/
def halfWeight (c : Config n) (R : ℝ) (s : SoftSlope T) (x : Config n) : ℝ :=
  coneWeight c R s x + -(1 / 2) * Real.log (softNorm (R⁻¹ • x))

lemma exp_halfWeight_sq (c : Config n) (R : ℝ) (s : SoftSlope T) (x : Config n) :
    Real.exp (halfWeight c R s x) ^ 2 =
      (softNorm (R⁻¹ • x))⁻¹ * Real.exp (coneWeight c R s x) ^ 2 := by
  have h1 := softNorm_pos (R⁻¹ • x)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_log (inv_pos.2 h1), ← Real.exp_add,
    Real.log_inv, halfWeight]
  congr 1
  push_cast
  ring

lemma contDiff_log_softNorm : ContDiff ℝ ∞ fun x : Config n => Real.log (softNorm x) :=
  contDiff_softNorm.log fun x => (softNorm_pos x).ne'

lemma partialDeriv_log_softNorm (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (fun x : Config n => Real.log (softNorm x)) x =
      (softNorm x)⁻¹ * softUnit p x := by
  have h1 : HasFDerivAt (softNorm : Config n → ℝ) (fderiv ℝ softNorm x) x :=
    (contDiff_softNorm.differentiable (by simp) x).hasFDerivAt
  rw [partialDeriv, (h1.log (softNorm_pos x).ne').fderiv, smul_apply, ← partialDeriv,
    partialDeriv_softNorm, smul_eq_mul]

lemma contDiff_halfWeight (c : Config n) (R : ℝ) (s : SoftSlope T) :
    ContDiff ℝ ∞ (halfWeight c R s) :=
  (contDiff_coneWeight c R s).add
    (contDiff_const.mul (contDiff_comp_smul contDiff_log_softNorm _))

lemma partialDeriv_halfWeight (c : Config n) (R : ℝ) (s : SoftSlope T) (p : Fin n × Fin 3)
    (x : Config n) : partialDeriv p (halfWeight c R s) x = partialDeriv p (coneWeight c R s) x +
      -(1 / 2) * (R⁻¹ * ((softNorm (R⁻¹ • x))⁻¹ * softUnit p (R⁻¹ • x))) := by
  have h1 := contDiff_comp_smul (n := n) contDiff_log_softNorm R⁻¹
  refine (partialDeriv_add ((contDiff_coneWeight c R s).differentiable (by simp) x)
    ((contDiff_const.mul h1).differentiable (by simp) x) p).trans ?_
  rw [partialDeriv_const_mul h1, partialDeriv_comp_smul R⁻¹ (fun x => Real.log (softNorm x)),
    partialDeriv_log_softNorm, smul_eq_mul]

lemma abs_log_term_le {R : ℝ} (hR : 1 ≤ R) (p : Fin n × Fin 3) (x : Config n) :
    (1 / 2 * (R⁻¹ * ((softNorm (R⁻¹ • x))⁻¹ * softUnit p (R⁻¹ • x)))) ^ 2 ≤
      1 / 4 * softUnit p (R⁻¹ • x) ^ 2 := by
  have h1 : R⁻¹ * (softNorm (R⁻¹ • x))⁻¹ ≤ 1 := invNorm_le_one hR x
  have h2 : 0 ≤ R⁻¹ * (softNorm (R⁻¹ • x))⁻¹ := (invNorm_pos (by linarith) x).le
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) h2 h1)
    (sq_nonneg (softUnit p (R⁻¹ • x)))
  calc _ = 1 / 4 * ((R⁻¹ * (softNorm (R⁻¹ • x))⁻¹) ^ 2 * softUnit p (R⁻¹ • x) ^ 2) := by ring
    _ ≤ _ := by linarith

lemma sum_halfWeight_sq_le (c : Config n) {R : ℝ} (hR : 1 ≤ R) (s : SoftSlope T) (x : Config n) :
    ∑ p, partialDeriv p (halfWeight c R s) x ^ 2 ≤ 2 * (2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2) + 1 := by
  have h1 : ∀ p, partialDeriv p (halfWeight c R s) x ^ 2 ≤
      2 * partialDeriv p (coneWeight c R s) x ^ 2 + 1 / 2 * softUnit p (R⁻¹ • x) ^ 2 := by
    intro p
    have h2 := abs_log_term_le hR p x
    rw [partialDeriv_halfWeight]
    nlinarith [sq_nonneg (partialDeriv p (coneWeight c R s) x +
      1 / 2 * (R⁻¹ * ((softNorm (R⁻¹ • x))⁻¹ * softUnit p (R⁻¹ • x))))]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := s.sum_gradient_sq_le c (R⁻¹ • x)
  simp only [← partialDeriv_coneWeight c s (by linarith : R ≠ 0)] at h2
  have h3 := sum_softUnit_sq_le (R⁻¹ • x)
  linarith

/-! ## Energy -/

/-- Hardy's inequality for all electrons and nuclei. -/
lemma HasH1Gradient.integrable_nuclearSum {u : Config n → ℂ} {du : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u du) : Integrable (fun x => nuclearSum mol x * ‖u x‖ ^ 2) ∧
      ∫ x, nuclearSum mol x * ‖u x‖ ^ 2 ≤
        (n * mol.numNuclei * 4) * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
  have h1 := fun j a => h.hardy_nucleus j (mol.position a)
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have e : ∀ x, nuclearSum mol x * ‖u x‖ ^ 2 =
      ∑ j, ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2 := by
    intro x
    simp only [nuclearSum, Finset.sum_mul, norm_smul, mul_pow, norm_inv, norm_norm]
  simp only [e]
  have h2 : ∀ j, Integrable fun x => ∑ a, ‖‖pos x j - mol.position a‖⁻¹ • u x‖ ^ 2 := fun j =>
    integrable_finsetSum _ fun a _ => sq (h1 j a).1
  refine ⟨integrable_finsetSum _ fun j _ => h2 j, ?_⟩
  rw [integral_finsetSum _ fun j _ => h2 j]
  calc _ ≤ ∑ _j : Fin n, ∑ _a : Fin mol.numNuclei, 4 * ∑ i, ∫ x, ‖du i x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [integral_finsetSum _ fun a _ => sq (h1 j a).1]
        exact Finset.sum_le_sum fun a _ => (h1 j a).2
    _ = _ := by simp; ring

/-- The energy estimate for the weight `F - ½ log N`. The constant does not depend on `R` and `s`.
-/
lemma exists_half_energy (mol : Molecule) (E : ℝ) (c : Config n) (T : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ R, 1 ≤ R → ∀ (s : SoftSlope T) (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      IsH2Solution mol E w g → MemLp (fun x => Real.exp (coneWeight c R s x) • w x) 2 volume →
      (∀ p, MemLp (weightedGradient (coneWeight c R s) w g p) 2 volume) →
      MemLp (fun x => Real.exp (halfWeight c R s x) • w x) 2 volume ∧
      Integrable (fun x => nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2) ∧
      ∫ x, nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 ≤
        C * ∫ x, ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 ∧
      Integrable (fun x => (softNorm (R⁻¹ • x))⁻¹ *
        ∑ p, ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2) ∧
      ∫ x, (softNorm (R⁻¹ • x))⁻¹ * ∑ p, ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2 ≤
        C * ∫ x, ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 := by
  obtain ⟨C, hC, h0⟩ := exists_weighted_energy_solution mol n E
    (2 * (2 * ‖c‖ ^ 2 + 2 * (T + 1) ^ 2) + 1)
  refine ⟨n * mol.numNuclei * 4 * C + (2 * C + 1), by positivity,
    fun R hR s w g h hF hdF => ?_⟩
  have hw := h.hasH1Gradient.memLp.aestronglyMeasurable
  have hu : MemLp (fun x => Real.exp (halfWeight c R s x) • w x) 2 volume := by
    refine memLp_exp_of_le (C := 0) (contDiff_halfWeight c R s).continuous hF hw fun x => ?_
    have := Real.log_nonneg (one_le_softNorm (R⁻¹ • x))
    rw [halfWeight]
    linarith
  obtain ⟨h1, h2⟩ := h0 w g h _ (contDiff_halfWeight c R s) (sum_halfWeight_sq_le c hR s) hu
  obtain ⟨h3, h4⟩ := h1.integrable_nuclearSum (mol := mol)
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  set I := ∫ x, ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hcI : 0 ≤ (n : ℝ) * mol.numNuclei * 4 * C * I := by positivity
  have hcI' : 0 ≤ (2 * C + 1) * I := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n : ℝ) * mol.numNuclei * 4)
  have hN : Continuous fun x : Config n => (softNorm (R⁻¹ • x))⁻¹ :=
    (contDiff_comp_smul contDiff_softNorm_inv R⁻¹).continuous
  have iF : Integrable fun x => (softNorm (R⁻¹ • x))⁻¹ *
      ∑ p, ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2 := by
    refine (integrable_finsetSum _ fun p _ => sq (hdF p)).bdd_mul (c := 1)
      hN.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (inv_pos.2 (softNorm_pos _)).le]
    exact inv_le_one_of_one_le₀ (one_le_softNorm _)
  refine ⟨hu, h3, by linarith, iF, ?_⟩
  -- The two weighted gradients.
  have h6 : ∀ x p, (softNorm (R⁻¹ • x))⁻¹ * ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2 ≤
      2 * ‖weightedGradient (halfWeight c R s) w g p x‖ ^ 2 +
        softUnit p (R⁻¹ • x) ^ 2 * ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 := by
    intro x p
    have e1 : (softNorm (R⁻¹ • x))⁻¹ * ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2 =
        ‖Real.exp (halfWeight c R s x) •
          (g p x + partialDeriv p (coneWeight c R s) x • w x)‖ ^ 2 := by
      rw [weightedGradient, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, exp_halfWeight_sq]
      ring
    set t := 1 / 2 * (R⁻¹ * ((softNorm (R⁻¹ • x))⁻¹ * softUnit p (R⁻¹ • x))) with ht
    have e2 : Real.exp (halfWeight c R s x) • (g p x + partialDeriv p (coneWeight c R s) x • w x) =
        weightedGradient (halfWeight c R s) w g p x + t • Real.exp (halfWeight c R s x) • w x := by
      rw [weightedGradient, partialDeriv_halfWeight, ht]
      module
    have h7 := abs_log_term_le hR p x
    have h8 := norm_add_le (weightedGradient (halfWeight c R s) w g p x)
      (t • Real.exp (halfWeight c R s x) • w x)
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h8 2
    rw [norm_smul t, Real.norm_eq_abs] at h9
    have h10 := mul_le_mul_of_nonneg_right h7
      (sq_nonneg ‖Real.exp (halfWeight c R s x) • w x‖)
    rw [← ht, ← sq_abs] at h10
    have h11 : 0 ≤ softUnit p (R⁻¹ • x) ^ 2 * ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 := by
      positivity
    rw [e1, e2]
    nlinarith [sq_nonneg (‖weightedGradient (halfWeight c R s) w g p x‖ -
      |t| * ‖Real.exp (halfWeight c R s x) • w x‖)]
  have h7 : ∀ x, (softNorm (R⁻¹ • x))⁻¹ *
      ∑ p, ‖weightedGradient (coneWeight c R s) w g p x‖ ^ 2 ≤
        2 * ∑ p, ‖weightedGradient (halfWeight c R s) w g p x‖ ^ 2 +
          ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2 := by
    intro x
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun p _ => h6 x p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (sum_softUnit_sq_le _)) _
  have i1 := integrable_finsetSum Finset.univ fun p _ => sq (h1.memLp_gradient p)
  have h8 := integral_mono iF ((i1.const_mul 2).add (sq hu)) h7
  have e3 : ∫ x, (2 * ∑ p, ‖weightedGradient (halfWeight c R s) w g p x‖ ^ 2 +
      ‖Real.exp (halfWeight c R s x) • w x‖ ^ 2) =
      2 * ∑ p, (∫ x, ‖weightedGradient (halfWeight c R s) w g p x‖ ^ 2) + I := by
    rw [integral_add (i1.const_mul 2) (sq hu), integral_const_mul,
      integral_finsetSum _ fun p _ => sq (h1.memLp_gradient p)]
  have h9 := h8.trans_eq e3
  linarith

/-! ## The bound -/

/-- An upper bound of the weight. -/
lemma coneWeight_le (c : Config n) {R : ℝ} (hR : 0 < R) (s : SoftSlope T) (x : Config n) :
    coneWeight c R s x ≤ ⟪c, x⟫_ℝ + s.τ * (‖x‖ + R) + min (s.γ * (‖x‖ + R)) (R * (s.γ * s.μ)) := by
  have h1 : R * softNorm (R⁻¹ • x) ≤ ‖x‖ + R := by
    have h2 := mul_le_mul_of_nonneg_left (softNorm_le (R⁻¹ • x)) hR.le
    rwa [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, mul_add, mul_inv_cancel_left₀ hR.ne',
      mul_one] at h2
  set N := softNorm (R⁻¹ • x) with hN
  have hN0 : 0 < N := softNorm_pos _
  have h3 : N * s.relax (R⁻¹ • x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (s.relax_le (R⁻¹ • x)) hN0.le
    rwa [← hN, mul_inv_cancel₀ hN0.ne'] at this
  have h4 := s.mul_relax_le (R⁻¹ • x)
  have h5 : s.μ * (N * s.relax (R⁻¹ • x)) ≤ N := by
    calc _ = s.μ * s.relax (R⁻¹ • x) * N := by ring
      _ ≤ _ := mul_le_of_le_one_left hN0.le h4
  have h6 : s.μ * (N * s.relax (R⁻¹ • x)) ≤ s.μ := mul_le_of_le_one_right s.μ_pos.le h3
  have h7 := mul_le_mul_of_nonneg_left h1 s.τ_nonneg
  have h8 := mul_le_mul_of_nonneg_left h1 s.γ_nonneg
  have h9 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hR.le s.γ_nonneg)
  have h10 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hR.le s.γ_nonneg)
  have e : coneWeight c R s x = ⟪c, x⟫_ℝ + s.τ * (R * N) +
      R * s.γ * (s.μ * (N * s.relax (R⁻¹ • x))) := by
    rw [coneWeight, SoftSlope.weight]
    ring
  rw [e]
  refine add_le_add (add_le_add_right h7 _) (le_min ?_ ?_) <;> linarith

lemma nuclearSum_exp_integrable {w : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : IsH2Solution mol E w g) {η : Config n}
    (hη : MemLp (fun x => Real.exp ⟪η, x⟫_ℝ • w x) 2 volume) :
    Integrable fun x => (1 + nuclearSum mol x) * (Real.exp ⟪η, x⟫_ℝ ^ 2 * ‖w x‖ ^ 2) := by
  obtain ⟨C, -, h0⟩ := exists_weighted_energy_solution mol n E (‖η‖ ^ 2)
  have h1 := (h0 w g h _ (contDiff_inner_left η) (fun x => by
    simp only [partialDeriv_inner_left]
    exact (EuclideanSpace.real_norm_sq_eq η).ge) hη).1
  have h2 := (memLp_two_iff_integrable_sq_norm hη.aestronglyMeasurable).1 hη
  refine (h2.add (h1.integrable_nuclearSum (mol := mol)).1).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

variable {Ψ : Spins n → Config n → ℂ} {g : Spins n → Fin n × Fin 3 → Config n → ℂ}

/-- **A bound for `∫ |e^F Ψ|² / N` that does not depend on `τ < ρ` and `μ`.** -/
theorem exists_integral_bound (hD : WeightedIdentity) (hΨ : IsAntisymmetric Ψ)
    (hg : ∀ σ, IsH2Solution mol E (Ψ σ) (g σ)) (c : Config n) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    {P : Finset (Config n)} (hP : ∀ η ∈ P, η ∈ exponents Ψ) (h0 : 0 ∈ P)
    (hcov : ∀ x, ¬ IsAway c κ x → ∃ η ∈ P, ⟪c, x⟫_ℝ + (ρ + κ) * ‖x‖ ≤ ⟪η, x⟫_ℝ) :
    ∃ γ, 0 < γ ∧ γ ≤ 1 ∧ ∃ R, 1 ≤ R ∧ ∃ B, ∀ s : SoftSlope ρ, s.γ = γ → ρ / 2 ≤ s.τ →
      (∀ σ, MemLp (fun x => Real.exp (coneWeight c R s x) • Ψ σ x) 2 volume) →
      ∀ σ, MemLp (fun x => Real.exp (halfWeight c R s x) • Ψ σ x) 2 volume ∧
        ∫ x, ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 ≤ B := by
  obtain ⟨C, hC, h1⟩ := exists_cone_bound_away mol c hρ hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_cone_bound mol c ρ
  obtain ⟨C₁, hC₁, h3⟩ := exists_half_energy mol E c ρ
  set a := ρ * κ / 16 with ha
  have ha0 : 0 < a := by positivity
  -- The choice of `γ` and `R`.
  set γ := min (min 1 κ) (a / 4 / (C + 2 * C₁ + 1)) with hγ
  have hγ0 : 0 < γ := lt_min (lt_min one_pos hκ) (by positivity)
  have hγ1 : γ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγκ : γ ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hγa : (C + 2 * C₁) * γ ≤ a / 4 := by
    have h4 : γ * (C + 2 * C₁ + 1) ≤ a / 4 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  set R := 1 + C * (1 + C₁) * (4 / a) with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := by linarith
  have hRi0 : 0 < R⁻¹ := inv_pos.2 hR0
  have hRa : C * (1 + C₁) * R⁻¹ ≤ a / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]
    calc C * (1 + C₁) = a / 4 * (C * (1 + C₁) * (4 / a)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨X, hX⟩ := h1 R hR1
  -- The region without the good bound.
  set C₃ := (‖c‖ + ρ + 1) * |X| + (ρ + 1) * R with hC₃
  have hreg : ∀ s : SoftSlope ρ, s.γ = γ → ∀ x, ¬ (X ≤ ‖x‖ ∧ IsAway c κ x) →
      ∃ η ∈ P, coneWeight c R s x ≤ ⟪η, x⟫_ℝ + C₃ := by
    intro s hs x hx
    have h4 := (coneWeight_le c hR0 s x).trans (add_le_add_right (min_le_left _ _) _)
    rw [hs] at h4
    have h5 : 0 ≤ ‖x‖ + R := by positivity
    have h6 := mul_le_mul_of_nonneg_right s.τ_le h5
    by_cases h7 : IsAway c κ x
    · have h8 : ‖x‖ ≤ |X| := by
        by_contra h9
        push Not at h9
        exact hx ⟨(le_abs_self X).trans h9.le, h7⟩
      refine ⟨0, h0, ?_⟩
      have h9 : ⟪c, x⟫_ℝ ≤ ‖c‖ * ‖x‖ := real_inner_le_norm c x
      have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ ‖c‖ + ρ + 1)
      have h11 := mul_le_mul_of_nonneg_right hγ1 h5
      rw [inner_zero_left, hC₃]
      linarith
    · obtain ⟨η, hη, h8⟩ := hcov x h7
      refine ⟨η, hη, ?_⟩
      have h9 := mul_le_mul_of_nonneg_right hγκ (norm_nonneg x)
      have h10 := mul_le_mul_of_nonneg_right hγ1 hR0.le
      have h11 : 0 ≤ (‖c‖ + ρ + 1) * |X| := by positivity
      rw [hC₃]
      linarith
  -- The integrable bound on this region.
  set K : Config n → ℝ := fun x => (1 + nuclearSum mol x) *
    (Real.exp C₃ ^ 2 * ∑ η ∈ P, Real.exp ⟪η, x⟫_ℝ ^ 2) with hK
  have iK : ∀ σ, Integrable fun x => K x * ‖Ψ σ x‖ ^ 2 := by
    intro σ
    have h4 : Integrable fun x => ∑ η ∈ P, Real.exp C₃ ^ 2 * ((1 + nuclearSum mol x) *
        (Real.exp ⟪η, x⟫_ℝ ^ 2 * ‖Ψ σ x‖ ^ 2)) := integrable_finsetSum _ fun η hη =>
      (nuclearSum_exp_integrable (hg σ) (hP η hη σ)).const_mul _
    refine h4.congr (ae_of_all _ fun x => ?_)
    simp only [hK, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun η _ => by ring
  set J := ∑ σ, ∫ x, K x * ‖Ψ σ x‖ ^ 2 with hJ
  refine ⟨γ, hγ0, hγ1, R, hR1, 2 * R * (a + C₂) * J / a, fun s hs hτ hF => ?_⟩
  obtain ⟨M, htame⟩ := exists_isTameWeight_coneWeight c hR0.ne' s
  have hF1 := fun σ => (weighted_inequality hD (hg σ) htame (hF σ)).1
  have he := fun σ => h3 R hR1 s (Ψ σ) (g σ) (hg σ) (hF σ) (hF1 σ).memLp_gradient
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  set I : Spins n → ℝ := fun σ => ∫ x, ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 with hI
  have hI0 : ∀ σ, 0 ≤ I σ := fun σ => integral_nonneg fun x => sq_nonneg _
  -- The pointwise bound.
  have hpt : ∀ σ x, R⁻¹ * (a - C * γ - C * R⁻¹) * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 -
      R⁻¹ * (C * R⁻¹) * (nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2) -
      (a + C₂) * (K x * ‖Ψ σ x‖ ^ 2) ≤
      (weightPotential (coneWeight c R s) x - nuclearForce mol (coneWeight c R s) x) *
        ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 := by
    intro σ x
    have hS := nuclearSum_nonneg mol x
    have hV0 := (invNorm_pos hR0 x).le
    have hV1 := invNorm_le_one hR1 x
    have e1 : R⁻¹ * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 =
        invNorm R x * ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 := by
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, exp_halfWeight_sq, invNorm]
      ring
    have e2 : R⁻¹ * (a - C * γ - C * R⁻¹) * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 -
        R⁻¹ * (C * R⁻¹) * (nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2) =
        (a - C * γ - C * R⁻¹ * (1 + nuclearSum mol x)) * invNorm R x *
          ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 := by
      linear_combination (a - C * γ - C * R⁻¹ * (1 + nuclearSum mol x)) * e1
    have hKx : 0 ≤ K x * ‖Ψ σ x‖ ^ 2 := by
      simp only [hK]
      positivity
    rw [e2]
    by_cases hx : X ≤ ‖x‖ ∧ IsAway c κ x
    · have h4 := hX s hτ x hx.1 hx.2
      rw [hs] at h4
      have h5 := mul_le_mul_of_nonneg_right h4
        (sq_nonneg ‖Real.exp (coneWeight c R s x) • Ψ σ x‖)
      have h6 : 0 ≤ (a + C₂) * (K x * ‖Ψ σ x‖ ^ 2) := by positivity
      linarith
    · obtain ⟨η, hη, h4⟩ := hreg s hs x hx
      have h5 : Real.exp (coneWeight c R s x) ^ 2 ≤
          Real.exp C₃ ^ 2 * ∑ η ∈ P, Real.exp ⟪η, x⟫_ℝ ^ 2 := by
        have h6 : Real.exp (coneWeight c R s x) ≤ Real.exp C₃ * Real.exp ⟪η, x⟫_ℝ := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        refine (pow_le_pow_left₀ (Real.exp_pos _).le h6 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun η => Real.exp ⟪η, x⟫_ℝ ^ 2) (fun _ _ => sq_nonneg _) hη) (sq_nonneg _)
      have h6 : (1 + nuclearSum mol x) * ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 ≤
          K x * ‖Ψ σ x‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by linarith))
          (sq_nonneg _)
      have h7 := mul_le_mul_of_nonneg_right (h2 R hR1 s x)
        (sq_nonneg ‖Real.exp (coneWeight c R s x) • Ψ σ x‖)
      have h8 : (a - C * γ - C * R⁻¹ * (1 + nuclearSum mol x)) * invNorm R x ≤
          a * (1 + nuclearSum mol x) := by
        have h9 : a - C * γ - C * R⁻¹ * (1 + nuclearSum mol x) ≤ a := by
          have h10 : 0 ≤ C * γ + C * R⁻¹ * (1 + nuclearSum mol x) := by positivity
          linarith
        have h10 := mul_le_mul_of_nonneg_right h9 hV0
        have h11 := mul_le_mul_of_nonneg_left hV1 ha0.le
        have h12 := mul_nonneg ha0.le hS
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8
        (sq_nonneg ‖Real.exp (coneWeight c R s x) • Ψ σ x‖)
      have h10 := mul_le_mul_of_nonneg_left h6 (add_nonneg ha0.le hC₂)
      linarith
  -- Integration.
  have hint : ∀ σ, R⁻¹ * (a - C * γ - C * R⁻¹) * I σ - R⁻¹ * (C * R⁻¹) * (C₁ * I σ) -
      (a + C₂) * (∫ x, K x * ‖Ψ σ x‖ ^ 2) - 2 * γ * R⁻¹ * (C₁ * I σ) ≤
      (∫ x, hessianForm (coneWeight c R s) x
        fun i => weightedGradient (coneWeight c R s) (Ψ σ) (g σ) i x) +
      ∫ x, (weightPotential (coneWeight c R s) x - nuclearForce mol (coneWeight c R s) x) *
        ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 := by
    intro σ
    obtain ⟨u1, u2, u3, u4, u5⟩ := he σ
    have i1 : Integrable fun x => (weightPotential (coneWeight c R s) x -
        nuclearForce mol (coneWeight c R s) x) *
          ‖Real.exp (coneWeight c R s x) • Ψ σ x‖ ^ 2 := by
      simp only [sub_mul]
      exact (htame.integrable_weightPotential (hF σ)).sub (htame.integrable_nuclearForce (hF1 σ))
    have i2 : Integrable fun x => R⁻¹ * (a - C * γ - C * R⁻¹) *
        ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 -
        R⁻¹ * (C * R⁻¹) * (nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2) :=
      ((sq u1).const_mul _).sub (u2.const_mul _)
    have h4 := integral_mono (i2.sub ((iK σ).const_mul (a + C₂))) i1 (hpt σ)
    have e1 : ∫ x, (R⁻¹ * (a - C * γ - C * R⁻¹) *
        ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2 -
        R⁻¹ * (C * R⁻¹) * (nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2) -
        (a + C₂) * (K x * ‖Ψ σ x‖ ^ 2)) = R⁻¹ * (a - C * γ - C * R⁻¹) * I σ -
        R⁻¹ * (C * R⁻¹) *
          (∫ x, nuclearSum mol x * ‖Real.exp (halfWeight c R s x) • Ψ σ x‖ ^ 2) -
        (a + C₂) * ∫ x, K x * ‖Ψ σ x‖ ^ 2 := by
      rw [integral_sub i2 ((iK σ).const_mul _), integral_sub ((sq u1).const_mul _)
        (u2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    have h5 := e1.symm.trans_le h4
    have h6 : -(2 * γ * R⁻¹ * ∫ x, (softNorm (R⁻¹ • x))⁻¹ *
        ∑ p, ‖weightedGradient (coneWeight c R s) (Ψ σ) (g σ) p x‖ ^ 2) ≤
        ∫ x, hessianForm (coneWeight c R s) x
          fun i => weightedGradient (coneWeight c R s) (Ψ σ) (g σ) i x := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono (u4.const_mul _).neg
        (htame.integrable_hessianForm (hF1 σ).memLp_gradient) fun x => ?_
      have h7 := le_hessianForm_coneWeight c hR0 s x
        fun i => weightedGradient (coneWeight c R s) (Ψ σ) (g σ) i x
      rw [hs] at h7
      refine le_trans (le_of_eq ?_) h7
      ring
    have h7 := mul_le_mul_of_nonneg_left u5 (by positivity : 0 ≤ 2 * γ * R⁻¹)
    have h8 := mul_le_mul_of_nonneg_left u3 (by positivity : 0 ≤ R⁻¹ * (C * R⁻¹))
    linarith
  have hsum := (Finset.sum_le_sum fun σ _ => hint σ).trans (weighted_inequality_sum hD hΨ hg htame
    hF fun j k x _ => pairPush_coneWeight_nonneg c hR0 s j k x)
  have e1 : ∑ σ, (R⁻¹ * (a - C * γ - C * R⁻¹) * I σ - R⁻¹ * (C * R⁻¹) * (C₁ * I σ) -
      (a + C₂) * (∫ x, K x * ‖Ψ σ x‖ ^ 2) - 2 * γ * R⁻¹ * (C₁ * I σ)) =
      R⁻¹ * (a - (C + 2 * C₁) * γ - C * (1 + C₁) * R⁻¹) * ∑ σ, I σ - (a + C₂) * J := by
    rw [hJ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [e1] at hsum
  have hS0 : 0 ≤ ∑ σ, I σ := Finset.sum_nonneg fun σ _ => hI0 σ
  have h4 : R⁻¹ * (a / 2) * ∑ σ, I σ ≤ (a + C₂) * J := by
    have h5 : R⁻¹ * (a / 2) * ∑ σ, I σ ≤
        R⁻¹ * (a - (C + 2 * C₁) * γ - C * (1 + C₁) * R⁻¹) * ∑ σ, I σ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hRi0.le) hS0
      linarith
    linarith
  intro σ
  refine ⟨(he σ).1, (Finset.single_le_sum (fun σ _ => hI0 σ) (Finset.mem_univ σ)).trans ?_⟩
  rw [le_div_iff₀ ha0]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * R)
  calc _ = 2 * R * (R⁻¹ * (a / 2) * ∑ σ, I σ) := by field_simp
    _ ≤ _ := h5
    _ = _ := by ring

end MolecularGround
