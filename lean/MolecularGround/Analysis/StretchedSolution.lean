module

public import MolecularGround.Analysis.CoordinateChange
public import MolecularGround.Analysis.MinimizerEquation
public import MolecularGround.Analysis.CurveCoulomb
public import MolecularGround.Analysis.WeightedForm

/-!
# An eigenvector in new coordinates, with a weight

The weight is `e^F` with `F = r √(1 + |x|²)` (`roundLength`). If `Ψ` is an eigenvector that decays
faster than `e^{-F}`, and `Φ` changes every coordinate by a bounded amount, then `e^F Ψ(Φ x)` is in
`H¹`, and its field solves the equation of the matrix `formMatrix`
(`IsStretch.inner_matrixOperator_eq_zero`).
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

section Length

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The smooth function `√(1 + |x|²)`. -/
def roundLength (x : EuclideanSpace ℝ ι) : ℝ := √(1 + ‖x‖ ^ 2)

omit [DecidableEq ι] in
lemma contDiff_roundLength : ContDiff ℝ ∞ (roundLength : EuclideanSpace ℝ ι → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

omit [DecidableEq ι] in
lemma roundLength_pos (x : EuclideanSpace ℝ ι) : 0 < roundLength x :=
  Real.sqrt_pos.2 (by positivity)

omit [DecidableEq ι] in
lemma norm_le_roundLength (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ roundLength x :=
  Real.le_sqrt_of_sq_le (by linarith)

omit [DecidableEq ι] in
lemma roundLength_le (x : EuclideanSpace ℝ ι) : roundLength x ≤ 1 + ‖x‖ := by
  rw [roundLength, Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

omit [DecidableEq ι] in
lemma roundLength_le_add (x y : EuclideanSpace ℝ ι) : roundLength x ≤ roundLength y + ‖x - y‖ := by
  have h0 := roundLength_pos y
  have h1 : roundLength y ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 := norm_le_roundLength y
  have h3 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    simpa using norm_add_le y (x - y)
  rw [roundLength, Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y),
    pow_le_pow_left₀ (norm_nonneg x) h3 2]

lemma partialDeriv_roundLength (p : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv p roundLength x = x p / roundLength x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 := h1.sqrt (by positivity)
  rw [partialDeriv]
  change fderiv ℝ (fun x : EuclideanSpace ℝ ι => √(1 + ‖x‖ ^ 2)) x _ = _
  rw [h2.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, roundLength]
  field_simp
  simp

lemma sum_partialDeriv_roundLength_sq_le (x : EuclideanSpace ℝ ι) :
    ∑ p, partialDeriv p roundLength x ^ 2 ≤ 1 := by
  have h1 : roundLength x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0 := roundLength_pos x
  simp only [partialDeriv_roundLength, div_pow]
  rw [← Finset.sum_div, div_le_one (by positivity), h1, EuclideanSpace.norm_sq_eq]
  simp

lemma abs_partialDeriv_roundLength_le (p : ι) (x : EuclideanSpace ℝ ι) :
    |partialDeriv p roundLength x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (f := fun p => partialDeriv p roundLength x ^ 2)
    (fun p _ => sq_nonneg _) (Finset.mem_univ p)).trans (sum_partialDeriv_roundLength_sq_le x)

end Length

lemma contDiff_mul_roundLength {n : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ fun x : Config n => r * roundLength x :=
  contDiff_const.mul contDiff_roundLength

lemma partialDeriv_mul_roundLength {n : ℕ} (r : ℝ) (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p (fun x => r * roundLength x) x = r * partialDeriv p roundLength x :=
  partialDeriv_const_mul contDiff_roundLength r p x

lemma abs_partialDeriv_mul_roundLength_le {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (p : Fin n × Fin 3)
    (x : Config n) : |partialDeriv p (fun x => r * roundLength x) x| ≤ r := by
  rw [partialDeriv_mul_roundLength, abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (abs_partialDeriv_roundLength_le p x)

/-- The derivative of the weight is a bounded factor. -/
lemma memLp_partialDeriv_mul_roundLength {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (p : Fin n × Fin 3)
    {f : Config n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x => partialDeriv p (fun x => r * roundLength x) x • f x) 2 volume :=
  memLp_smul_of_bounded
    (contDiff_partialDeriv (contDiff_mul_roundLength r) p).continuous.aestronglyMeasurable
    (abs_partialDeriv_mul_roundLength_le hr p) hf

variable {mol : Molecule} {n : ℕ} {E D r : ℝ} {Ψ : Config n → ℂ}

/-- The gradient of a localized solution decays at the same rates as the solution. -/
lemma IsLocalizedSolution.exists_gradient (h : IsLocalizedSolution mol E Ψ)
    (hD : ∀ r < D, MemLp (fun x => Real.exp (r * ‖x‖) • Ψ x) 2 volume) :
    ∃ g, HasH1Gradient Ψ g ∧ ∀ r, 0 ≤ r → r < D →
      MemLp (fun x => Real.exp (r * roundLength x) • Ψ x) 2 volume ∧
      ∀ p, MemLp (fun x => Real.exp (r * roundLength x) • g p x) 2 volume := by
  obtain ⟨g, hg⟩ := h.exists_isH2Solution
  refine ⟨g, hg.hasH1Gradient, fun r hr hrD => ?_⟩
  obtain ⟨C, -, hC⟩ := exists_weighted_energy mol n E (r ^ 2)
  have hF := contDiff_mul_roundLength (n := n) r
  have h1 : MemLp (fun x => Real.exp (r * roundLength x) • Ψ x) 2 volume := by
    refine ((hD r hrD).const_smul (Real.exp r)).mono
      ((Real.continuous_exp.comp hF.continuous).aestronglyMeasurable.smul
        hg.hasH1Gradient.memLp.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Pi.smul_apply, smul_smul, ← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith [roundLength_le x]
  have h2 : ∀ x, mol.shifted E Ψ (fun x => (2 * (mol.coulombEnergy x - E)) • Ψ x) x = 0 := by
    intro x
    simp only [Molecule.shifted]
    module
  have h3 := (hC Ψ _ g hg _ hF (fun x _ => by
    simp only [partialDeriv_mul_roundLength, mul_pow]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg r) (sum_partialDeriv_roundLength_sq_le x)) h1
    (by simp only [h2, smul_zero]; exact MemLp.zero')).1
  refine ⟨h1, fun p => ?_⟩
  have h4 := memLp_partialDeriv_mul_roundLength hr p h1
  refine ((h3.memLp_gradient p).sub h4).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, weightedGradient]
  module

section Stretched

variable {H : ℝ → ℝ} {B : ℝ} {g : Fin n × Fin 3 → Config n → ℂ}

/-- The decay is kept if every coordinate changes by a bounded amount. -/
lemma IsStretch.memLp_exp (h : IsStretch H) (hB : ∀ s, |H s - s| ≤ B) (hr : 0 ≤ r)
    {f : Config n → ℂ} (hf : MemLp (fun x => Real.exp (r * roundLength x) • f x) 2 volume) :
    MemLp (fun x => Real.exp (r * roundLength x) • f (stretchAll H x)) 2 volume := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have he : ∀ a : ℝ, Continuous fun x : Config n => Real.exp (a * roundLength x) := fun a =>
    Real.continuous_exp.comp (continuous_const.mul contDiff_roundLength.continuous)
  have hm : AEStronglyMeasurable (fun x => f (stretchAll H x)) volume := by
    have h1 : AEStronglyMeasurable f volume := by
      refine ((he (-r)).aestronglyMeasurable.smul hf.aestronglyMeasurable).congr
        (ae_of_all _ fun x => ?_)
      simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
      rw [show -r * roundLength x + r * roundLength x = 0 by ring, Real.exp_zero, one_smul]
    exact h1.comp_quasiMeasurePreserving h.quasiMeasurePreserving
  set S : ℝ := √(Fintype.card (Fin n × Fin 3) * B ^ 2) with hS
  refine ((h.memLp_comp hf).const_smul (Real.exp (r * S))).mono
    ((he r).aestronglyMeasurable.smul hm) (ae_of_all _ fun x => ?_)
  rw [Pi.smul_apply, smul_smul, ← Real.exp_add, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((roundLength_le_add x (stretchAll H x)).trans ?_) hr
  rw [add_comm]
  refine add_le_add_left ?_ _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.card, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_
  rw [PiLp.sub_apply, stretchAll_apply, Real.norm_eq_abs, abs_sub_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2

/-- The gradient of `Ψ(Φ x)`. -/
def stretchedGradient (H : ℝ → ℝ) (g : Fin n × Fin 3 → Config n → ℂ) (p : Fin n × Fin 3)
    (x : Config n) : ℂ :=
  deriv H (x p) • g p (stretchAll H x)

/-- `e^F Ψ(Φ x)` is in `H¹`. -/
lemma IsStretch.hasH1Gradient_weighted (h : IsStretch H) (hB : ∀ s, |H s - s| ≤ B) (hr : 0 ≤ r)
    (hg : HasH1Gradient Ψ g) (hf : MemLp (fun x => Real.exp (r * roundLength x) • Ψ x) 2 volume)
    (hfg : ∀ p, MemLp (fun x => Real.exp (r * roundLength x) • g p x) 2 volume) :
    HasH1Gradient (fun x => Real.exp (r * roundLength x) • Ψ (stretchAll H x))
      (weightedGradient (fun x => r * roundLength x) (fun x => Ψ (stretchAll H x))
        (stretchedGradient H g)) := by
  have hF := contDiff_mul_roundLength (n := n) r
  have hH := (contDiff_infty_iff_deriv.1 h.smooth).2
  have h1 := h.memLp_exp hB hr hf
  have h2 : ∀ p, MemLp (fun x => Real.exp (r * roundLength x) • stretchedGradient H g p x) 2
      volume := fun p => by
    refine ((h.memLp_exp hB hr (hfg p)).const_smul (2 : ℝ)).mono
      (((contDiff_coordinate hH p).continuous.aestronglyMeasurable.smul
        (h.memLp_exp hB hr (hfg p)).aestronglyMeasurable).congr (ae_of_all _ fun x => ?_))
      (ae_of_all _ fun x => ?_)
    · simp only [stretchedGradient, Pi.smul_apply']
      module
    · rw [stretchedGradient, smul_comm, Pi.smul_apply, norm_smul, norm_smul (2 : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (h.pos _).le, Real.norm_of_nonneg (by norm_num)]
      exact h.le_two _
  refine ⟨h1, fun p => ((h2 p).add (memLp_partialDeriv_mul_roundLength hr p h1)).ae_eq
    (ae_of_all _ fun x => ?_), ?_⟩
  · simp only [Pi.add_apply, weightedGradient]
    module
  · have hc := hH.continuous
    have h4 : HasH1Gradient (fun x => Ψ (stretchAll H x)) (stretchedGradient H g) :=
      ⟨h.memLp_comp hg.memLp, fun p =>
        ((h.memLp_comp (hg.memLp_gradient p)).const_smul (2 : ℝ)).mono
        ((contDiff_coordinate hH p).continuous.aestronglyMeasurable.smul
          (h.memLp_comp (hg.memLp_gradient p)).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [stretchedGradient, Pi.smul_apply, norm_smul, norm_smul (2 : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_of_nonneg (h.pos _).le, Real.norm_of_nonneg (by norm_num)]
        exact h.le_two _), hg.weak.stretchAll h⟩
    have h5 := h4.weak_smul (a := fun x => Real.exp (r * roundLength x)) hF.exp
    intro η hη p
    rw [h5 η hη p]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [weightedGradient]
    rw [partialDeriv_exp (hF.differentiable (by simp) x)]
    module

/-- **The equation of the field with the weight.** -/
theorem IsStretch.inner_matrixOperator_eq_zero (h : IsStretch H)
    (hg : HasH1Gradient Ψ g) (heq : ∀ η : Config n → ℝ, IsTest η →
      ∫ x, (mol.hamiltonian η x - E * η x) • Ψ x = 0)
    {q : Config n → ℝ} {C : ℝ} (hq : IsHardyWeight q C) {w : Config n → ℂ}
    (hw : ∀ x, w x * q x = mol.coulombEnergy (stretchAll H x))
    {M : Lp (Option (Option (Fin n × Fin 3)) → Option (Option (Fin n × Fin 3)) → ℂ) ⊤
      (volume : Measure (Config n))}
    (hM : M =ᵐ[volume] fun x => formMatrix (fun p => (((deriv H (x p) : ℝ) : ℂ) ^ 2)⁻¹)
      (fun p => ((deriv (deriv H) (x p) : ℝ) : ℂ) / deriv H (x p))
      (fun p => partialDeriv p (fun x => r * roundLength x) x) (w x) E)
    {v : JetField (Fin n × Fin 3)}
    (hv : v =ᵐ[volume] fun x => jetPoint (q x • Real.exp (r * roundLength x) • Ψ (stretchAll H x))
      (Real.exp (r * roundLength x) • Ψ (stretchAll H x))
      fun p => weightedGradient (fun x => r * roundLength x) (fun x => Ψ (stretchAll H x))
        (stretchedGradient H g) p x)
    {S : Set (Config n)} {φ : JetField (Fin n × Fin 3)} (hφ : φ ∈ jetSpace q S) :
    ⟪φ, matrixOperator M v⟫_ℂ = 0 := by
  have hF := contDiff_mul_roundLength (n := n) r
  refine inner_eq_zero_of_isTest hq (fun η hη => ?_) hφ
  have hη' : IsTest fun x => Real.exp (r * roundLength x) * η x :=
    ⟨hF.exp.mul hη.smooth, hη.compact.mul_left⟩
  have h1 := h.equation (w := fun x => mol.coulombEnergy x - E) (f := Ψ) (g := g)
    (fun ζ hζ => ((hg.integral_hamiltonian mol E hζ).2.2.symm.trans (heq ζ hζ))) hη'
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [matrixOperator_ae M v, hM, hv] with x h2 h3 h4
  have h5 := sum_formMatrix (fun p => (((deriv H (x p) : ℝ) : ℂ) ^ 2)⁻¹)
    (fun p => ((deriv (deriv H) (x p) : ℝ) : ℂ) / deriv H (x p))
    (fun p => partialDeriv p (fun x => r * roundLength x) x) (w x) E
    (jetPoint (q x * η x : ℝ) (η x) fun p => ((partialDeriv p η x : ℝ) : ℂ)) (v x)
  have h0 : ∀ G : Option (Option (Fin n × Fin 3)) → ℂ, ∑ i, G i =
      G none + (G (some none) + ∑ p, G (some (some p))) := fun G => by
    rw [Fintype.sum_option, Fintype.sum_option]
  rw [h0] at h5
  simp only [jetPoint_none, jetPoint_some_none, jetPoint_some_some, RCLike.star_def,
    Complex.conj_ofReal] at h5
  simp only [h2, matrixAction_apply, h3]
  refine Eq.trans ?_ (h5.trans ?_)
  · push_cast
    ring
  · have h6 : ∀ p, v x (some (some p)) = weightedGradient (fun x => r * roundLength x)
        (fun x => Ψ (stretchAll H x)) (stretchedGradient H g) p x := fun p => by
      rw [h4, jetPoint_some_some]
    have h7 : v x (some none) = Real.exp (r * roundLength x) • Ψ (stretchAll H x) := by
      rw [h4, jetPoint_some_none]
    have h8 : v x none = q x • Real.exp (r * roundLength x) • Ψ (stretchAll H x) := by
      rw [h4, jetPoint_none]
    simp only [h6, h7, h8]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      have h9 : partialDeriv p (fun x => Real.exp (r * roundLength x) * η x) x =
          Real.exp (r * roundLength x) * (partialDeriv p η x +
            partialDeriv p (fun x => r * roundLength x) x * η x) := by
        rw [partialDeriv_mul (hF.exp.differentiable (by simp) x)
          (hη.smooth.differentiable (by simp) x), partialDeriv_exp (hF.differentiable (by simp) x)]
        ring
      have h10 : ((deriv H (x p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos _).ne'
      rw [h9]
      simp only [weightedGradient, stretchedGradient, Complex.real_smul]
      push_cast
      field_simp
      ring
    · simp only [Complex.real_smul]
      push_cast
      linear_combination (η x * Complex.exp (r * roundLength x) * Ψ (stretchAll H x) : ℂ) * hw x

end Stretched

end MolecularGround
