module

public import MolecularGround.Analysis.RegionEquation
public import MolecularGround.Analysis.TurnedForm

/-!
# A weighted estimate for solutions in a region

A solution of an equation with the coefficients of turned coordinates is multiplied by
`e^{D R - γ e f}` and integrated against a decreasing weight `e^{-λ}`. Where the errors of
`re_turnedForm_ge` are small, the integral against the gain is at most the integral over the set
where the cutoff varies (`IsRegionSolution.lintegral_weight_le`).
-/

open MeasureTheory Set Topology
open scoped ENNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

/-- A function with integral zero does not enter the comparison of two integrals. -/
lemma lintegral_le_of_integral_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} {J : X → ℝ}
    (hJ : Integrable J μ) (h0 : ∫ x, J x ∂μ = 0) {u w : X → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, u x ≤ J x + w x) :
    ∫⁻ x, ENNReal.ofReal (u x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
  have hf : ∀ {F : X → ℝ}, Integrable F μ → ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≠ ⊤ := fun hF =>
    ((lintegral_mono fun x => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)).trans_lt hF.2).ne
  have h1 : ∫⁻ x, ENNReal.ofReal (J x) ∂μ = ∫⁻ x, ENNReal.ofReal (-J x) ∂μ := by
    have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hJ
    rw [h0, eq_comm, sub_eq_zero] at h2
    exact (ENNReal.toReal_eq_toReal_iff' (hf hJ) (hf hJ.neg)).1 h2
  have h3 : ∀ x, ENNReal.ofReal (u x) + ENNReal.ofReal (-J x) ≤
      ENNReal.ofReal (J x) + ENNReal.ofReal (w x) := fun x => by
    rcases le_total 0 (J x) with hx | hx
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -J x ≤ 0), add_zero,
        ← ENNReal.ofReal_add hx (hw x)]
      exact ENNReal.ofReal_le_ofReal (h x)
    · rw [ENNReal.ofReal_of_nonpos hx, zero_add]
      refine (add_comm _ _).trans_le ?_
      rw [← ENNReal.ofReal_add (by linarith) (hu x)]
      exact ENNReal.ofReal_le_ofReal (by linarith [h x])
  have h4 := lintegral_mono (μ := μ) h3
  have h5 : AEMeasurable (fun x => ENNReal.ofReal (-J x)) μ :=
    hJ.neg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_add_right' _ h5,
    lintegral_add_left' hJ.aestronglyMeasurable.aemeasurable.ennreal_ofReal, h1, add_comm] at h4
  exact (ENNReal.add_le_add_iff_left (hf hJ.neg)).1 h4

section Derivatives

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : EuclideanSpace ℝ ι}

lemma hasDerivAt_partialDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ ι → F} (hf : DifferentiableAt ℝ f x) (p : ι) :
    HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single p 1)) (partialDeriv p f x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single p (1 : ℝ))
      (EuclideanSpace.single p 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- A partial derivative from the derivative along the coordinate line. -/
lemma partialDeriv_eq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ ι → F} (hf : DifferentiableAt ℝ f x) {p : ι} {f' : F}
    (h : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single p 1)) f' 0) :
    partialDeriv p f x = f' :=
  (hasDerivAt_partialDeriv hf p).unique h

end Derivatives

section Weight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Set (EuclideanSpace ℝ ι)}
  {a : ι → ℂ} {U ψ : EuclideanSpace ℝ ι → ℂ} {g : ι → EuclideanSpace ℝ ι → ℂ}
  {e : ℂ} {ϑ δ D γ : ℝ} {R P : EuclideanSpace ℝ ι → ℂ} {f lam χ : EuclideanSpace ℝ ι → ℝ}

/-- The cutoff factor in front of the conjugate solution. -/
def weightFactor (D γ : ℝ) (e : ℂ) (R P : EuclideanSpace ℝ ι → ℂ)
    (f lam χ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℂ :=
  (χ x : ℂ) ^ 2 * (P x * Complex.exp ((D * R x - γ * e * f x) + conj (D * R x - γ * e * f x) -
    lam x))

omit [DecidableEq ι] in
lemma isTest_weightFactor (hΩ : IsOpen Ω) (hR : ContDiffOn ℝ ∞ R Ω) (hP : ContDiffOn ℝ ∞ P Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hl : ContDiffOn ℝ ∞ lam Ω) (hχ : IsTest χ) (hs : tsupport χ ⊆ Ω) :
    IsTest (weightFactor D γ e R P f lam χ) ∧
      tsupport (weightFactor D γ e R P f lam χ) ⊆ tsupport χ := by
  have h0 : ∀ x ∉ tsupport χ, weightFactor D γ e R P f lam χ x = 0 := fun x hx => by
    simp [weightFactor, image_eq_zero_of_notMem_tsupport hx]
  have h1 : tsupport (weightFactor D γ e R P f lam χ) ⊆ tsupport χ :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) (isClosed_tsupport χ)
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩, h1⟩
  · by_cases hx : x ∈ tsupport χ
    · have hn := hΩ.mem_nhds (hs hx)
      have c1 : ∀ {F : EuclideanSpace ℝ ι → ℝ}, ContDiffAt ℝ ∞ F x →
          ContDiffAt ℝ ∞ (fun y => (F y : ℂ)) x := fun hF =>
        Complex.ofRealCLM.contDiff.contDiffAt.comp x hF
      have c2 : ContDiffAt ℝ ∞ (fun y => (D : ℂ) * R y - γ * e * f y) x :=
        (contDiffAt_const.mul (hR.contDiffAt hn)).sub (contDiffAt_const.mul (c1 (hf.contDiffAt hn)))
      have c3 : ContDiffAt ℝ ∞ (fun y => conj ((D : ℂ) * R y - γ * e * f y)) x :=
        Complex.conjCLE.contDiff.contDiffAt.comp x c2
      exact ((c1 hχ.smooth.contDiffAt).pow 2).mul ((hP.contDiffAt hn).mul
        ((c2.add c3).sub (c1 (hl.contDiffAt hn))).cexp)
    · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy using h0 y hy
  · exact hχ.compact.of_isClosed_subset (isClosed_tsupport _) h1

lemma partialDeriv_weightFactor {x : EuclideanSpace ℝ ι} (hR : DifferentiableAt ℝ R x)
    (hP : DifferentiableAt ℝ P x) (hf : DifferentiableAt ℝ f x) (hl : DifferentiableAt ℝ lam x)
    (hχ : DifferentiableAt ℝ χ x)
    (hm : DifferentiableAt ℝ (weightFactor D γ e R P f lam χ) x) (p : ι) :
    partialDeriv p (weightFactor D γ e R P f lam χ) x =
      (2 * χ x * partialDeriv p χ x * P x + (χ x : ℂ) ^ 2 * partialDeriv p P x +
        (χ x : ℂ) ^ 2 * P x * ((D * partialDeriv p R x - γ * e * partialDeriv p f x) +
          conj (D * partialDeriv p R x - γ * e * partialDeriv p f x) - partialDeriv p lam x)) *
      Complex.exp ((D * R x - γ * e * f x) + conj (D * R x - γ * e * f x) - lam x) := by
  refine partialDeriv_eq_of_hasDerivAt hm ?_
  have d1 := hasDerivAt_partialDeriv hR p
  have d2 := hasDerivAt_partialDeriv hP p
  have d3 := (hasDerivAt_partialDeriv hf p).ofReal_comp
  have d4 := (hasDerivAt_partialDeriv hl p).ofReal_comp
  have d5 := (hasDerivAt_partialDeriv hχ p).ofReal_comp
  have d6 := (d1.const_mul (D : ℂ)).sub (d3.const_mul (γ * e))
  have d7 := (d5.pow 2).mul (d2.mul ((d6.add d6.star).sub d4).cexp)
  refine d7.congr_deriv ?_
  simp
  ring

omit [DecidableEq ι] in
/-- The integrand of the equation is that of `re_turnedForm_ge`, up to the weight. -/
lemma weighted_integrand_eq {a g dR dP : ι → ℂ} {df dl dχ : ι → ℝ} {R P ψ U : ℂ} {f l χ ν : ℝ} :
    1 / 2 * ∑ p, a p * ((((2 * χ * dχ p * P + (χ : ℂ) ^ 2 * dP p + (χ : ℂ) ^ 2 * P *
        ((D * dR p - γ * e * df p) + conj (D * dR p - γ * e * df p) - dl p)) *
        Complex.exp ((D * R - γ * e * f) + conj (D * R - γ * e * f) - l)) * conj ψ +
      ((χ : ℂ) ^ 2 * (P * Complex.exp ((D * R - γ * e * f) + conj (D * R - γ * e * f) - l))) *
        conj (g p)) * g p) +
      U * (((χ : ℂ) ^ 2 * (P * Complex.exp ((D * R - γ * e * f) + conj (D * R - γ * e * f) - l))) *
        conj ψ * ψ) =
    ((1 / 2 * Real.exp (-l) : ℝ) : ℂ) *
      (∑ p, a p * ((((2 * χ * dχ p - χ ^ 2 * dl p : ℝ) : ℂ) * P + (χ : ℂ) ^ 2 * dP p) *
        conj (Complex.exp (D * R - γ * e * f) * ψ) +
      (χ : ℂ) ^ 2 * P * ((D * dR p - γ * e * df p) * conj (Complex.exp (D * R - γ * e * f) * ψ) +
        conj (Complex.exp (D * R - γ * e * f) * (g p + (D * dR p - γ * e * df p) * ψ)))) *
        (Complex.exp (D * R - γ * e * f) * (g p + (D * dR p - γ * e * df p) * ψ) -
          (D * dR p - γ * e * df p) * (Complex.exp (D * R - γ * e * f) * ψ)) +
      (χ : ℂ) ^ 2 * P * (2 * ((U - ((D ^ 2 / 2 - γ * D * ν : ℝ) : ℂ)) - γ * D * ν) + D ^ 2) *
        (Complex.exp (D * R - γ * e * f) * ψ * conj (Complex.exp (D * R - γ * e * f) * ψ))) := by
  have h1 : Complex.exp ((D * R - γ * e * f) + conj (D * R - γ * e * f) - l) =
      Complex.exp (D * R - γ * e * f) * conj (Complex.exp (D * R - γ * e * f)) *
        ((Real.exp (-l) : ℝ) : ℂ) := by
    rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    rfl
  rw [h1]
  generalize Complex.exp (D * R - γ * e * f) = E
  generalize Real.exp (-l) = L
  rw [Finset.mul_sum, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, map_add]
    push_cast
    ring
  · simp only [map_mul]
    push_cast
    ring

/-- **The weighted estimate.** The function `f` is real, `P` is close to `e`, and `D R - γ e f` is
the exponent that multiplies the solution. Where the cutoff `χ` is not zero, the errors are at most
half of the gain from the weight `e^{-λ}`. -/
theorem IsRegionSolution.lintegral_weight_le (h : IsRegionSolution Ω a U ψ g) (hΩ : IsOpen Ω)
    (he : ‖e‖ = 1) (hϑ : e.re = ϑ) (h0 : 0 < ϑ) (hδ : δ ≤ ϑ / 2) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (ha : ∀ p, IsTurnCoeff e (a p)) (hR : ContDiffOn ℝ ∞ R Ω) (hP : ContDiffOn ℝ ∞ P Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hl : ContDiffOn ℝ ∞ lam Ω) (hχ : IsTest χ) (hs : tsupport χ ⊆ Ω)
    (hχ0 : ∀ x, 0 ≤ χ x) {A : ι → EuclideanSpace ℝ ι → ℝ} {ν ε : EuclideanSpace ℝ ι → ℝ}
    (hPe : ∀ x ∈ tsupport χ, ‖P x - e‖ ≤ δ)
    (hRA : ∀ x ∈ tsupport χ, ∀ p, a p * P x * partialDeriv p R x = A p x)
    (hAR : ∀ x ∈ tsupport χ, ∑ p, A p x * partialDeriv p R x = P x)
    (hAf : ∀ x ∈ tsupport χ, ∑ p, A p x * partialDeriv p f x = ν x)
    (hν : ∀ x ∈ tsupport χ, 0 ≤ ν x)
    (hAP : ∀ x ∈ tsupport χ, ∑ p, partialDeriv p P x * A p x = 0)
    (hU : ∀ x ∈ tsupport χ, ‖U x - ((D ^ 2 / 2 - γ * D * ν x : ℝ) : ℂ)‖ ≤ ε x)
    (habs : ∀ x ∈ tsupport χ, 60 * γ ^ 2 * ϑ * ∑ p, partialDeriv p f x ^ 2 +
      6 * (∑ p, partialDeriv p lam x ^ 2) / ϑ + 5 * (∑ p, ‖partialDeriv p P x‖ ^ 2) / ϑ +
      3 * ε x + 2 * γ * D * ν x * δ ≤ D / 2 * ∑ p, A p x * partialDeriv p lam x) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-lam x) * ‖Complex.exp (D * R x - γ * e * f x) * ψ x‖ ^ 2 *
      (χ x ^ 2 * (D / 2 * ∑ p, A p x * partialDeriv p lam x))) ≤
    ∫⁻ x, ENNReal.ofReal (Real.exp (-lam x) * ‖Complex.exp (D * R x - γ * e * f x) * ψ x‖ ^ 2 *
      (21 * (∑ p, partialDeriv p χ x ^ 2) / ϑ +
        2 * D * χ x * |∑ p, A p x * partialDeriv p χ x|)) := by
  obtain ⟨m1, m2⟩ := isTest_weightFactor (D := D) (γ := γ) (e := e) hΩ hR hP hf hl hχ hs
  obtain ⟨i1, i2⟩ := h.integral_conj_eq_zero hΩ m1 (m2.trans hs)
  set m := weightFactor D γ e R P f lam χ with hm
  set I : EuclideanSpace ℝ ι → ℂ := fun x => 1 / 2 * ∑ p, a p * ((partialDeriv p m x *
    conj (ψ x) + m x * conj (g p x)) * g p x) + U x * (m x * conj (ψ x) * ψ x) with hI
  have z1 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have z2 : ∀ x ∉ tsupport χ, ∀ p, partialDeriv p χ x = 0 :=
    fun x hx p => partialDeriv_eq_zero_of_notMem_tsupport hx p
  have hre : ∫ x, 2 * (I x).re = 0 := by
    have h1 : ∫ x, (I x).re = 0 := by
      have h2 := integral_re i1
      rw [i2] at h2
      simpa using h2
    rw [integral_const_mul, h1, mul_zero]
  refine lintegral_le_of_integral_eq_zero (i1.re.const_mul 2) hre (fun x => ?_) (fun x => ?_)
    fun x => ?_
  · by_cases hx : x ∈ tsupport χ
    · refine mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (le_trans ?_ (habs x hx)))
      have := hν x hx
      have := (norm_nonneg _).trans (hU x hx)
      have := (norm_nonneg _).trans (hPe x hx)
      positivity
    · simp [z1 x hx]
  · have := hχ0 x
    positivity
  · by_cases hx : x ∈ tsupport χ
    · have hn := hΩ.mem_nhds (hs hx)
      have k1 := re_turnedForm_ge (V := Complex.exp (D * R x - γ * e * f x) * ψ x)
        (v := fun p => Complex.exp (D * R x - γ * e * f x) *
          (g p x + (D * partialDeriv p R x - γ * e * partialDeriv p f x) * ψ x))
        (c := fun p => partialDeriv p χ x) (χ := χ x) he hϑ h0 (hPe x hx) hδ hγ hD ha
        (hRA x hx) (hAR x hx) (hAf x hx) (hν x hx) (hAP x hx) (hU x hx) (habs x hx)
      have k2 := Eq.trans (a := I x) (by
        rw [hI]
        beta_reduce
        simp only [hm, partialDeriv_weightFactor ((hR.contDiffAt hn).differentiableAt (by simp))
          ((hP.contDiffAt hn).differentiableAt (by simp))
          ((hf.contDiffAt hn).differentiableAt (by simp))
          ((hl.contDiffAt hn).differentiableAt (by simp))
          (hχ.smooth.differentiable (by simp) x) (m1.smooth.differentiable (by simp) x)]
        rfl)
        (weighted_integrand_eq (a := a) (g := fun p => g p x) (dR := fun p => partialDeriv p R x)
          (dP := fun p => partialDeriv p P x) (df := fun p => partialDeriv p f x)
          (dl := fun p => partialDeriv p lam x) (dχ := fun p => partialDeriv p χ x) (R := R x)
          (P := P x) (ψ := ψ x) (U := U x) (f := f x) (l := lam x) (χ := χ x) (ν := ν x))
      change _ ≤ 2 * (I x).re + _
      rw [k2, Complex.re_ofReal_mul]
      have k3 := mul_le_mul_of_nonneg_left k1 (Real.exp_pos (-lam x)).le
      have k4 : 2 * D * χ x * ∑ p, A p x * partialDeriv p χ x ≤
          2 * D * χ x * |∑ p, A p x * partialDeriv p χ x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by have := hχ0 x; positivity)
      have k5 := mul_le_mul_of_nonneg_left k4 (by positivity :
        0 ≤ Real.exp (-lam x) * ‖Complex.exp (D * R x - γ * e * f x) * ψ x‖ ^ 2)
      linarith
    · have k1 : m x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (m2 h)
      have k2 : ∀ p, partialDeriv p m x = 0 := fun p => partialDeriv_eq_zero_of_notMem
        (isClosed_tsupport χ) (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (m2 h))
        p x hx
      have k3 : I x = 0 := by simp [hI, k1, k2]
      change _ ≤ 2 * (I x).re + _
      simp [k3, z1 x hx, z2 x hx]

end Weight

end MolecularGround
