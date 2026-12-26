module

public import MolecularGround.Analysis.ExpansionWeight
public import MolecularGround.Analysis.PartialDeriv

/-!
# Densities of functionals on test functions

A functional `A` on the test functions with support in `𝒞` has the density `E` if
`A a = ∫ a E` with `E` smooth on `𝒞` (`IsDensity`). The density is unique on `𝒞`. The operators of
`Analysis/ExpansionWeight.lean` go over to the densities:

* `IsDensity.divergence`: the divergence `div (a X/|X|)` goes over to `-|X|⁻¹ X·∇`.
* `IsDensity.twistedLaplacian`: with the factor `|X|^{-γ} e^{-lγ}` the operator
  `|X|^{-γ} Δ |X|^γ` on dilated functions goes over to the Laplacian.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 : Set (EuclideanSpace ℝ ι)}

/-- `A a = ∫ a E` for all test functions `a`, with `E` smooth on `𝒞`. -/
structure IsDensity (A : OpenTest 𝒞 → ℂ) (E : EuclideanSpace ℝ ι → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ E 𝒞
  integral : ∀ a : OpenTest 𝒞, A a = ∫ x, a x • E x

/-- The Laplacian at one point of an open set on which the function is smooth. -/
lemma laplacian_eq_sum_partialDeriv_of_contDiffOn (h𝒞 : IsOpen 𝒞) {E : EuclideanSpace ℝ ι → ℂ}
    (hE : ContDiffOn ℝ ∞ E 𝒞) {x : EuclideanSpace ℝ ι} (hx : x ∈ 𝒞) :
    Δ E x = ∑ i, partialDeriv i (partialDeriv i E) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis E
    (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fderiv ℝ E) x :=
    ((hE.contDiffAt (h𝒞.mem_nhds hx)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = fderiv ℝ (fun x => fderiv ℝ E x (EuclideanSpace.single i 1)) x _
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

namespace IsDensity

variable {A A' : OpenTest 𝒞 → ℂ} {E E' : EuclideanSpace ℝ ι → ℂ}

omit [DecidableEq ι] in
lemma congr (h : IsDensity A E) (hA : ∀ a, A' a = A a) (hE : ∀ x ∈ 𝒞, E' x = E x) :
    IsDensity A' E' := by
  refine ⟨h.smooth.congr hE, fun a => ?_⟩
  rw [hA, h.integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ 𝒞
  · simp only [hE x hx]
  · simp only [a.eq_zero x fun h => hx (a.2.2 h), zero_smul]

omit [DecidableEq ι] in
/-- The density is unique. -/
lemma eq_zero (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) (hA : ∀ a, A a = 0) : ∀ x ∈ 𝒞, E x = 0 := by
  have h1 : ∀ᵐ x, x ∈ 𝒞 → E x = 0 := by
    refine h𝒞.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h.smooth.continuousOn.locallyIntegrableOn h𝒞.measurableSet) fun a ha hac ha𝒞 => ?_
    exact (h.integral ⟨a, ⟨ha, hac⟩, ha𝒞⟩).symm.trans (hA _)
  have h2 : E =ᵐ[volume.restrict 𝒞] fun _ => 0 := (ae_restrict_iff' h𝒞.measurableSet).2 h1
  exact fun x hx => Measure.eqOn_open_of_ae_eq h2 h𝒞 h.smooth.continuousOn continuousOn_const hx

omit [DecidableEq ι] in
lemma add (h𝒞 : IsOpen 𝒞) (h : IsDensity A E) (h' : IsDensity A' E') :
    IsDensity (fun a => A a + A' a) fun x => E x + E' x := by
  refine ⟨h.smooth.add h'.smooth, fun a => ?_⟩
  simp only [h.integral, h'.integral, smul_add]
  exact (integral_add (a.integrable_smul h𝒞 h.smooth.continuousOn)
    (a.integrable_smul h𝒞 h'.smooth.continuousOn)).symm

omit [DecidableEq ι] in
lemma const_mul (h : IsDensity A E) (c : ℂ) : IsDensity (fun a => c * A a) fun x => c * E x := by
  refine ⟨contDiffOn_const.mul h.smooth, fun a => ?_⟩
  rw [h.integral, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_smul_comm _ _ _)

omit [DecidableEq ι] in
lemma mul_const (h : IsDensity A E) (c : ℂ) : IsDensity (fun a => A a * c) fun x => E x * c := by
  simpa only [mul_comm] using h.const_mul c

omit [DecidableEq ι] in
lemma sub (h𝒞 : IsOpen 𝒞) (h : IsDensity A E) (h' : IsDensity A' E') :
    IsDensity (fun a => A a - A' a) fun x => E x - E' x := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h.add h𝒞 (h'.const_mul (-1))

omit [DecidableEq ι] in
lemma zero : IsDensity (𝒞 := 𝒞) (fun _ => 0) fun _ => 0 :=
  ⟨contDiffOn_const, fun a => by simp⟩

omit [DecidableEq ι] in
lemma sum (h𝒞 : IsOpen 𝒞) {κ : Type*} {s : Finset κ} {A : κ → OpenTest 𝒞 → ℂ}
    {E : κ → EuclideanSpace ℝ ι → ℂ} (h : ∀ j ∈ s, IsDensity (A j) (E j)) :
    IsDensity (fun a => ∑ j ∈ s, A j a) fun x => ∑ j ∈ s, E j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add h𝒞
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [DecidableEq ι] in
/-- The product with a function. -/
lemma mul (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiffOn ℝ ∞ f 𝒞) :
    IsDensity (fun a => A (OpenTest.mul h𝒞 hf a)) fun x => f x • E x := by
  refine ⟨hf.smul h.smooth, fun a => ?_⟩
  rw [h.integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [OpenTest.mul_apply, smul_smul, mul_comm]

/-- The derivatives. -/
lemma deriv (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) (i : ι) :
    IsDensity (fun a => A (OpenTest.deriv 𝒞 i a)) fun x => -partialDeriv i E x := by
  refine ⟨(contDiffOn_partialDeriv h𝒞 h.smooth i).neg, fun a => ?_⟩
  rw [h.integral]
  have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) (v := EuclideanSpace.single i 1)
    (f := a) (f' := partialDeriv i a) (g := E)
    (g' := partialDeriv i E)
    ((OpenTest.deriv 𝒞 i a).integrable_smul h𝒞 h.smooth.continuousOn)
    (a.integrable_smul h𝒞 (contDiffOn_partialDeriv h𝒞 h.smooth i).continuousOn)
    (a.integrable_smul h𝒞 h.smooth.continuousOn)
    (fun x _ => (a.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
    (fun x hx => ((h.smooth.contDiffAt (h𝒞.mem_nhds (a.2.2 hx))).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt _)
  simp only [ContinuousLinearMap.lsmul_apply] at h1
  simp only [OpenTest.deriv_apply, smul_neg, integral_neg, h1, neg_neg]

omit [DecidableEq ι] in
/-- The linearity of a functional with a density. -/
lemma map_sum (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) {κ : Type*} (s : Finset κ)
    (a : κ → OpenTest 𝒞) : A (∑ j ∈ s, a j) = ∑ j ∈ s, A (a j) := by
  simp only [h.integral, OpenTest.sum_apply, Finset.sum_smul]
  exact integral_finsetSum _ fun j _ => (a j).integrable_smul h𝒞 h.smooth.continuousOn

omit [DecidableEq ι] in
lemma map_add_smul (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) (a b : OpenTest 𝒞) (c : ℝ) :
    A (a + c • b) = A a + c * A b := by
  have h1 := a.integrable_smul h𝒞 h.smooth.continuousOn
  have h2 : Integrable fun x => c • b x • E x :=
    (b.integrable_smul h𝒞 h.smooth.continuousOn).smul c
  rw [h.integral, h.integral, h.integral, ← Complex.real_smul, ← integral_smul,
    ← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [OpenTest.add_apply, OpenTest.smul_apply, add_smul, smul_smul]

/-- The divergence. -/
lemma divergence (h : IsDensity A E) (h𝒞 : IsOpenCone 𝒞) :
    IsDensity (fun a => A (OpenTest.divergence h𝒞 a)) fun x => -(‖x‖⁻¹ • fderiv ℝ E x x) := by
  have h1 := IsDensity.sum (s := Finset.univ) h𝒞.isOpen fun i _ =>
    (h.deriv h𝒞.isOpen i).mul h𝒞.isOpen (h𝒞.contDiffOn_direction i)
  refine h1.congr (fun a => ?_) fun x hx => ?_
  · rw [OpenTest.divergence_apply_eq, h.map_sum h𝒞.isOpen]
  · have h7 : ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
      simpa using (EuclideanSpace.basisFun ι ℝ).sum_repr x
    have h8 : fderiv ℝ E x x = ∑ i, x i • partialDeriv i E x := by
      refine (congrArg (fderiv ℝ E x) h7.symm).trans ?_
      simp [partialDeriv]
    rw [h8, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_neg, smul_smul, div_eq_inv_mul]

/-- The Laplacian. -/
lemma laplacian (h : IsDensity A E) (h𝒞 : IsOpen 𝒞) :
    IsDensity (fun a => A (∑ i, OpenTest.deriv 𝒞 i (OpenTest.deriv 𝒞 i a))) (Δ E) := by
  have h1 := IsDensity.sum (s := Finset.univ) h𝒞 fun i _ => (h.deriv h𝒞 i).deriv h𝒞 i
  refine h1.congr (fun a => h.map_sum h𝒞 _ _) fun x hx => ?_
  rw [laplacian_eq_sum_partialDeriv_of_contDiffOn h𝒞 h.smooth hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 :
      partialDeriv i (fun x => -partialDeriv i E x) x = -partialDeriv i (partialDeriv i E) x := by
    change fderiv ℝ (-partialDeriv i E) x _ = _
    rw [fderiv_neg]
    rfl
  rw [h2, neg_neg]

end IsDensity

/-! ## The weight of a series -/

/-- The factor `e^{-lγ(X)} |X|^{-γ(X)}` of the terms of a series. -/
def seriesWeight (γ : EuclideanSpace ℝ ι → ℝ) (l : ℝ) (X : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(logPower γ X + l * γ X))

namespace IsConeExponent

variable {γ : EuclideanSpace ℝ ι → ℝ} (h : IsConeExponent 𝒞 γ) (l : ℝ)

include h

omit [DecidableEq ι] in
lemma contDiffOn_seriesWeight : ContDiffOn ℝ ∞ (seriesWeight γ l) 𝒞 :=
  (h.contDiffOn_logPower.add (contDiffOn_const.mul h.smooth)).neg.exp

lemma partialDeriv_seriesWeight (i : ι) {x : EuclideanSpace ℝ ι} (hx : x ∈ 𝒞) :
    partialDeriv i (seriesWeight γ l) x =
      -(partialDeriv i (logPower γ) x + l * partialDeriv i γ x) * seriesWeight γ l x := by
  have hd : ∀ {f : EuclideanSpace ℝ ι → ℝ}, ContDiffOn ℝ ∞ f 𝒞 → HasFDerivAt f (fderiv ℝ f x) x :=
    fun hf => ((hf.contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((hd h.contDiffOn_logPower).add ((hd h.smooth).const_mul l)).neg.exp
  have h2 : fderiv ℝ (seriesWeight γ l) x = _ := h1.fderiv
  rw [partialDeriv, h2]
  simp only [partialDeriv, seriesWeight, smul_apply, neg_apply, add_apply, smul_eq_mul]
  simp only [Pi.neg_apply, Pi.add_apply]
  ring

/-- The radial derivative of a product with the weight. -/
lemma fderiv_seriesWeight_smul {g : EuclideanSpace ℝ ι → ℂ} (hg : ContDiffOn ℝ ∞ g 𝒞)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ 𝒞) :
    fderiv ℝ (fun X => seriesWeight γ l X • g X) x x + γ x • (seriesWeight γ l x • g x) =
      seriesWeight γ l x • fderiv ℝ g x x := by
  have h1 : DifferentiableAt ℝ (seriesWeight γ l) x :=
    ((h.contDiffOn_seriesWeight l).contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h3 : fderiv ℝ (seriesWeight γ l) x x = -γ x * seriesWeight γ l x := by
    have h4 : ∑ i, x i * partialDeriv i γ x = 0 := by
      rw [sum_mul_partialDeriv]
      have h5 : HasDerivAt (fun t : ℝ => Real.exp t • x) x 0 := by
        simpa using (Real.hasDerivAt_exp 0).smul_const x
      have h6 : HasFDerivAt γ (fderiv ℝ γ x) (Real.exp 0 • x) := by
        rw [Real.exp_zero, one_smul]
        exact ((h.smooth.contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt
          (by simp)).hasFDerivAt
      refine (h6.comp_hasDerivAt (0 : ℝ) h5).unique
        ((hasDerivAt_const (0 : ℝ) (γ x)).congr_of_eventuallyEq (.of_forall fun t => ?_))
      simpa using h.degree t x hx
    rw [← sum_mul_partialDeriv]
    simp only [h.partialDeriv_seriesWeight l _ hx]
    have h5 := h.sum_mul_partialDeriv_logPower hx
    calc ∑ i, x i * (-(partialDeriv i (logPower γ) x + l * partialDeriv i γ x) *
          seriesWeight γ l x)
        = -(∑ i, x i * partialDeriv i (logPower γ) x + l * ∑ i, x i * partialDeriv i γ x) *
            seriesWeight γ l x := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h4, h5, mul_zero, add_zero]
  rw [fderiv_fun_smul h1 h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h3]
  module

/-- The derivative `∂ᵢ` with the weight. -/
lemma twist_seriesWeight (i : ι) (a : OpenTest 𝒞) :
    h.twist i (OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) a) +
      l • h.mulDeriv i (OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) a) =
      OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) (OpenTest.deriv 𝒞 i a) := by
  refine OpenTest.ext_of_mem fun x hx => ?_
  simp only [twist, mulDeriv, LinearMap.add_apply, OpenTest.deriv_mul, OpenTest.add_apply,
    OpenTest.smul_apply, OpenTest.mul_apply, h.partialDeriv_seriesWeight l i hx]
  ring

/-- The Laplacian with the weight. -/
lemma twistedLaplacian_seriesWeight (a : OpenTest 𝒞) :
    let b := OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) a
    h.twistedLaplacian b + l • h.twistedLaplacian₁ b + l ^ 2 • h.twistedLaplacian₂ b =
      OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l)
        (∑ i, OpenTest.deriv 𝒞 i (OpenTest.deriv 𝒞 i a)) := by
  intro b
  have h1 : ∀ i, OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l)
      (OpenTest.deriv 𝒞 i (OpenTest.deriv 𝒞 i a)) =
        h.twist i (h.twist i b) + l • (h.twist i (h.mulDeriv i b) + h.mulDeriv i (h.twist i b)) +
          l ^ 2 • h.mulDeriv i (h.mulDeriv i b) := by
    intro i
    rw [← h.twist_seriesWeight l i, ← h.twist_seriesWeight l i]
    simp only [map_add, map_smul]
    module
  simp only [_root_.map_sum, h1, twistedLaplacian, twistedLaplacian₁, twistedLaplacian₂,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply, Finset.sum_add_distrib,
    Finset.smul_sum, smul_add]

end IsConeExponent

namespace IsDensity

variable {A : OpenTest 𝒞 → ℂ} {g : EuclideanSpace ℝ ι → ℂ} {γ : EuclideanSpace ℝ ι → ℝ}

/-- The divergence, with the weight. -/
lemma divergence_seriesWeight (hA : IsDensity A g) (h : IsConeExponent 𝒞 γ) (l : ℝ) :
    IsDensity (fun a => A (OpenTest.divergence h.cone
        (OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) a)))
      fun x => -(‖x‖⁻¹ • (fderiv ℝ (fun X => seriesWeight γ l X • g X) x x +
        γ x • (seriesWeight γ l x • g x))) := by
  refine ((hA.divergence h.cone).mul h.cone.isOpen (h.contDiffOn_seriesWeight l)).congr
    (fun a => rfl) fun x hx => ?_
  rw [h.fderiv_seriesWeight_smul l hA.smooth hx, smul_neg, smul_comm]

/-- The twisted Laplacian, with the weight. -/
lemma twistedLaplacian_seriesWeight (hA : IsDensity A g) (h : IsConeExponent 𝒞 γ) (l : ℝ) :
    IsDensity (fun a =>
        let b := OpenTest.mul h.cone.isOpen (h.contDiffOn_seriesWeight l) a
        A (h.twistedLaplacian b + l • h.twistedLaplacian₁ b + l ^ 2 • h.twistedLaplacian₂ b))
      (Δ fun X => seriesWeight γ l X • g X) := by
  refine ((hA.mul h.cone.isOpen (h.contDiffOn_seriesWeight l)).laplacian h.cone.isOpen).congr
    (fun a => ?_) fun x _ => rfl
  exact congrArg A (h.twistedLaplacian_seriesWeight l a)

end IsDensity

end MolecularGround
