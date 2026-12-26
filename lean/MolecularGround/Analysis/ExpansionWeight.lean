module

public import MolecularGround.Analysis.ConeTests

/-!
# The weight of the averages

Let `𝒞` be an open cone in `ℝ^d` without the origin, and let `γ` be smooth and homogeneous of degree
zero on `𝒞`. This file computes with the weight `e^{D|X|} |X|^{γ(X)}` on test functions with support
in `𝒞`.

* `IsConeExponent.half_laplacian_weight`: the operator `½Δ - ½D²` on the product of the weight and a
  test function.
* `IsConeExponent.twistedLaplacian_dilate` and the lemmas before it: the operators on dilated test
  functions `e^{-dl} a(e^{-l} X)`.
* `OpenTest.hasDerivAt_dilate`: the derivative of a dilated test function in `l`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {𝒞 : Set (EuclideanSpace ℝ ι)}

/-- An open cone without the origin. -/
structure IsOpenCone (𝒞 : Set (EuclideanSpace ℝ ι)) : Prop where
  isOpen : IsOpen 𝒞
  smul_mem : ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, t • X ∈ 𝒞
  ne_zero : ∀ X ∈ 𝒞, X ≠ 0

/-- The norm on a compact set without zero has a positive lower bound. -/
lemma exists_le_norm {E : Type*} [NormedAddCommGroup E] {K : Set E} (hK : IsCompact K)
    (h : ∀ X ∈ K, X ≠ 0) : ∃ r > 0, ∀ X ∈ K, r ≤ ‖X‖ := by
  rcases K.eq_empty_or_nonempty with rfl | h1
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  · obtain ⟨X, hX, h2⟩ := hK.exists_isMinOn h1 continuous_norm.continuousOn
    exact ⟨‖X‖, norm_pos_iff.2 (h X hX), fun Y hY => h2 hY⟩

/-- `f` is homogeneous of degree `κ` on `𝒞`. -/
def HasDegree {F : Type*} [SMul ℝ F] (𝒞 : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → F)
    (κ : ℝ) : Prop :=
  ∀ l : ℝ, ∀ X ∈ 𝒞, f (Real.exp l • X) = Real.exp (κ * l) • f X

namespace IsOpenCone

omit [Fintype ι] in
lemma exp_smul_mem (h : IsOpenCone 𝒞) (l : ℝ) {X : EuclideanSpace ℝ ι} (hX : X ∈ 𝒞) :
    Real.exp l • X ∈ 𝒞 := h.smul_mem _ (Real.exp_pos l) X hX

lemma contDiffOn_norm (h : IsOpenCone 𝒞) :
    ContDiffOn ℝ ∞ (fun X : EuclideanSpace ℝ ι => ‖X‖) 𝒞 :=
  fun X hX => (contDiffAt_norm ℝ (h.ne_zero X hX)).contDiffWithinAt

lemma contDiffOn_direction (h : IsOpenCone 𝒞) (i : ι) :
    ContDiffOn ℝ ∞ (fun X : EuclideanSpace ℝ ι => X i / ‖X‖) 𝒞 :=
  (contDiff_euclidean.1 contDiff_id i).contDiffOn.div h.contDiffOn_norm
    fun X hX => norm_ne_zero_iff.2 (h.ne_zero X hX)

lemma contDiffOn_log_norm (h : IsOpenCone 𝒞) :
    ContDiffOn ℝ ∞ (fun X : EuclideanSpace ℝ ι => Real.log ‖X‖) 𝒞 :=
  h.contDiffOn_norm.log fun X hX => norm_ne_zero_iff.2 (h.ne_zero X hX)

end IsOpenCone

lemma hasDegree_direction (i : ι) : HasDegree 𝒞 (fun X => X i / ‖X‖) 0 := fun l X _ => by
  simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le, PiLp.smul_apply, smul_eq_mul,
    zero_mul, Real.exp_zero, one_mul]
  exact mul_div_mul_left _ _ (Real.exp_pos l).ne'

variable [DecidableEq ι]

/-- The derivative of a function that is homogeneous up to a logarithm. -/
lemma partialDeriv_exp_smul (h : IsOpenCone 𝒞) {f g : EuclideanSpace ℝ ι → ℝ} {κ : ℝ}
    (hf : ContDiffOn ℝ ∞ f 𝒞) (hg : ContDiffOn ℝ ∞ g 𝒞)
    (hfg : ∀ l : ℝ, ∀ X ∈ 𝒞, f (Real.exp l • X) = Real.exp (κ * l) * (f X + l * g X)) (i : ι)
    (l : ℝ)
    {X : EuclideanSpace ℝ ι} (hX : X ∈ 𝒞) : partialDeriv i f (Real.exp l • X) =
      Real.exp ((κ - 1) * l) * (partialDeriv i f X + l * partialDeriv i g X) := by
  have hd : ∀ {f : EuclideanSpace ℝ ι → ℝ}, ContDiffOn ℝ ∞ f 𝒞 → ∀ X ∈ 𝒞, DifferentiableAt ℝ f X :=
    fun hf X hX => (hf.contDiffAt (h.isOpen.mem_nhds hX)).differentiableAt (by simp)
  have h1 : (fun Y => f (Real.exp l • Y)) =ᶠ[𝓝 X] fun Y => Real.exp (κ * l) * (f Y + l * g Y) := by
    filter_upwards [h.isOpen.mem_nhds hX] with Y hY using hfg l Y hY
  have h2 : partialDeriv i (fun Y => f (Real.exp l • Y)) X =
      Real.exp (κ * l) * (partialDeriv i f X + l * partialDeriv i g X) := by
    have h3 : HasFDerivAt (fun Y => Real.exp (κ * l) * (f Y + l * g Y))
        (Real.exp (κ * l) • (fderiv ℝ f X + l • fderiv ℝ g X)) X :=
      ((hd hf X hX).hasFDerivAt.add ((hd hg X hX).hasFDerivAt.const_mul l)).const_mul _
    rw [partialDeriv, h1.fderiv_eq, h3.fderiv]
    rfl
  rw [partialDeriv_comp_smul] at h2
  rw [sub_mul, one_mul, Real.exp_sub, div_mul_eq_mul_div, ← h2]
  rw [smul_eq_mul, mul_div_cancel_left₀ _ (Real.exp_pos l).ne']

lemma HasDegree.partialDeriv (h : IsOpenCone 𝒞) {f : EuclideanSpace ℝ ι → ℝ} {κ : ℝ}
    (hf : ContDiffOn ℝ ∞ f 𝒞) (hfκ : HasDegree 𝒞 f κ) (i : ι) :
    HasDegree 𝒞 (partialDeriv i f) (κ - 1) := fun l X hX => by
  have h1 := partialDeriv_exp_smul h (g := fun _ => 0) hf contDiffOn_const
    (fun l X hX => by rw [hfκ l X hX, mul_zero, add_zero, smul_eq_mul]) i l hX
  rw [h1, smul_eq_mul]
  simp [MolecularGround.partialDeriv]

namespace OpenTest

omit [DecidableEq ι] in
lemma ext_of_mem {a b : OpenTest 𝒞} (h : ∀ x ∈ 𝒞, a x = b x) : a = b := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ 𝒞
  · exact h x hx
  · rw [a.eq_zero x fun h => hx (a.2.2 h), b.eq_zero x fun h => hx (b.2.2 h)]

omit [DecidableEq ι] in
@[simp] lemma add_apply (a b : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) : (a + b) x = a x + b x := rfl

omit [DecidableEq ι] in
@[simp] lemma smul_apply (c : ℝ) (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) :
    (c • a) x = c * a x := rfl

omit [DecidableEq ι] in
@[simp] lemma sum_apply {κ : Type*} (s : Finset κ) (a : κ → OpenTest 𝒞) (x : EuclideanSpace ℝ ι) :
    (∑ i ∈ s, a i) x = ∑ i ∈ s, a i x := by
  rw [Submodule.coe_sum, Finset.sum_apply]

lemma deriv_mul (h𝒞 : IsOpen 𝒞) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞) (i : ι)
    (a : OpenTest 𝒞) : deriv 𝒞 i (mul h𝒞 hf a) = mul h𝒞 hf (deriv 𝒞 i a) +
      mul h𝒞 (contDiffOn_partialDeriv h𝒞 hf i) a :=
  Subtype.ext (funext fun x => partialDeriv_smul_of_support h𝒞 hf a.isCompact.isClosed a.2.2
    a.smooth a.eq_zero i x)

/-! ### Dilations -/

/-- The dilation `e^{-dl} a(e^{-l} X)`, where `d` is the dimension. -/
def dilate (h : IsOpenCone 𝒞) (l : ℝ) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 where
  toFun a := ⟨fun x => Real.exp (-(Fintype.card ι * l)) * a (Real.exp (-l) • x), by
    refine mem_of_support (K := (fun x => Real.exp l • x) '' tsupport a)
      (contDiff_const.mul (a.smooth.comp (contDiff_const_smul _)))
      (a.isCompact.image (continuous_const_smul _)) ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h.exp_smul_mem l (a.2.2 hx)
    · rw [a.eq_zero, mul_zero]
      refine fun h1 => hx ⟨_, h1, ?_⟩
      simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm _ _ _)

variable (h : IsOpenCone 𝒞) (l : ℝ) (a : OpenTest 𝒞)

omit [DecidableEq ι] in
lemma dilate_apply (x : EuclideanSpace ℝ ι) :
    (dilate h l a) x = Real.exp (-(Fintype.card ι * l)) * a (Real.exp (-l) • x) := rfl

omit [DecidableEq ι] in
/-- The product with a function that is homogeneous up to a logarithm. -/
lemma mul_dilate_of_log {f g : EuclideanSpace ℝ ι → ℝ} {κ : ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞)
    (hg : ContDiffOn ℝ ∞ g 𝒞)
    (hfg : ∀ l : ℝ, ∀ X ∈ 𝒞, f (Real.exp l • X) = Real.exp (κ * l) * (f X + l * g X)) :
    mul h.isOpen hf (dilate h l a) =
      Real.exp (κ * l) • dilate h l (mul h.isOpen hf a + l • mul h.isOpen hg a) := by
  refine ext_of_mem fun x hx => ?_
  have h1 := hfg l _ (h.exp_smul_mem (-l) hx)
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1
  simp only [mul_apply, dilate_apply, smul_apply, add_apply, h1]
  ring

omit [DecidableEq ι] in
lemma mul_dilate {f : EuclideanSpace ℝ ι → ℝ} {κ : ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞)
    (hfκ : HasDegree 𝒞 f κ) :
    mul h.isOpen hf (dilate h l a) = Real.exp (κ * l) • dilate h l (mul h.isOpen hf a) := by
  rw [mul_dilate_of_log h l a hf (g := fun _ => 0) contDiffOn_const fun l X hX => by
    rw [hfκ l X hX, mul_zero, add_zero, smul_eq_mul]]
  congr 2
  exact ext_of_mem fun x _ => by simp

lemma deriv_dilate (i : ι) :
    deriv 𝒞 i (dilate h l a) = Real.exp (-l) • dilate h l (deriv 𝒞 i a) := by
  refine Subtype.ext (funext fun x => ?_)
  change partialDeriv i (fun x => Real.exp (-(Fintype.card ι * l)) * a (Real.exp (-l) • x)) x = _
  have h1 : DifferentiableAt ℝ (fun x => a (Real.exp (-l) • x)) x :=
    (a.smooth.comp (contDiff_const_smul _)).differentiable (by simp) x
  have h2 : partialDeriv i (fun x => Real.exp (-(Fintype.card ι * l)) * a (Real.exp (-l) • x)) x =
      Real.exp (-(Fintype.card ι * l)) * partialDeriv i (fun x => a (Real.exp (-l) • x)) x := by
    simp only [partialDeriv, fderiv_const_mul h1]
    rfl
  rw [h2, partialDeriv_comp_smul, smul_eq_mul]
  simp only [smul_apply, dilate_apply, deriv_apply]
  ring

/-! ### The divergence -/

/-- The divergence `div (a X/|X|)`. -/
def divergence (h : IsOpenCone 𝒞) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  ∑ i, deriv 𝒞 i ∘ₗ mul h.isOpen (h.contDiffOn_direction i)

/-- The product with `|X|`. -/
def mulNorm (h : IsOpenCone 𝒞) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 := mul h.isOpen h.contDiffOn_norm

lemma isTestOp_divergence : IsTestOp (divergence h) :=
  .sum h.isOpen fun i _ => (IsTestOp.deriv h.isOpen i).comp (.mul h.isOpen _)

lemma isTestOp_mulNorm : IsTestOp (mulNorm h) := .mul h.isOpen _

lemma divergence_apply_eq (b : OpenTest 𝒞) :
    divergence h b = ∑ i, deriv 𝒞 i (mul h.isOpen (h.contDiffOn_direction i) b) := by
  simp [divergence]

lemma divergence_dilate :
    divergence h (dilate h l a) = Real.exp (-l) • dilate h l (divergence h a) := by
  simp only [divergence_apply_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_dilate h l a _ (hasDegree_direction i), zero_mul, Real.exp_zero, one_smul, deriv_dilate]

/-- The derivative of a dilation. -/
lemma hasDerivAt_dilate (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun l => (dilate h l a) x) (-(dilate h l (divergence h (mulNorm h a))) x) l := by
  have h1 : HasDerivAt (fun l : ℝ => Real.exp (-l) • x) (-Real.exp (-l) • x) l := by
    simpa using ((hasDerivAt_neg l).exp).smul_const x
  have h2 := (a.smooth.differentiable (by simp)
    (Real.exp (-l) • x)).hasFDerivAt.comp_hasDerivAt l h1
  have h3 : HasDerivAt (fun l : ℝ => Real.exp (-(Fintype.card ι * l)))
      (Real.exp (-(Fintype.card ι * l)) * -(Fintype.card ι : ℝ)) l := by
    simpa using ((hasDerivAt_id l).const_mul (Fintype.card ι : ℝ)).neg.exp
  refine (h3.mul h2).congr_deriv ?_
  rw [dilate_apply]
  set y := Real.exp (-l) • x with hy
  have h4 : (divergence h (mulNorm h a)) y = ∑ i, partialDeriv i (fun x => x i * a x) y := by
    simp only [divergence_apply_eq, sum_apply, deriv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext z
    by_cases hz : z ∈ 𝒞
    · have h5 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne_zero z hz)
      simp only [mul_apply, mulNorm]
      field_simp
    · simp only [mul_apply, mulNorm, a.eq_zero z fun h => hz (a.2.2 h), mul_zero]
  have h5 : ∀ i, partialDeriv i (fun x : EuclideanSpace ℝ ι => x i * a x) y =
      y i * partialDeriv i a y + a y := by
    intro i
    rw [partialDeriv_mul (by fun_prop) (a.smooth.differentiable (by simp) y)]
    have h6 : partialDeriv i (fun x : EuclideanSpace ℝ ι => x i) y = 1 := by
      have h7 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => x i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
      rw [partialDeriv, h7.fderiv]
      simp
    rw [h6, one_mul]
  have h6 : fderiv ℝ a y y = ∑ i, y i * partialDeriv i a y := by
    have h7 : ∑ i, y i • EuclideanSpace.single i (1 : ℝ) = y := by
      simpa using (EuclideanSpace.basisFun ι ℝ).sum_repr y
    refine (congrArg (fderiv ℝ a y) h7.symm).trans ?_
    simp [partialDeriv]
  rw [h4]
  simp only [h5, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← h6]
  have h7 : -Real.exp (-l) • x = -y := by rw [hy, neg_smul]
  rw [h7, map_neg, Function.comp_apply]
  ring

end OpenTest

/-! ## The weight -/

/-- `γ` is smooth and homogeneous of degree zero on an open cone. -/
structure IsConeExponent (𝒞 : Set (EuclideanSpace ℝ ι)) (γ : EuclideanSpace ℝ ι → ℝ) : Prop where
  cone : IsOpenCone 𝒞
  smooth : ContDiffOn ℝ ∞ γ 𝒞
  degree : HasDegree 𝒞 γ 0

/-- The logarithm of `|X|^{γ(X)}`. -/
def logPower (γ : EuclideanSpace ℝ ι → ℝ) (X : EuclideanSpace ℝ ι) : ℝ := γ X * Real.log ‖X‖

/-- The weight `e^{D|X|} |X|^{γ(X)}`. -/
def expansionWeight (D : ℝ) (γ : EuclideanSpace ℝ ι → ℝ) (X : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (D * ‖X‖ + logPower γ X)

namespace IsConeExponent

variable {γ : EuclideanSpace ℝ ι → ℝ} (h : IsConeExponent 𝒞 γ) (D l : ℝ) (a : OpenTest 𝒞)

include h

omit [DecidableEq ι] in
lemma contDiffOn_logPower : ContDiffOn ℝ ∞ (logPower γ) 𝒞 := h.smooth.mul h.cone.contDiffOn_log_norm

omit [DecidableEq ι] in
lemma contDiffOn_expansionWeight : ContDiffOn ℝ ∞ (expansionWeight D γ) 𝒞 :=
  ((contDiffOn_const.mul h.cone.contDiffOn_norm).add h.contDiffOn_logPower).exp

omit [DecidableEq ι] in
lemma logPower_exp_smul (l : ℝ) (X : EuclideanSpace ℝ ι) (hX : X ∈ 𝒞) :
    logPower γ (Real.exp l • X) = Real.exp (0 * l) * (logPower γ X + l * γ X) := by
  have h1 := h.degree l X hX
  simp only [zero_mul, Real.exp_zero, one_smul, one_mul] at h1 ⊢
  rw [logPower, h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le,
    Real.log_mul (Real.exp_pos l).ne' (norm_ne_zero_iff.2 (h.cone.ne_zero X hX)), Real.log_exp,
    logPower]
  ring

/-- The derivative `∂ᵢ` of a test function together with the weight `|X|^{γ(X)}`. -/
def twist (i : ι) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  OpenTest.deriv 𝒞 i +
    OpenTest.mul h.cone.isOpen (contDiffOn_partialDeriv h.cone.isOpen h.contDiffOn_logPower i)

/-- The product with `∂ᵢγ`. -/
def mulDeriv (i : ι) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  OpenTest.mul h.cone.isOpen (contDiffOn_partialDeriv h.cone.isOpen h.smooth i)

lemma twist_dilate (i : ι) : h.twist i (OpenTest.dilate h.cone l a) =
    Real.exp (-l) • OpenTest.dilate h.cone l (h.twist i a + l • h.mulDeriv i a) := by
  simp only [twist, mulDeriv, LinearMap.add_apply, OpenTest.deriv_dilate]
  rw [OpenTest.mul_dilate_of_log h.cone l a (κ := -1) _
    (contDiffOn_partialDeriv h.cone.isOpen h.smooth i) fun l X hX => by
      rw [partialDeriv_exp_smul h.cone h.contDiffOn_logPower h.smooth h.logPower_exp_smul i l hX,
        zero_sub]]
  rw [neg_one_mul, ← smul_add, ← map_add, add_assoc]

/-- The operator `|X|^{-γ} Δ |X|^γ`. -/
def twistedLaplacian : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 := ∑ i, h.twist i ∘ₗ h.twist i

/-- The part with the factor `l` of the operator `|X|^{-γ} Δ |X|^γ` on dilated functions. -/
def twistedLaplacian₁ : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  ∑ i, (h.twist i ∘ₗ h.mulDeriv i + h.mulDeriv i ∘ₗ h.twist i)

/-- The part with the factor `l²`. -/
def twistedLaplacian₂ : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 := ∑ i, h.mulDeriv i ∘ₗ h.mulDeriv i

lemma isTestOp_twist (i : ι) : IsTestOp (h.twist i) :=
  (IsTestOp.deriv h.cone.isOpen i).add h.cone.isOpen (.mul h.cone.isOpen _)

lemma isTestOp_mulDeriv (i : ι) : IsTestOp (h.mulDeriv i) := .mul h.cone.isOpen _

lemma isTestOp_twistedLaplacian : IsTestOp h.twistedLaplacian :=
  .sum h.cone.isOpen fun i _ => (h.isTestOp_twist i).comp (h.isTestOp_twist i)

lemma isTestOp_twistedLaplacian₁ : IsTestOp h.twistedLaplacian₁ :=
  .sum h.cone.isOpen fun i _ =>
    ((h.isTestOp_twist i).comp (h.isTestOp_mulDeriv i)).add h.cone.isOpen
      ((h.isTestOp_mulDeriv i).comp (h.isTestOp_twist i))

lemma isTestOp_twistedLaplacian₂ : IsTestOp h.twistedLaplacian₂ :=
  .sum h.cone.isOpen fun i _ => (h.isTestOp_mulDeriv i).comp (h.isTestOp_mulDeriv i)

lemma twistedLaplacian_dilate : h.twistedLaplacian (OpenTest.dilate h.cone l a) =
    Real.exp (-(2 * l)) • OpenTest.dilate h.cone l (h.twistedLaplacian a +
      l • h.twistedLaplacian₁ a + l ^ 2 • h.twistedLaplacian₂ a) := by
  have h1 : ∀ i, h.twist i (h.twist i (OpenTest.dilate h.cone l a)) =
      Real.exp (-(2 * l)) • OpenTest.dilate h.cone l (h.twist i (h.twist i a) +
        l • (h.twist i (h.mulDeriv i a) + h.mulDeriv i (h.twist i a)) +
        l ^ 2 • h.mulDeriv i (h.mulDeriv i a)) := by
    intro i
    rw [twist_dilate, map_smul, twist_dilate, smul_smul, ← Real.exp_add]
    congr 2
    · ring
    · simp only [map_add, map_smul]
      module
  simp only [twistedLaplacian, twistedLaplacian₁, twistedLaplacian₂, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.add_apply, h1, ← Finset.smul_sum, ← map_sum,
    Finset.sum_add_distrib]

/-! ### The Laplacian of the weight -/

omit h in
/-- `∑ᵢ yᵢ ∂ᵢf` is the derivative along `y`. -/
lemma _root_.MolecularGround.sum_mul_partialDeriv (f : EuclideanSpace ℝ ι → ℝ)
    (x y : EuclideanSpace ℝ ι) : ∑ i, y i * partialDeriv i f x = fderiv ℝ f x y := by
  have h7 : ∑ i, y i • EuclideanSpace.single i (1 : ℝ) = y := by
    simpa using (EuclideanSpace.basisFun ι ℝ).sum_repr y
  refine Eq.trans ?_ (congrArg (fderiv ℝ f x) h7)
  simp [partialDeriv]

/-- The radial derivative of the logarithm of `|X|^γ`. -/
lemma sum_mul_partialDeriv_logPower {x : EuclideanSpace ℝ ι} (hx : x ∈ 𝒞) :
    ∑ i, x i * partialDeriv i (logPower γ) x = γ x := by
  rw [sum_mul_partialDeriv]
  have h1 : HasDerivAt (fun l : ℝ => Real.exp l • x) x 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const x
  have h2 : HasFDerivAt (logPower γ) (fderiv ℝ (logPower γ) x) (Real.exp 0 • x) := by
    rw [Real.exp_zero, one_smul]
    exact ((h.contDiffOn_logPower.contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun l : ℝ => logPower γ x + l * γ x) (γ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (γ x)).const_add (logPower γ x)
  refine h3.unique (h4.congr_of_eventuallyEq (.of_forall fun l => ?_))
  simp only [Function.comp_apply]
  rw [h.logPower_exp_smul l x hx, zero_mul, Real.exp_zero, one_mul]

omit h in
/-- The divergence of `X/|X|`. -/
lemma _root_.MolecularGround.sum_partialDeriv_direction {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ∑ i, partialDeriv i (fun X : EuclideanSpace ℝ ι => X i / ‖X‖) x =
      ((Fintype.card ι : ℝ) - 1) / ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ∀ i, partialDeriv i (fun X : EuclideanSpace ℝ ι => X i / ‖X‖) x =
      1 / ‖x‖ - x i ^ 2 / ‖x‖ ^ 3 := by
    intro i
    have h2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ ι => ‖x‖) x :=
      (contDiffAt_norm ℝ hx).differentiableAt (n := 1) one_ne_zero
    have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => ‖x‖⁻¹)
        (-(‖x‖ ^ 2)⁻¹ • fderiv ℝ (fun x : EuclideanSpace ℝ ι => ‖x‖) x) x :=
      (hasDerivAt_inv hr).comp_hasFDerivAt x h2.hasFDerivAt
    have h4 : partialDeriv i (fun x : EuclideanSpace ℝ ι => ‖x‖⁻¹) x =
        -(‖x‖ ^ 2)⁻¹ * (x i / ‖x‖) := by
      rw [← partialDeriv_norm hx, partialDeriv, h3.fderiv]
      rfl
    have h5 : partialDeriv i (fun x : EuclideanSpace ℝ ι => x i) x = 1 := by
      have h7 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => x i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
      rw [partialDeriv, h7.fderiv]
      simp
    simp only [div_eq_mul_inv]
    rw [partialDeriv_mul (by fun_prop) h3.differentiableAt, h4, h5]
    field_simp
    ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
  field_simp

lemma partialDeriv_expansionWeight {x : EuclideanSpace ℝ ι} (hx : x ∈ 𝒞) (i : ι) :
    partialDeriv i (expansionWeight D γ) x =
      expansionWeight D γ x * (D * (x i / ‖x‖) + partialDeriv i (logPower γ) x) := by
  have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ ι => ‖x‖) x :=
    (contDiffAt_norm ℝ (h.cone.ne_zero x hx)).differentiableAt (n := 1) one_ne_zero
  have h2 : DifferentiableAt ℝ (logPower γ) x :=
    (h.contDiffOn_logPower.contDiffAt (h.cone.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have h3 : HasFDerivAt (expansionWeight D γ) (expansionWeight D γ x •
      (D • fderiv ℝ (fun x : EuclideanSpace ℝ ι => ‖x‖) x + fderiv ℝ (logPower γ) x)) x :=
    ((h1.hasFDerivAt.const_mul D).add h2.hasFDerivAt).exp
  rw [← partialDeriv_norm (h.cone.ne_zero x hx), partialDeriv, h3.fderiv]
  rfl

/-- A derivative of the product of the weight and a test function. -/
lemma deriv_mul_expansionWeight (i : ι) :
    OpenTest.deriv 𝒞 i (OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D) a) =
      OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D) (h.twist i a +
        D • OpenTest.mul h.cone.isOpen (h.cone.contDiffOn_direction i) a) := by
  rw [OpenTest.deriv_mul]
  refine OpenTest.ext_of_mem fun x hx => ?_
  simp only [twist, OpenTest.add_apply, OpenTest.mul_apply, OpenTest.smul_apply,
    LinearMap.add_apply, h.partialDeriv_expansionWeight D hx i]
  ring

/-- **The weight and the Laplacian.** -/
theorem half_laplacian_weight (x : EuclideanSpace ℝ ι) :
    1 / 2 * Δ (fun x => expansionWeight D γ x * a x) x -
        1 / 2 * D ^ 2 * (expansionWeight D γ x * a x) =
      expansionWeight D γ x * (D * (OpenTest.divergence h.cone a) x +
        1 / 2 * (h.twistedLaplacian a) x +
        D / ‖x‖ * (γ x - ((Fintype.card ι : ℝ) - 1) / 2) * a x) := by
  have h0 : Δ (fun x => expansionWeight D γ x * a x) x = ∑ i, (OpenTest.deriv 𝒞 i
      (OpenTest.deriv 𝒞 i
      (OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D) a))) x :=
    laplacian_eq_sum_partialDeriv
      (OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D) a).smooth x
  by_cases hx : x ∈ 𝒞
  swap
  · have h1 : ∀ a : OpenTest 𝒞, a x = 0 := fun a => a.eq_zero x fun h => hx (a.2.2 h)
    simp only [h0, h1, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (h.cone.ne_zero x hx)
  have h1 : ∀ i, (OpenTest.deriv 𝒞 i (OpenTest.deriv 𝒞 i
      (OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D) a))) x =
      expansionWeight D γ x * ((h.twist i (h.twist i a)) x +
        2 * D * (OpenTest.deriv 𝒞 i (OpenTest.mul h.cone.isOpen
          (h.cone.contDiffOn_direction i) a)) x +
        2 * D / ‖x‖ * (x i * partialDeriv i (logPower γ) x) * a x -
        D * partialDeriv i (fun X : EuclideanSpace ℝ ι => X i / ‖X‖) x * a x +
        D ^ 2 / ‖x‖ ^ 2 * x i ^ 2 * a x) := by
    intro i
    rw [h.deriv_mul_expansionWeight, h.deriv_mul_expansionWeight]
    have h2 := congrArg (fun a : OpenTest 𝒞 => a x)
      (OpenTest.deriv_mul h.cone.isOpen (h.cone.contDiffOn_direction i) i a)
    simp only [OpenTest.add_apply, OpenTest.mul_apply] at h2
    simp only [map_add, map_smul, OpenTest.add_apply, OpenTest.mul_apply, OpenTest.smul_apply]
    simp only [twist, LinearMap.add_apply, OpenTest.add_apply, OpenTest.mul_apply, map_add, h2]
    field_simp
    ring
  simp only [h0, h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h.sum_mul_partialDeriv_logPower hx,
    sum_partialDeriv_direction (h.cone.ne_zero x hx), ← EuclideanSpace.real_norm_sq_eq]
  have h2 : ∑ i, (h.twist i (h.twist i a)) x = (h.twistedLaplacian a) x := by
    simp [twistedLaplacian]
  have h3 : ∑ i, (OpenTest.deriv 𝒞 i (OpenTest.mul h.cone.isOpen
      (h.cone.contDiffOn_direction i) a)) x = (OpenTest.divergence h.cone a) x := by
    rw [OpenTest.divergence_apply_eq, OpenTest.sum_apply]
  rw [h2, h3]
  field_simp
  ring

end IsConeExponent

end MolecularGround
