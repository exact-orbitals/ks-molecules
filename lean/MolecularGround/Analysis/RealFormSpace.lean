module

public import MolecularGround.Analysis.FormDensity
public import MolecularGround.Analysis.RealTestForms

/-!
# The closed form as a Hilbert space

Let `v` be in the class `𝒞₂` for real functions. The form `q_v(f) + s ∫ f²` with a large shift `s`
is an inner product on the test functions (`SemiboundedForm.Test`). By closability the completion
embeds into `L²` (`RealFormData.formEmbed_injective`). Its elements are the functions in the domain
of the closed form (`SemiboundedForm.domain_of_closureValue` and `closureValue_of_domain`). Hence
the closed form respects limits in `L²` (`RealFormData.hasClosedFormValue_of_tendsto`).
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

lemma integral_norm_sq_eq_norm_toLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : R3 → F} (hf : MemLp f 2 volume) : ∫ x, ‖f x‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [Lp.norm_toLp]
  exact (toReal_eLpNorm_sq hf).symm

/-- A real potential with a shift that makes the form on test functions larger than `∫ f²`. -/
structure SemiboundedForm where
  v : R3 → ℝ
  locallyIntegrable : LocallyIntegrable v volume
  shift : ℝ
  lower : ∀ f : R3 → ℝ, IsTest f → (1 - shift) * (∫ x, ‖f x‖ ^ 2) ≤ potentialForm v f

/-- A real potential in `𝒞₂` with such a shift. -/
structure RealFormData extends SemiboundedForm where
  closable : ∀ f : ℕ → R3 → ℝ, IsFormCauchy v f → TendstoL2 f 0 →
    Tendsto (fun k => potentialForm v (f k)) atTop (𝓝 0)

/-- The shift is `c + 1` for a lower bound `-c`. -/
def formDataOfInC2 (v : R3 → ℝ) (hv : InClosableClass ℝ v) : RealFormData where
  v := v
  locallyIntegrable := hv.locallyIntegrable
  shift := Classical.choose hv.bddBelow + 1
  lower f hf := (Classical.choose_spec hv.bddBelow f hf).trans_eq' (by ring)
  closable := hv.closable

/-- The test functions. -/
def testSubmodule : Submodule ℝ (R3 → ℝ) where
  carrier := {f | IsTest f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' _c _f hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- The test functions with the norm of the shifted form. -/
def SemiboundedForm.Test (_d : SemiboundedForm) : Type := testSubmodule

namespace SemiboundedForm

variable (d : SemiboundedForm)

instance : AddCommGroup d.Test := inferInstanceAs (AddCommGroup testSubmodule)
instance : Module ℝ d.Test := inferInstanceAs (Module ℝ testSubmodule)

/-- The function of a test vector. -/
def fn (x : d.Test) : R3 → ℝ := Subtype.val x

lemma fn_injective : Function.Injective d.fn := Subtype.val_injective
lemma fn_test (x : d.Test) : IsTest (d.fn x) := Subtype.property x
@[simp] lemma fn_add (x y : d.Test) : d.fn (x + y) = d.fn x + d.fn y := rfl
@[simp] lemma fn_sub (x y : d.Test) : d.fn (x - y) = d.fn x - d.fn y := rfl
@[simp] lemma fn_smul (c : ℝ) (x : d.Test) : d.fn (c • x) = c • d.fn x := rfl

/-- The inclusion of the test functions in `L²`. -/
def testL2 : d.Test →ₗ[ℝ] Lp ℝ 2 (volume : Measure R3) where
  toFun x := (d.fn_test x).memLp.toLp (d.fn x)
  map_add' _x _y := MemLp.toLp_add _ _
  map_smul' c _x := MemLp.toLp_const_smul c _

lemma testL2_injective : Function.Injective d.testL2 := fun x y h => d.fn_injective <|
  ((d.fn_test x).smooth.continuous.ae_eq_iff_eq volume (d.fn_test y).smooth.continuous).1
    ((MemLp.toLp_eq_toLp_iff (d.fn_test x).memLp (d.fn_test y).memLp).1 h)

/-- The shifted form as a bilinear form. -/
def testPair (x y : d.Test) : ℝ := ∫ z, formDensity d.v (-d.shift)
  (d.fn x) (fun i => partialDeriv i (d.fn x)) (d.fn y) (fun i => partialDeriv i (d.fn y)) z

lemma integral_testPair (x y : d.Test) :
    Integrable (formDensity d.v (-d.shift) (d.fn x) (fun i => partialDeriv i (d.fn x)) (d.fn y)
      fun i => partialDeriv i (d.fn y)) ∧
    d.testPair x y = 1 / 2 * (∫ z, ∑ i, partialDeriv i (d.fn x) z * partialDeriv i (d.fn y) z) +
      (∫ z, d.v z * (d.fn x z * d.fn y z)) - -d.shift * ∫ z, d.fn x z * d.fn y z :=
  integral_formDensity d.locallyIntegrable _ (.of_contDiff (d.fn_test x).smooth)
    (d.fn_test x).compact (.of_contDiff (d.fn_test y).smooth)

lemma testPair_add (x y z : d.Test) :
    d.testPair (x + y) z = d.testPair x z + d.testPair y z := by
  rw [testPair, testPair, testPair,
    ← integral_add (d.integral_testPair x z).1 (d.integral_testPair y z).1]
  congr 1
  ext w
  have h1 : ∀ i, partialDeriv i (d.fn x + d.fn y) w = _ :=
    partialDeriv_add ((d.fn_test x).smooth.differentiable (by simp) w)
      ((d.fn_test y).smooth.differentiable (by simp) w)
  simp only [formDensity, fn_add, h1, Pi.add_apply, Fin.sum_univ_three]
  ring

lemma testPair_smul (c : ℝ) (x y : d.Test) : d.testPair (c • x) y = c * d.testPair x y := by
  rw [testPair, testPair, ← integral_const_mul]
  congr 1
  ext w
  have h1 : ∀ i, partialDeriv i (c • d.fn x) w = c * partialDeriv i (d.fn x) w := fun i => by
    simp [partialDeriv, fderiv_const_smul ((d.fn_test x).smooth.differentiable (by simp) w)]
  simp only [formDensity, fn_smul, h1, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

lemma testPair_symm (x y : d.Test) : d.testPair x y = d.testPair y x := by
  simp only [testPair, formDensity, mul_comm]

lemma testPair_self (x : d.Test) :
    d.testPair x x = potentialForm d.v (d.fn x) + d.shift * ∫ z, ‖d.fn x z‖ ^ 2 := by
  simp only [(d.integral_testPair x x).2, potentialForm, Real.norm_eq_abs, sq_abs, ← sq]
  ring

lemma sqL2_le_testPair (x : d.Test) : ∫ z, ‖d.fn x z‖ ^ 2 ≤ d.testPair x x := by
  rw [testPair_self]
  linarith [d.lower (d.fn x) (d.fn_test x)]

/-- The shifted form is an inner product. -/
@[instance_reducible] def testCore : InnerProductSpace.Core ℝ d.Test where
  inner := d.testPair
  conj_inner_symm x y := by simpa using d.testPair_symm y x
  re_inner_nonneg x := (integral_nonneg fun z => sq_nonneg ‖d.fn x z‖).trans (d.sqL2_le_testPair x)
  add_left := d.testPair_add
  smul_left x y r := by simpa using d.testPair_smul r x y
  definite x hx := by
    have h := d.sqL2_le_testPair x
    rw [integral_norm_sq_eq_norm_toLp (d.fn_test x).memLp] at h
    exact d.testL2_injective ((norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (h.trans_eq hx) (sq_nonneg _)))).trans (map_zero _).symm)

instance : NormedAddCommGroup d.Test := d.testCore.toNormedAddCommGroup
instance : InnerProductSpace ℝ d.Test := InnerProductSpace.ofCore d.testCore.toCore

theorem test_norm_sq (x : d.Test) :
    ‖x‖ ^ 2 = potentialForm d.v (d.fn x) + d.shift * ∫ z, ‖d.fn x z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact d.testPair_self x

/-- The inclusion in `L²` does not increase the norm. -/
def testEmbedding : d.Test →L[ℝ] Lp ℝ 2 (volume : Measure R3) :=
  d.testL2.mkContinuous 1 fun x => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [← real_inner_self_eq_norm_sq x]
    exact (integral_norm_sq_eq_norm_toLp (d.fn_test x).memLp).symm.trans_le
      (d.sqL2_le_testPair x)

lemma qform_test_eq (x : d.Test) :
    potentialForm d.v (d.fn x) = ‖x‖ ^ 2 - d.shift * ‖d.testEmbedding x‖ ^ 2 := by
  have h := d.test_norm_sq x
  rw [integral_norm_sq_eq_norm_toLp (d.fn_test x).memLp] at h
  exact eq_sub_of_add_eq h.symm

lemma tendsto_testEmbedding {u : ℕ → d.Test} {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => d.testEmbedding (u n)) atTop (𝓝 (hf.toLp f)) ↔
      TendstoL2 (fun n => d.fn (u n)) f :=
  Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (d.fn_test (u n)).memLp) f hf

end SemiboundedForm

section Completion

variable {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]

lemma cauchySeq_iff_norm_sq {u : ℕ → E} :
    CauchySeq u ↔ Tendsto (fun p : ℕ × ℕ => ‖u p.1 - u p.2‖ ^ 2) atTop (𝓝 0) := by
  simp only [cauchySeq_iff_tendsto_dist_atTop_0, dist_eq_norm]
  refine ⟨fun h => by simpa using h.pow 2, fun h => ?_⟩
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp h

lemma cauchySeq_coe_iff {u : ℕ → E} : CauchySeq (fun n => (u n : Completion E)) ↔ CauchySeq u := by
  simp only [cauchySeq_iff_norm_sq, ← Completion.coe_sub, Completion.norm_coe]

/-- Every point of a completion is the limit of a sequence. -/
theorem exists_core_sequence (x : Completion E) :
    ∃ u : ℕ → E, Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe x)
  choose u hu using hv
  exact ⟨u, by simpa only [hu] using hlim⟩

/-- A closable map extends to an injective map on the completion. -/
theorem fromCompletion_injective [NormedSpace ℝ E] [NormedSpace ℝ H] [CompleteSpace H]
    (j : E →L[ℝ] H)
    (hj : ∀ u : ℕ → E, CauchySeq u → Tendsto (fun n => j (u n)) atTop (𝓝 0) →
      Tendsto (fun n => ‖u n‖) atTop (𝓝 0)) : Function.Injective j.fromCompletion := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, hu⟩ := exists_core_sequence x
  have h1 := (j.fromCompletion.continuous.tendsto x).comp hu
  simp only [Function.comp_def, ContinuousLinearMap.fromCompletion_apply_coe, hx] at h1
  have h2 := hu.norm
  simp only [Completion.norm_coe] at h2
  exact norm_eq_zero.1 (tendsto_nhds_unique h2
    (hj u (cauchySeq_coe_iff.1 hu.cauchySeq) h1))

end Completion

namespace SemiboundedForm

variable (d : SemiboundedForm)

/-- For a sequence that converges in `L²`, being Cauchy for the form and in the norm is the same. -/
theorem isFormCauchy_iff {u : ℕ → d.Test} (hu : CauchySeq fun n => d.testEmbedding (u n)) :
    IsFormCauchy d.v (fun n => d.fn (u n)) ↔ CauchySeq u := by
  have h := (cauchySeq_iff_norm_sq.1 hu).const_mul d.shift
  rw [mul_zero] at h
  have h1 : ∀ p : ℕ × ℕ, potentialForm d.v (d.fn (u p.1) - d.fn (u p.2)) = ‖u p.1 - u p.2‖ ^ 2 -
      d.shift * ‖d.testEmbedding (u p.1) - d.testEmbedding (u p.2)‖ ^ 2 := fun p => by
    rw [← fn_sub, qform_test_eq, map_sub]
  rw [cauchySeq_iff_norm_sq]
  refine ⟨fun h2 => ?_, fun h2 => ⟨fun n => d.fn_test _, ?_⟩⟩
  · simpa [h1] using h2.2.add h
  · simpa [h1] using h2.sub h

/-- The inclusion of the completed form space in `L²`. -/
def formEmbed : Completion d.Test →L[ℝ] Lp ℝ 2 (volume : Measure R3) :=
  d.testEmbedding.fromCompletion

lemma formEmbed_coe (x : d.Test) : d.formEmbed x = d.testEmbedding x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

lemma embedding_tendsto_of_completion {u : ℕ → d.Test} {y : Completion d.Test}
    (hu : Tendsto (fun n => (u n : Completion d.Test)) atTop (𝓝 y)) :
    Tendsto (fun n => d.testEmbedding (u n)) atTop (𝓝 (d.formEmbed y)) := by
  simpa only [Function.comp_def, formEmbed_coe] using (d.formEmbed.continuous.tendsto y).comp hu

lemma qform_tendsto_of_completion {u : ℕ → d.Test} {y : Completion d.Test}
    (hu : Tendsto (fun n => (u n : Completion d.Test)) atTop (𝓝 y)) :
    Tendsto (fun n => potentialForm d.v (d.fn (u n))) atTop
      (𝓝 (‖y‖ ^ 2 - d.shift * ‖d.formEmbed y‖ ^ 2)) := by
  simpa only [qform_test_eq, Completion.norm_coe] using
    (hu.norm.pow 2).sub (((d.embedding_tendsto_of_completion hu).norm.pow 2).const_mul d.shift)

/-- The limit of a sequence that is Cauchy for the form and converges in `L²`. -/
lemma exists_limit {u : ℕ → d.Test} {f : R3 → ℝ} (hf : MemLp f 2 volume)
    (hu : IsFormCauchy d.v fun n => d.fn (u n)) (hL : TendstoL2 (fun n => d.fn (u n)) f) :
    ∃ y : Completion d.Test, d.formEmbed y = hf.toLp f ∧
      Tendsto (fun n => (u n : Completion d.Test)) atTop (𝓝 y) := by
  have h1 := (d.tendsto_testEmbedding hf).2 hL
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_coe_iff.2 ((d.isFormCauchy_iff h1.cauchySeq).1 hu))
  exact ⟨y, tendsto_nhds_unique (d.embedding_tendsto_of_completion hy) h1, hy⟩

/-- A function in the domain of the closed form belongs to the completed form space. -/
theorem domain_of_closureValue {f : R3 → ℝ} {E : ℝ} (hf : MemLp f 2 volume)
    (h : HasClosedFormValue d.v f E) :
    ∃ y : Completion d.Test, d.formEmbed y = hf.toLp f ∧
      ‖y‖ ^ 2 - d.shift * ‖hf.toLp f‖ ^ 2 = E := by
  obtain ⟨u, hu, hL, hE⟩ := h
  obtain ⟨y, h1, h2⟩ := d.exists_limit (u := fun n => ⟨u n, hu.1 n⟩) hf hu hL
  exact ⟨y, h1, h1 ▸ tendsto_nhds_unique (d.qform_tendsto_of_completion h2) hE⟩

/-- An element of the completed form space is in the domain of the closed form. -/
theorem closureValue_of_domain {f : R3 → ℝ} (hf : MemLp f 2 volume) {y : Completion d.Test}
    (hy : d.formEmbed y = hf.toLp f) :
    HasClosedFormValue d.v f (‖y‖ ^ 2 - d.shift * ‖hf.toLp f‖ ^ 2) := by
  obtain ⟨u, hu⟩ := exists_core_sequence y
  have h1 := d.embedding_tendsto_of_completion hu
  refine ⟨fun n => d.fn (u n), (d.isFormCauchy_iff h1.cauchySeq).2
    (cauchySeq_coe_iff.1 hu.cauchySeq),
    (d.tendsto_testEmbedding hf).1 (hy ▸ h1), hy ▸ d.qform_tendsto_of_completion hu⟩

end SemiboundedForm

namespace RealFormData

open SemiboundedForm

variable (d : RealFormData)

theorem formEmbed_injective : Function.Injective d.formEmbed := by
  refine fromCompletion_injective _ fun u hu h0 => ?_
  have h1 := d.closable _ ((d.isFormCauchy_iff h0.cauchySeq).2 hu)
    ((d.tendsto_testEmbedding MemLp.zero).1 h0)
  have h2 := h1.add ((h0.norm.pow 2).const_mul d.shift)
  simpa [qform_test_eq, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto _).comp h2

/-- The norm in the completed form space. -/
lemma norm_sq_of_closureValue {f : R3 → ℝ} {E : ℝ} (hf : MemLp f 2 volume)
    (h : HasClosedFormValue d.v f E) {y : Completion d.Test} (hy : d.formEmbed y = hf.toLp f) :
    ‖y‖ ^ 2 = E + d.shift * ∫ x, f x ^ 2 := by
  obtain ⟨z, h1, h2⟩ := d.domain_of_closureValue hf h
  have h3 := integral_norm_sq_eq_norm_toLp hf
  simp only [Real.norm_eq_abs, sq_abs] at h3
  rw [h3, ← d.formEmbed_injective (h1.trans hy.symm)]
  linarith

/-- **The closed form respects limits in `L²`**, if the form tends to zero on the differences. -/
theorem hasClosedFormValue_of_tendsto {a : ℕ → R3 → ℝ} {f : R3 → ℝ} {D : ℕ × ℕ → ℝ} {E : ℕ → ℝ}
    {e : ℝ} (ha : ∀ k, MemLp (a k) 2 volume) (hf : MemLp f 2 volume) (hL : TendstoL2 a f)
    (hE : ∀ k, HasClosedFormValue d.v (a k) (E k)) (hE' : Tendsto E atTop (𝓝 e))
    (hD : ∀ p : ℕ × ℕ, HasClosedFormValue d.v (a p.1 - a p.2) (D p))
    (hD' : Tendsto D atTop (𝓝 0)) : HasClosedFormValue d.v f e := by
  choose y hy hyE using fun k => d.domain_of_closureValue (ha k) (hE k)
  have h1 : Tendsto (fun k => (ha k).toLp (a k)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' a ha f hf).2 hL
  have h2 : CauchySeq y := by
    refine cauchySeq_iff_norm_sq.2 ?_
    have h3 := hD'.add ((hL.tendsto_integral_sub_sq ha).const_mul d.shift)
    simp only [mul_zero, add_zero, Real.norm_eq_abs, sq_abs] at h3
    refine h3.congr fun p => (d.norm_sq_of_closureValue ((ha p.1).sub (ha p.2)) (hD p) ?_).symm
    rw [map_sub, hy, hy, MemLp.toLp_sub]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h2
  have h4 := tendsto_nhds_unique (((d.formEmbed.continuous.tendsto z).comp hz).congr hy) h1
  have h5 := ((hz.norm.pow 2).sub ((h1.norm.pow 2).const_mul d.shift)).congr hyE
  exact tendsto_nhds_unique h5 hE' ▸ d.closureValue_of_domain hf h4

end RealFormData

namespace DensityMatrix

variable {N : ℕ}

lemma integral_norm_sq_orbital {𝕜 : Type} [RCLike 𝕜] (γ : DensityMatrix 𝕜 N) {i : ℕ}
    (hi : γ.occupation i ≠ 0) : ∫ x, ‖γ.orbital i x‖ ^ 2 = 1 := by
  have h := γ.orthonormal i i hi hi
  simp only [inner_self_eq_norm_sq_to_K, ite_true, ← RCLike.ofReal_pow] at h
  rw [integral_ofReal] at h
  exact_mod_cast h

variable (γ : DensityMatrix ℝ N) (d : RealFormData) {i : ℕ}

/-- An orbital in the domain of the closed form as a vector of the completed form space. -/
lemma exists_orbital_vector (hi : γ.occupation i ≠ 0) {E : ℝ}
    (h : HasClosedFormValue d.v (γ.orbital i) E) : ∃ y : Completion d.Test,
      d.formEmbed y = (γ.memLp i hi).toLp (γ.orbital i) ∧ ‖y‖ ^ 2 = E + d.shift := by
  obtain ⟨y, h1, -⟩ := d.domain_of_closureValue (γ.memLp i hi) h
  have h2 := γ.integral_norm_sq_orbital hi
  simp only [Real.norm_eq_abs, sq_abs] at h2
  exact ⟨y, h1, by rw [d.norm_sq_of_closureValue _ h h1, h2, mul_one]⟩

/-- The value of the closed form at an orbital from its vector. -/
lemma hasClosedFormValue_orbital (hi : γ.occupation i ≠ 0) {y : Completion d.Test}
    (hy : d.formEmbed y =ᵐ[volume] γ.orbital i) :
    HasClosedFormValue d.v (γ.orbital i) (‖y‖ ^ 2 - d.shift) := by
  have h := d.closureValue_of_domain (γ.memLp i hi)
    (Lp.ext (hy.trans (γ.memLp i hi).coeFn_toLp.symm))
  rwa [← integral_norm_sq_eq_norm_toLp, γ.integral_norm_sq_orbital hi, mul_one] at h

end DensityMatrix

/-- The values of the closed form at the real and the imaginary part add up. -/
theorem HasClosedFormValue.re_im {v : R3 → ℝ} {f : R3 → ℂ} {E : ℝ} (hv : InClosableClass ℝ v)
    (hf : MemLp f 2 volume) (h : HasClosedFormValue v f E) :
    ∃ er ei : ℝ, HasClosedFormValue v (fun x => (f x).re) er ∧
      HasClosedFormValue v (fun x => (f x).im) ei ∧ er + ei = E := by
  obtain ⟨u, hC, hL, hE⟩ := h
  have hu := fun k => (hC.1 k).memLp
  obtain ⟨hr, hi⟩ := realFormCauchy_of_complex hv.locallyIntegrable hv.bddBelow hC hf hL
  have hR := hL.clm Complex.reCLM Complex.abs_re_le_norm hu hf
  have hI := hL.clm Complex.imCLM Complex.abs_im_le_norm hu hf
  let d := (formDataOfInC2 v hv).toSemiboundedForm
  obtain ⟨_, -, h1⟩ := d.exists_limit (u := fun n => ⟨_, hr.1 n⟩)
    (Complex.reCLM.comp_memLp' hf) hr hR
  obtain ⟨_, -, h2⟩ := d.exists_limit (u := fun n => ⟨_, hi.1 n⟩)
    (Complex.imCLM.comp_memLp' hf) hi hI
  replace h1 := d.qform_tendsto_of_completion h1
  replace h2 := d.qform_tendsto_of_completion h2
  exact ⟨_, _, ⟨_, hr, hR, h1⟩, ⟨_, hi, hI, h2⟩, tendsto_nhds_unique ((h1.add h2).congr fun k =>
    (potentialForm_re_im v hv.locallyIntegrable (hC.1 k)).symm) hE⟩

end MolecularGround
