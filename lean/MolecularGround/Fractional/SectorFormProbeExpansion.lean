module

public import MolecularGround.Fractional.SectorReducedShifted
public import MolecularGround.Fractional.ComplexCutoffParts

/-!
# Countable probes for the closed one-particle form

Apply Gram-Schmidt to the adjoint images of a dense sequence. The resulting
form-space basis has preimages spanning a dense subspace of physical space.
Thus finite coefficient mass detects actual membership in the form domain.
-/

open MeasureTheory UniformSpace
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace FormProbeExpansion

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure ProbeBasis (J : V →L[ℝ] H) where
  ι : Type
  countable : Countable ι
  b : HilbertBasis ι ℝ V
  p : ι → H
  basis_eq : ∀ i, J.adjoint (p i) = b i
  total : ∀ x : H, (∀ i, inner ℝ (p i) x = 0) → x = 0

open InnerProductSpace in
theorem exists_probeBasis [TopologicalSpace.SeparableSpace H] (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (hA : Function.Injective J.adjoint) :
    Nonempty (ProbeBasis J) := by
  classical
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq H
  let A := J.adjoint
  let v := A ∘ w
  let q := gramSchmidtNormed ℝ v
  let ι := {i : ℕ | q i ≠ 0}
  let y : ι → V := fun i => q i
  have hy : Orthonormal ℝ y := gramSchmidtNormed_orthonormal' v
  let S := Submodule.span ℝ (Set.range y)
  have hS : S = Submodule.span ℝ (Set.range v) := by
    rw [← span_gramSchmidt ℝ v, ← span_gramSchmidtNormed_range v]
    refine le_antisymm (Submodule.span_mono (by
      rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    by_cases h : q i = 0
    · change q i ∈ S
      rw [h]; exact S.zero_mem
    exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
  have hz : Sᗮ = ⊥ := by
    refine bot_unique fun x hx => ?_
    have he (u : H) : inner ℝ u (J x) = 0 := by
      refine hw.induction_on u (p := fun t => inner ℝ t (J x) = 0)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) fun k => ?_
      rw [← J.adjoint_inner_left]
      exact hx (v k) (hS.symm ▸ Submodule.subset_span ⟨k,rfl⟩)
    exact hJ ((inner_self_eq_zero.mp (he (J x))).trans (map_zero J).symm)
  have hmap : (Submodule.span ℝ (Set.range w)).map A.toLinearMap = S := by
    rw [hS, Submodule.map_span, ← Set.range_comp]
    rfl
  have hp (i : ι) : ∃ z, A z = y i := by
    have hm : y i ∈ (Submodule.span ℝ (Set.range w)).map A.toLinearMap :=
      hmap.symm ▸ Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨z,-,hz⟩ := Submodule.mem_map.mp hm
    exact ⟨z,hz⟩
  choose p hp using hp
  refine ⟨⟨ι, inferInstance, HilbertBasis.mkOfOrthogonalEqBot hy hz, p, fun i => ?_, ?_⟩⟩
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact hp i
  intro x hx
  have hP : (Submodule.span ℝ (Set.range p)).map A.toLinearMap = S := by
    rw [Submodule.map_span, ← Set.range_comp, show A.toLinearMap ∘ p = y from funext hp]
  have he : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range p) := by
    have h := congrArg (Submodule.comap A.toLinearMap) (hmap.trans hP.symm)
    rwa [Submodule.comap_map_eq_of_injective (f := A.toLinearMap) hA,
      Submodule.comap_map_eq_of_injective (f := A.toLinearMap) hA] at h
  have hk : Submodule.span ℝ (Set.range p) ≤ LinearMap.ker (innerSL ℝ x).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (real_inner_comm _ _).trans (hx i)
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine hw.induction_on x (p := fun t => inner ℝ x t = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun k => ?_
  exact hk (he ▸ Submodule.subset_span ⟨k,rfl⟩)

namespace ProbeBasis

variable {J : V →L[ℝ] H} (B : ProbeBasis J)

def mass (x : H) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (inner ℝ (B.p i) x ^ 2)

lemma mass_apply (z : V) : B.mass (J z) = ENNReal.ofReal (‖z‖ ^ 2) := by
  have hs : HasSum (fun i => inner ℝ (B.b i) z ^ 2) (‖z‖ ^ 2) := by
    simpa only [real_inner_comm z, ← sq, real_inner_self_eq_norm_sq] using
      B.b.hasSum_inner_mul_inner z z
  simp_rw [mass, ← J.adjoint_inner_left, B.basis_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

lemma mem_range {x : H} (h : B.mass x ≠ ∞) : ∃ z, J z = x := by
  have hs : Summable (fun i => inner ℝ (B.p i) x ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h
  have hm : Memℓp (fun i => inner ℝ (B.p i) x) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa using hs
  let u : lp (fun _ : B.ι => ℝ) 2 := ⟨_,hm⟩
  let z := B.b.repr.symm u
  refine ⟨z, sub_eq_zero.mp (B.total _ fun i => ?_)⟩
  rw [inner_sub_right, ← J.adjoint_inner_left, B.basis_eq, ← B.b.repr_apply_apply]
  unfold z
  rw [B.b.repr.apply_symm_apply, sub_eq_zero]

end ProbeBasis

abbrev RealSpatial := Lp ℝ 2 (volume : Measure R3)

lemma adjoint_injective (d : RealFormData) : Function.Injective d.formEmbed.adjoint := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp x).locallyIntegrable one_le_two) fun η hη hc => ?_
  let t : d.Test := ⟨η, hη, hc⟩
  have he := d.formEmbed.adjoint_inner_left (t : Completion d.Test) x
  rw [hx, inner_zero_left, d.formEmbed_coe, real_inner_comm] at he
  have ht : d.testEmbedding t =ᵐ[volume] η := (d.fn_test t).memLp.coeFn_toLp
  rw [inner_eq_integral_of_ae ht Filter.EventuallyEq.rfl] at he
  simpa only [Real.inner_apply, smul_eq_mul, mul_comm] using he.symm

lemma exists_form_basis (d : RealFormData) : Nonempty (ProbeBasis d.formEmbed) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology RealSpatial := inferInstance
  exact exists_probeBasis d.formEmbed d.formEmbed_injective (adjoint_injective d)

variable {f : R3 → ℂ} {d : RealFormData}

private lemma coefficient (p : RealSpatial) (hf : MemLp f 2 volume)
    (hr : MemLp (fun x => (f x).re) 2 volume) (hi : MemLp (fun x => (f x).im) 2 volume) :
    ‖∫ y, inner ℂ (Complex.ofReal (p y)) (f y)‖ ^ 2 =
      inner ℝ p (hr.toLp _) ^ 2 + inner ℝ p (hi.toLp _) ^ 2 := by
  have hu : MemLp (fun y => Complex.ofReal (p y)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' (Lp.memLp p)
  have h : Integrable (fun y => inner ℂ (Complex.ofReal (p y)) (f y)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (hf.toLp _)).congr ?_
    filter_upwards [hu.coeFn_toLp, hf.coeFn_toLp] with y hy hz
    rw [hy,hz]
  have h1 := integral_re h
  have h2 := integral_im h
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2
  rw [norm_sq_eq_re_im, ← h1, ← h2,
    inner_eq_integral_of_ae Filter.EventuallyEq.rfl hr.coeFn_toLp,
    inner_eq_integral_of_ae Filter.EventuallyEq.rfl hi.coeFn_toLp]
  simp [RCLike.inner_apply]

private lemma data_closable (d : RealFormData) : InClosableClass ℝ d.v :=
  ⟨d.locallyIntegrable, ⟨d.shift - 1, fun f hf => by
    rw [neg_sub]
    exact d.lower f hf⟩, d.closable⟩

lemma value_eq_mass (B : ProbeBasis d.formEmbed) (hf : MemLp f 2 volume)
    (hr : MemLp (fun x => (f x).re) 2 volume) (hi : MemLp (fun x => (f x).im) 2 volume) :
    shiftedOrbitalValue d.v d.shift f =
      B.mass (hr.toLp _) + B.mass (hi.toLp _) := by
  by_cases h : ∃ E, HasClosedFormValue d.v f E
  · obtain ⟨E,hE⟩ := h
    obtain ⟨r,i,hrE,hiE,he⟩ := hE.re_im (data_closable d) hf
    obtain ⟨x,hx,-⟩ := d.domain_of_closureValue hr hrE
    obtain ⟨y,hy,-⟩ := d.domain_of_closureValue hi hiE
    have hn : (∫ x, (f x).re ^ 2) + (∫ x, (f x).im ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
      rw [← integral_add hr.integrable_sq hi.integrable_sq]
      exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_im (f x)).symm)
    rw [shiftedOrbitalValue_eq ((inClosableClass_complex_iff_real d.v).mpr (data_closable d)) hf hE,
      ← hx, ← hy, B.mass_apply, B.mass_apply, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      d.norm_sq_of_closureValue hr hrE hx, d.norm_sq_of_closureValue hi hiE hy]
    congr 1
    rw [← he, ← hn]
    ring
  · have : IsEmpty {e : ℝ // HasClosedFormValue d.v f e} := ⟨fun e => h ⟨e.1,e.2⟩⟩
    rw [shiftedOrbitalValue, iInf_of_isEmpty, sInf_empty]
    symm
    by_contra hn
    have hr' : B.mass (hr.toLp _) ≠ ∞ := fun h' => hn (by rw [h', top_add])
    have hi' : B.mass (hi.toLp _) ≠ ∞ := fun h' => hn (by rw [h', add_top])
    obtain ⟨x,hx⟩ := B.mem_range hr'
    obtain ⟨y,hy⟩ := B.mem_range hi'
    exact h ⟨_, closedFormValue_of_real_imaginary d.locallyIntegrable hf
      (d.closureValue_of_domain hr hx) (d.closureValue_of_domain hi hy)⟩

def ofBasis (B : ProbeBasis d.formEmbed) : FormProbeExpansion d.v d.shift where
  ι := B.ι
  countable := B.countable
  probe i y := Complex.ofReal (B.p i y)
  memLp i := Complex.ofRealCLM.comp_memLp' (Lp.memLp (B.p i))
  eval f hf := by
    have hr : MemLp (fun x => (f x).re) 2 volume := Complex.reCLM.comp_memLp' hf
    have hi : MemLp (fun x => (f x).im) 2 volume := Complex.imCLM.comp_memLp' hf
    simp_rw [value_eq_mass B hf hr hi, fun i => coefficient (B.p i) hf hr hi,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact tsum_add.symm

theorem exists_of_data (d : RealFormData) : Nonempty (FormProbeExpansion d.v d.shift) := by
  obtain ⟨B⟩ := exists_form_basis d
  exact ⟨ofBasis B⟩

theorem exists_of_valid {v : R3 → ℝ} {s : ℝ} (hv : InClosableClass ℂ v)
    (hs : ValidFormShift ℂ v s) : Nonempty (FormProbeExpansion v (s + 1)) := by
  have hr := (inClosableClass_complex_iff_real v).mp hv
  have hlow (f : R3 → ℝ) (hf : IsTest f) :
      (1 - (s + 1)) * (∫ x, ‖f x‖ ^ 2) ≤ potentialForm v f := by
    have h := hs _ (hf.clm Complex.ofRealCLM)
    change 0 ≤ potentialForm v (fun x => Complex.ofReal (f x)) +
      s * ∫ x, ‖Complex.ofReal (f x)‖ ^ 2 at h
    simp only [Complex.norm_real, potentialForm_ofReal v hf] at h
    linarith
  let d : RealFormData := ⟨⟨v, hr.locallyIntegrable, s + 1, hlow⟩, hr.closable⟩
  exact exists_of_data d

end FormProbeExpansion
end MolecularGround.Fractional
