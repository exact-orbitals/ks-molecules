module

public import MolecularGround.Statements.Potential
public import MolecularGround.Analysis.PartialDeriv
public import MolecularGround.Analysis.L2Limit

/-!
# Real and imaginary parts of the test form

For a real potential the form on a complex test function is the sum of its values at the real and
the imaginary part. So a potential is in `𝒞₂` for complex functions exactly if it is in `𝒞₂` for
real functions (`inClosableClass_complex_iff_real`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

lemma IsTest.clm {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : R3 → F}
    (hf : IsTest f) (L : F →L[ℝ] F') : IsTest (fun x => L (f x)) :=
  ⟨L.contDiff.comp hf.smooth, hf.compact.comp_left L.map_zero⟩

lemma partialDeriv_clm {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : R3 → F}
    (L : F →L[ℝ] F') (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv i (fun y => L (f y)) x = L (partialDeriv i f x) := by
  unfold partialDeriv
  change (fderiv ℝ (L ∘ f) x) _ = _
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

lemma IsTest.integrable_partialDeriv_sq {𝕜 : Type} [RCLike 𝕜] {f : R3 → 𝕜}
    (hf : IsTest f) (i : Fin 3) : Integrable fun x => ‖partialDeriv i f x‖ ^ 2 := by
  have hd := hf.partialDeriv i
  have hcont : Continuous (fun x => ‖partialDeriv i f x‖ ^ 2) :=
    hd.smooth.continuous.norm.pow 2
  have hcomp : HasCompactSupport (fun x => ‖partialDeriv i f x‖ ^ 2) :=
    hd.compact.comp_left (g := fun z : 𝕜 => ‖z‖ ^ 2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hcomp

lemma IsTest.integrable_potential {𝕜 : Type} [RCLike 𝕜] {v : R3 → ℝ} {f : R3 → 𝕜}
    (hf : IsTest f) (hv : LocallyIntegrable v volume) :
    Integrable fun x => v x * ‖f x‖ ^ 2 := by
  have hc := hf.smooth.continuous.norm.pow 2
  have hcp : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    hf.compact.comp_left (g := fun z : 𝕜 => ‖z‖ ^ 2) (by simp)
  simpa [smul_eq_mul, mul_comm] using
    hv.integrable_smul_left_of_hasCompactSupport hc hcp

lemma potentialForm_ofReal (v : R3 → ℝ) {f : R3 → ℝ} (hf : IsTest f) :
    potentialForm v (fun x => (f x : ℂ)) = potentialForm v f := by
  have h : ∀ i x, partialDeriv i (fun x => (f x : ℂ)) x = (↑(partialDeriv i f x) : ℂ) :=
    fun i x => partialDeriv_clm Complex.ofRealCLM (hf.smooth.differentiable (by simp) x) i
  simp only [potentialForm, h, Complex.norm_real]

lemma potentialForm_re_im (v : R3 → ℝ) (hv : LocallyIntegrable v volume)
    {f : R3 → ℂ} (hf : IsTest f) :
    potentialForm v f = potentialForm v (fun x => (f x).re) +
      potentialForm v (fun x => (f x).im) := by
  have hr : IsTest (fun x => (f x).re) := hf.clm Complex.reCLM
  have hi : IsTest (fun x => (f x).im) := hf.clm Complex.imCLM
  have hkin : ∀ x, (∑ i, ‖partialDeriv i f x‖ ^ 2) =
      (∑ i, ‖partialDeriv i (fun y => (f y).re) x‖ ^ 2) +
      (∑ i, ‖partialDeriv i (fun y => (f y).im) x‖ ^ 2) := by
    intro x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e1 := partialDeriv_clm Complex.reCLM
      (hf.smooth.differentiable (by simp) x) i
    have e2 := partialDeriv_clm Complex.imCLM
      (hf.smooth.differentiable (by simp) x) i
    change partialDeriv i (fun y => (f y).re) x = _ at e1
    change partialDeriv i (fun y => (f y).im) x = _ at e2
    rw [e1, e2, Complex.reCLM_apply, Complex.imCLM_apply, norm_sq_eq_re_im,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hpot : ∀ x, v x * ‖f x‖ ^ 2 =
      v x * ‖(f x).re‖ ^ 2 + v x * ‖(f x).im‖ ^ 2 := by
    intro x
    rw [norm_sq_eq_re_im, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  unfold potentialForm
  simp only [hkin, hpot]
  rw [integral_add (integrable_finsetSum _ fun i _ => hr.integrable_partialDeriv_sq i)
    (integrable_finsetSum _ fun i _ => hi.integrable_partialDeriv_sq i),
    integral_add (hr.integrable_potential hv) (hi.integrable_potential hv)]
  ring

lemma isTest_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : R3 → F} (hf : IsTest f) (hg : IsTest g) : IsTest (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact⟩

lemma partialDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : R3 → F}
    (hf : IsTest f) (hg : IsTest g) (i : Fin 3) (x : R3) :
    partialDeriv i (f - g) x = partialDeriv i f x - partialDeriv i g x := by
  simp [partialDeriv, fderiv_sub (hf.smooth.differentiable (by simp) x)
    (hg.smooth.differentiable (by simp) x)]

/-- A real linear map that does not increase the norm keeps limits in `L²`. -/
lemma TendstoL2.clm {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] (L : 𝕜 →L[ℝ] 𝕜')
    (hL : ∀ z, ‖L z‖ ≤ ‖z‖) {f : ℕ → R3 → 𝕜} {g : R3 → 𝕜} (hf : ∀ k, MemLp (f k) 2 volume)
    (hg : MemLp g 2 volume) (h : TendstoL2 f g) :
    TendstoL2 (fun k x => L (f k x)) fun x => L (g x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => ?_
  refine eLpNorm_mono_ae ((L.comp_memLp' (hf k)).sub (L.comp_memLp' hg)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simpa only [Pi.sub_apply, Function.comp_apply, map_sub] using hL (f k x - g x)

/-- The squared distances of a sequence with a limit in `L²` tend to zero. -/
lemma TendstoL2.tendsto_integral_sub_sq {𝕜 : Type} [RCLike 𝕜] {f : ℕ → R3 → 𝕜} {g : R3 → 𝕜}
    (hf : ∀ k, MemLp (f k) 2 volume) (h : TendstoL2 f g) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖f p.1 x - f p.2 x‖ ^ 2) atTop (𝓝 0) := by
  have h1 := (Tendsto.comp h tendsto_fst).add (Tendsto.comp h tendsto_snd)
  rw [prod_atTop_atTop_eq, add_zero] at h1
  have h2 : Tendsto (fun p : ℕ × ℕ => eLpNorm (f p.1 - f p.2) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun p => ?_
    rw [show f p.1 - f p.2 = (f p.1 - g) + -(f p.2 - g) by abel]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq (by rw [eLpNorm_neg]; rfl)
  have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).pow 2
  simp only [ENNReal.toReal_zero, zero_pow two_ne_zero] at h3
  exact h3.congr fun p => toReal_eLpNorm_sq ((hf p.1).sub (hf p.2))

lemma realFormCauchy_of_complex {v : R3 → ℝ} {f : ℕ → R3 → ℂ} {g : R3 → ℂ}
    (hv : LocallyIntegrable v volume)
    (hbound : ∃ c : ℝ, ∀ f : R3 → ℝ, IsTest f → -c * ∫ x, ‖f x‖ ^ 2 ≤ potentialForm v f)
    (hf : IsFormCauchy v f) (hg : MemLp g 2 volume) (hL2 : TendstoL2 f g) :
    IsFormCauchy v (fun k x => (f k x).re) ∧
      IsFormCauchy v (fun k x => (f k x).im) := by
  obtain ⟨c, hc⟩ := hbound
  have hm := fun k => (hf.1 k).memLp
  have hr : ∀ k, IsTest (fun x => (f k x).re) := fun k => (hf.1 k).clm Complex.reCLM
  have hi : ∀ k, IsTest (fun x => (f k x).im) := fun k => (hf.1 k).clm Complex.imCLM
  have hR := (hL2.clm Complex.reCLM Complex.abs_re_le_norm hm hg).tendsto_integral_sub_sq
    fun k => (hr k).memLp
  have hI := (hL2.clm Complex.imCLM Complex.abs_im_le_norm hm hg).tendsto_integral_sub_sq
    fun k => (hi k).memLp
  have hs : ∀ p : ℕ × ℕ, potentialForm v (f p.1 - f p.2) =
      potentialForm v ((fun x => (f p.1 x).re) - fun x => (f p.2 x).re) +
      potentialForm v ((fun x => (f p.1 x).im) - fun x => (f p.2 x).im) := fun p => by
    convert potentialForm_re_im v hv (isTest_sub (hf.1 p.1) (hf.1 p.2)) using 3
  have h1 := fun p : ℕ × ℕ => hc _ (isTest_sub (hr p.1) (hr p.2))
  have h2 := fun p : ℕ × ℕ => hc _ (isTest_sub (hi p.1) (hi p.2))
  simp only [Pi.sub_apply] at h1 h2
  have key : ∀ {q q₁ q₂ m₁ m₂ : ℕ × ℕ → ℝ}, Tendsto q atTop (𝓝 0) → Tendsto m₁ atTop (𝓝 0) →
      Tendsto m₂ atTop (𝓝 0) → (∀ p, q p = q₁ p + q₂ p) → (∀ p, -c * m₁ p ≤ q₁ p) →
      (∀ p, -c * m₂ p ≤ q₂ p) → Tendsto q₁ atTop (𝓝 0) := by
    intro q q₁ q₂ m₁ m₂ hq hm₁ hm₂ h h₁ h₂
    have hl := hm₁.const_mul (-c)
    have hu := hq.add (hm₂.const_mul c)
    simp only [mul_zero, add_zero] at hl hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu h₁ fun p => by
      have := h₂ p
      have := h p
      dsimp only
      linarith
  exact ⟨⟨hr, key hf.2 hR hI hs h1 h2⟩,
    ⟨hi, key hf.2 hI hR (fun p => (hs p).trans (add_comm _ _)) h2 h1⟩⟩

lemma inClosableClass_complex_iff_real (v : R3 → ℝ) :
    InClosableClass ℂ v ↔ InClosableClass ℝ v := by
  constructor
  · intro h
    refine ⟨h.locallyIntegrable, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h.bddBelow
      refine ⟨c, fun f hf => ?_⟩
      have h1 := hc (fun x => (f x : ℂ)) (hf.clm Complex.ofRealCLM)
      simpa only [Complex.norm_real, potentialForm_ofReal v hf] using h1
    · intro f hf hL2
      have hfC : IsFormCauchy v (fun k x => (f k x : ℂ)) := by
        refine ⟨fun k => (hf.1 k).clm Complex.ofRealCLM, hf.2.congr fun p => ?_⟩
        convert (potentialForm_ofReal v (isTest_sub (hf.1 p.1) (hf.1 p.2))).symm using 2
        ext x
        simp
      have hL2C := hL2.clm Complex.ofRealCLM (fun z => (Complex.norm_real z).le)
        (fun k => (hf.1 k).memLp) MemLp.zero
      have hq := h.closable _ hfC (by
        simpa only [Pi.zero_apply, map_zero, Pi.zero_def, Complex.ofRealCLM_apply] using hL2C)
      exact hq.congr fun k => potentialForm_ofReal v (hf.1 k)
  · intro h
    refine ⟨h.locallyIntegrable, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h.bddBelow
      refine ⟨c, fun f hf => ?_⟩
      have hr : IsTest (fun x => (f x).re) := hf.clm Complex.reCLM
      have hi : IsTest (fun x => (f x).im) := hf.clm Complex.imCLM
      rw [potentialForm_re_im v h.locallyIntegrable hf]
      have e : (∫ x, ‖f x‖ ^ 2) =
          (∫ x, ‖(f x).re‖ ^ 2) + ∫ x, ‖(f x).im‖ ^ 2 := by
        simp only [norm_sq_eq_re_im, Real.norm_eq_abs, sq_abs]
        exact integral_add hr.memLp.integrable_sq hi.memLp.integrable_sq
      rw [e, mul_add]
      exact add_le_add (hc _ hr) (hc _ hi)
    · intro f hf hL2
      obtain ⟨hr, hi⟩ := realFormCauchy_of_complex h.locallyIntegrable h.bddBelow hf MemLp.zero hL2
      have hmR := hL2.clm Complex.reCLM Complex.abs_re_le_norm
        (fun k => (hf.1 k).memLp) MemLp.zero
      have hmI := hL2.clm Complex.imCLM Complex.abs_im_le_norm
        (fun k => (hf.1 k).memLp) MemLp.zero
      have hqR := h.closable _ hr (by
        simpa only [Pi.zero_apply, map_zero, Pi.zero_def, Complex.reCLM_apply] using hmR)
      have hqI := h.closable _ hi (by
        simpa only [Pi.zero_apply, map_zero, Pi.zero_def, Complex.imCLM_apply] using hmI)
      simpa only [add_zero, ← potentialForm_re_im v h.locallyIntegrable] using
        (hqR.add hqI).congr fun k => (potentialForm_re_im v h.locallyIntegrable (hf.1 k)).symm

lemma HasClosedFormValue.ofReal {v f E} (hf : MemLp f 2 volume)
    (h : HasClosedFormValue (𝕜 := ℝ) v f E) :
    HasClosedFormValue (𝕜 := ℂ) v (fun x => (f x : ℂ)) E := by
  obtain ⟨u, hu, hL2, hq⟩ := h
  refine ⟨fun k x => (u k x : ℂ), ⟨fun k => (hu.1 k).clm Complex.ofRealCLM, ?_⟩,
    hL2.clm Complex.ofRealCLM (fun z => (Complex.norm_real z).le)
      (fun k => (hu.1 k).memLp) hf, ?_⟩
  · refine hu.2.congr fun p => ?_
    convert (potentialForm_ofReal v (isTest_sub (hu.1 p.1) (hu.1 p.2))).symm using 2
    ext x
    simp
  · exact hq.congr fun k => (potentialForm_ofReal v (hu.1 k)).symm

end MolecularGround
