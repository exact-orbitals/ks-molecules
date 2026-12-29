module

public import MolecularGround.Fractional.SlaterCoreEnergy

/-!
# Simultaneous core approximation for finite Slater determinants

The approximants need not be normalized to belong to the sector core.
Their full spin Gram matrix converges to the identity.
-/

open MeasureTheory Equiv Filter Topology
open scoped ComplexConjugate ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ} {v : R3 → ℝ}

/-- One common approximation index for all rows and spins. -/
structure SlaterApprox (F : SlaterFamily n) (v : R3 → ℝ) (E : Fin n → Fin 2 → ℝ) where
  row : ℕ → Fin n → Fin 2 → R3 → ℂ
  core : ∀ i s, IsFormCauchy v (fun k => row k i s)
  strong : ∀ i s, TendstoL2 (fun k => row k i s) (F.orbital i s)
  value : ∀ i s, Tendsto (fun k => potentialForm v (row k i s)) atTop (𝓝 (E i s))

namespace SlaterApprox

variable {F : SlaterFamily n} {E : Fin n → Fin 2 → ℝ}

theorem exists_of_closed (h : ∀ i s, HasClosedFormValue v (F.orbital i s) (E i s)) :
    Nonempty (SlaterApprox F v E) := by
  choose u hu hl he using h
  exact ⟨⟨fun k i s => u i s k, hu, hl, he⟩⟩

theorem exists_of_occupied {N : ℝ} {Y : DensityMatrix ℂ N}
    (l : Fin n ↪ ℕ × Fin 2) (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    {e : ℕ → ℝ} (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i)) :
    Nonempty (SlaterApprox (SlaterFamily.ofOccupied Y l h) v
      (fun i s => if s = (l i).2 then e (l i).1 else 0)) := by
  apply exists_of_closed
  intro i s
  by_cases hs : s = (l i).2
  · simpa [SlaterFamily.ofOccupied, hs] using he _ (h i)
  · simp only [SlaterFamily.ofOccupied, ite_eq_right hs]
    refine ⟨fun _ _ => 0, ⟨fun _ => ⟨contDiff_const, HasCompactSupport.zero⟩, ?_⟩, ?_, ?_⟩
    · simp [potentialForm, partialDeriv]
    · simp [TendstoL2]
    · simp [potentialForm, partialDeriv]

variable (A : SlaterApprox F v E)

lemma test (k : ℕ) (i : Fin n) (s : Fin 2) : IsTest (A.row k i s) := (A.core i s).1 k

lemma limit (i : Fin n) (s : Fin 2) :
    L2Limit Set.univ (fun k => A.row k i s) (F.orbital i s) :=
  ⟨fun k => (A.test k i s).memLp, F.memLp i s, A.strong i s, by simp, by simp⟩

private lemma inner_limit {α : Type} [MeasureSpace α] {u w : ℕ → α → ℂ}
    {f g : α → ℂ} (h : L2Limit Set.univ u f) (h' : L2Limit Set.univ w g) :
    Tendsto (fun k => ∫ x, inner ℂ (u k x) (w k x)) atTop (𝓝 (∫ x, inner ℂ (f x) (g x))) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w h'.memLp g h'.memLp_limit).2 h'.tendsto
  simpa only [fun k => inner_eq_integral_of_ae (𝕜 := ℂ) (h.memLp k).coeFn_toLp
    (h'.memLp k).coeFn_toLp, inner_eq_integral_of_ae (𝕜 := ℂ) h.memLp_limit.coeFn_toLp
      h'.memLp_limit.coeFn_toLp] using h1.inner (𝕜 := ℂ) h2

lemma gram (i j : Fin n) :
    Tendsto (fun k => ∑ s, ∫ y, inner ℂ (A.row k i s y) (A.row k j s y))
      atTop (𝓝 (if i = j then 1 else 0)) := by
  rw [← F.orthonormal]
  exact tendsto_finsetSum _ fun s _ => inner_limit (A.limit i s) (A.limit j s)

lemma energy_sum :
    Tendsto (fun k => ∑ i, ∑ s, potentialForm v (A.row k i s)) atTop (𝓝 (∑ i, ∑ s, E i s)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun s _ => A.value i s

lemma cauchy_sum :
    Tendsto (fun kl : ℕ × ℕ => ∑ i, ∑ s, potentialForm v (A.row kl.1 i s - A.row kl.2 i s))
      atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun s _ => (A.core i s).2))

private lemma product_inner {u w : ℕ → Fin n → R3 → ℂ} {f g : Fin n → R3 → ℂ}
    (hu : ∀ i, L2Limit Set.univ (fun k => u k i) (f i))
    (hw : ∀ i, L2Limit Set.univ (fun k => w k i) (g i)) :
    Tendsto (fun k => ∫ x : Config n, inner ℂ (∏ i, u k i (pos x i)) (∏ i, w k i (pos x i)))
      atTop (𝓝 (∫ x : Config n, inner ℂ (∏ i, f i (pos x i)) (∏ i, g i (pos x i)))) := by
  have he (a b : Fin n → R3 → ℂ) :
      (∫ x : Config n, inner ℂ (∏ i, a i (pos x i)) (∏ i, b i (pos x i))) =
        ∏ i, ∫ y, inner ℂ (a i y) (b i y) := by
    rw [← integral_pos_prod (fun i y => inner ℂ (a i y) (b i y))]
    simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  simp_rw [he]
  exact tendsto_finsetProd _ fun i _ => inner_limit (hu i) (hw i)

private lemma product_limit {u : ℕ → Fin n → R3 → ℂ} {f : Fin n → R3 → ℂ}
    (hu : ∀ i, L2Limit Set.univ (fun k => u k i) (f i)) :
    L2Limit Set.univ (fun k (x : Config n) => ∏ i, u k i (pos x i))
      (fun x => ∏ i, f i (pos x i)) := by
  let U := fun k (x : Config n) => ∏ i, u k i (pos x i)
  let V := fun x : Config n => ∏ i, f i (pos x i)
  have hm (k) : MemLp (U k) 2 volume :=
    memLp_pos_prod (f := u k) (fun i => (hu i).memLp k)
  have hf : MemLp V 2 volume := memLp_pos_prod (f := f) (fun i => (hu i).memLp_limit)
  have hconst (i) : L2Limit Set.univ (fun _ : ℕ => f i) (f i) :=
    ⟨fun _ => (hu i).memLp_limit, (hu i).memLp_limit, by simp, by simp, by simp⟩
  let a := fun k => (hm k).toLp (U k)
  let b := hf.toLp V
  have h₁ : Tendsto (fun k => inner ℂ (a k) (a k)) atTop (𝓝 (inner ℂ b b)) := by
    simp only [a, b, fun k => inner_eq_integral_of_ae (𝕜 := ℂ) (hm k).coeFn_toLp
      (hm k).coeFn_toLp, inner_eq_integral_of_ae (𝕜 := ℂ) hf.coeFn_toLp hf.coeFn_toLp]
    exact product_inner hu hu
  have h₂ : Tendsto (fun k => inner ℂ (a k) b) atTop (𝓝 (inner ℂ b b)) := by
    simp only [a, b, fun k => inner_eq_integral_of_ae (𝕜 := ℂ) (hm k).coeFn_toLp
      hf.coeFn_toLp, inner_eq_integral_of_ae (𝕜 := ℂ) hf.coeFn_toLp hf.coeFn_toLp]
    exact product_inner (w := fun _ => f) hu hconst
  have hsq : Tendsto (fun k => ‖a k - b‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h := ((Complex.continuous_re.tendsto _ |>.comp h₁).sub
      ((Complex.continuous_re.tendsto _ |>.comp h₂).const_mul 2)).add_const (inner ℂ b b).re
    rw [show (inner ℂ b b).re - 2 * (inner ℂ b b).re + (inner ℂ b b).re = 0 by ring] at h
    exact h
  have h : Tendsto a atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact ⟨hm, hf, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hm V hf).1 h, by simp, by simp⟩

private lemma const_mul_limit {α : Type} [MeasureSpace α] {u : ℕ → α → ℂ} {f : α → ℂ}
    (h : L2Limit Set.univ u f) (c : ℂ) :
    L2Limit Set.univ (fun k x => c * u k x) (fun x => c * f x) := by
  refine ⟨fun k => (h.memLp k).const_mul c, h.memLp_limit.const_mul c, ?_, by simp, by simp⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k x => c • u k x)
    (fun k => (h.memLp k).const_smul c) (fun x => c • f x) (h.memLp_limit.const_smul c)).1
  simpa only [← MemLp.toLp_const_smul] using! ht.const_smul c

def term (k : ℕ) (π : Perm (Fin n)) (σ : Spins n) (x : Config n) : ℂ :=
  ∏ j, A.row k (π j) (σ j) (pos x j)

def wave (k : ℕ) (σ : Spins n) (x : Config n) : ℂ :=
  (Real.sqrt n.factorial : ℂ)⁻¹ *
    Matrix.det (Matrix.of fun i j => A.row k i (σ j) (pos x j))

lemma wave_eq_sum (k : ℕ) (σ : Spins n) (x : Config n) :
    A.wave k σ x = ∑ π, SlaterFamily.coeff π * A.term k π σ x := by
  simp only [wave, Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, SlaterFamily.coeff,
    term, mul_assoc]

lemma wave_limit (σ : Spins n) : L2Limit Set.univ (fun k => A.wave k σ) (F.wave σ) := by
  have h (π : Perm (Fin n)) : L2Limit Set.univ (fun k => A.term k π σ) (F.term π σ) :=
    product_limit (u := fun k i => A.row k (π i) (σ i)) (f := fun i => F.orbital (π i) (σ i))
      (fun i => A.limit (π i) (σ i))
  rw [show (fun k => A.wave k σ) = _ from funext fun k => funext (A.wave_eq_sum k σ),
    show F.wave σ = _ from funext (F.wave_eq_sum σ)]
  exact L2Limit.sum (s := Finset.univ) fun π _ => const_mul_limit (h π) (SlaterFamily.coeff π)

lemma isTest_term (k : ℕ) (π : Perm (Fin n)) (σ : Spins n) :
    IsTest (A.term k π σ) := by
  constructor
  · exact contDiff_prod (f := fun i x => A.row k (π i) (σ i) (pos x i)) fun i _ =>
      (A.test k _ _).smooth.comp (posL i).contDiff
  · let assemble (y : Fin n → R3) : Config n := WithLp.toLp 2 (fun p => y p.1 p.2)
    have hc : Continuous assemble := by
      unfold assemble
      fun_prop
    have hk := isCompact_univ_pi (s := fun i => tsupport (A.row k (π i) (σ i)))
      (fun i => (A.test k _ _).compact)
    refine HasCompactSupport.of_support_subset_isCompact (hk.image hc) fun x hx => ?_
    refine ⟨pos x, fun i _ => subset_tsupport _ ?_, rfl⟩
    intro h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)

lemma isSectorTest (k : ℕ) : IsSectorTest (A.wave k) := by
  constructor
  · intro σ
    rw [show A.wave k σ = _ from funext (A.wave_eq_sum k σ)]
    suffices ∀ t : Finset (Perm (Fin n)),
        IsTest (fun x => ∑ π ∈ t, SlaterFamily.coeff π * A.term k π σ x) from this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
    | @insert π t h ih =>
      simp only [Finset.sum_insert h]
      have hp := A.isTest_term k π σ
      exact ⟨(contDiff_const.mul hp.smooth).add ih.smooth,
        (hp.compact.mul_left (f := fun _ => SlaterFamily.coeff π)).add ih.compact⟩
  · intro π σ
    refine ae_of_all _ fun x => ?_
    let M := Matrix.of fun i j => A.row k i (σ j) (pos x j)
    change _ * (M.submatrix id π).det = _ * (_ * M.det)
    rw [Matrix.det_permute']
    ring

theorem hasClosedSectorValue_of_limits {shift e : ℝ}
    (hc : Tendsto (fun p : ℕ × ℕ => noninteractingSectorCore v shift
      (A.wave p.1 - A.wave p.2)) atTop (𝓝 0))
    (he : Tendsto (fun k => noninteractingSectorCore v shift (A.wave k)) atTop (𝓝 e)) :
    HasClosedNoninteractingSectorValue v shift F.wave e :=
  ⟨A.wave, A.isSectorTest, hc, fun σ => (A.wave_limit σ).tendsto, he⟩


open UniformSpace

/-- The pointwise sesquilinear density in the tested coordinate. -/
def pairDensity (w : R3 → ℝ) (shift : ℝ) (f g : R3 → ℂ) (x : R3) : ℂ :=
  (1 / 2 : ℂ) * ∑ a, inner ℂ (partialDeriv a f x) (partialDeriv a g x) +
    Complex.ofReal (w x + shift) * inner ℂ (f x) (g x)

private def realPairDensity (d : SemiboundedForm) (f g : d.Test) :=
  formDensity d.v (-d.shift) (d.fn f) (fun a => partialDeriv a (d.fn f))
    (d.fn g) (fun a => partialDeriv a (d.fn g))

private def realTest (d : SemiboundedForm) {f : R3 → ℂ} (hf : IsTest f) : d.Test :=
  ⟨_, hf.clm Complex.reCLM⟩

private def imagTest (d : SemiboundedForm) {f : R3 → ℂ} (hf : IsTest f) : d.Test :=
  ⟨_, hf.clm Complex.imCLM⟩

private lemma pair_parts (d : SemiboundedForm) {f g : R3 → ℂ} (hf : IsTest f) (hg : IsTest g)
    (x : R3) :
    pairDensity d.v d.shift f g x =
      Complex.ofReal (realPairDensity d (realTest d hf) (realTest d hg) x +
        realPairDensity d (imagTest d hf) (imagTest d hg) x) +
      Complex.ofReal (realPairDensity d (realTest d hf) (imagTest d hg) x -
        realPairDensity d (imagTest d hf) (realTest d hg) x) * Complex.I := by
  have he {u : R3 → ℂ} (hu : IsTest u) (L : ℂ →L[ℝ] ℝ) (a : Fin 3) :=
    partialDeriv_clm L (hu.smooth.differentiable (by simp) x) a
  unfold realPairDensity formDensity realTest imagTest SemiboundedForm.fn
  dsimp only
  simp only [he hf, he hg]
  apply Complex.ext <;>
    simp [pairDensity, Fin.sum_univ_three, RCLike.inner_apply, Complex.mul_re, Complex.mul_im] <;>
    ring

private lemma pair_integral (d : SemiboundedForm) {f g : R3 → ℂ} (hf : IsTest f) (hg : IsTest g) :
    Integrable (pairDensity d.v d.shift f g) ∧
    (∫ x, pairDensity d.v d.shift f g x) =
      Complex.ofReal (inner ℝ (realTest d hf) (realTest d hg) +
        inner ℝ (imagTest d hf) (imagTest d hg)) +
      Complex.ofReal (inner ℝ (realTest d hf) (imagTest d hg) -
        inner ℝ (imagTest d hf) (realTest d hg)) * Complex.I := by
  have hi (a b : d.Test) : Integrable (realPairDensity d a b) := (d.integral_testPair a b).1
  have hr := (hi (realTest d hf) (realTest d hg)).add (hi (imagTest d hf) (imagTest d hg))
  have hm := (hi (realTest d hf) (imagTest d hg)).sub (hi (imagTest d hf) (realTest d hg))
  rw [show pairDensity d.v d.shift f g = _ from funext (pair_parts d hf hg)]
  refine ⟨hr.ofReal.add (hm.ofReal.mul_const _), ?_⟩
  rw [integral_add hr.ofReal (hm.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _)]
  rfl

private lemma row_completion (hv : InClosableClass ℝ v) (i : Fin n) (s : Fin 2) :
    let d := (formDataOfInC2 v hv).toSemiboundedForm
    ∃ r t : Completion d.Test,
      Tendsto (fun k => (realTest d (A.test k i s) : Completion d.Test)) atTop (𝓝 r) ∧
      Tendsto (fun k => (imagTest d (A.test k i s) : Completion d.Test)) atTop (𝓝 t) := by
  let d := (formDataOfInC2 v hv).toSemiboundedForm
  have hf := F.memLp i s
  have hu := fun k => (A.test k i s).memLp
  have hL := A.strong i s
  obtain ⟨hr, hi⟩ := realFormCauchy_of_complex hv.locallyIntegrable hv.bddBelow (A.core i s) hf hL
  obtain ⟨r, -, h1⟩ := d.exists_limit (u := fun k => realTest d (A.test k i s))
    (Complex.reCLM.comp_memLp' hf) hr (hL.clm Complex.reCLM Complex.abs_re_le_norm hu hf)
  obtain ⟨t, -, h2⟩ := d.exists_limit (u := fun k => imagTest d (A.test k i s))
    (Complex.imCLM.comp_memLp' hf) hi (hL.clm Complex.imCLM Complex.abs_im_le_norm hu hf)
  exact ⟨r, t, h1, h2⟩

lemma integrable_pairDensity (hv : InClosableClass ℝ v) (shift : ℝ)
    {f g : R3 → ℂ} (hf : IsTest f) (hg : IsTest g) :
    Integrable (pairDensity v shift f g) ∧
    (∫ x, pairDensity v shift f g x) =
      (∫ x, pairDensity v (formDataOfInC2 v hv).shift f g x) +
      Complex.ofReal (shift - (formDataOfInC2 v hv).shift) * ∫ x, inner ℂ (f x) (g x) := by
  let d := (formDataOfInC2 v hv).toSemiboundedForm
  have h := (pair_integral d hf hg).1
  have hi : Integrable (fun x => inner ℂ (f x) (g x)) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hf.memLp.toLp _) (hg.memLp.toLp _)).congr ?_
    filter_upwards [hf.memLp.coeFn_toLp, hg.memLp.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have he : pairDensity v shift f g = fun x => pairDensity v d.shift f g x +
      Complex.ofReal (shift - d.shift) * inner ℂ (f x) (g x) := by
    funext x
    simp only [pairDensity, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [he]
  refine ⟨h.add (hi.const_mul _), ?_⟩
  erw [integral_add h (hi.const_mul _), integral_const_mul]
  rfl

private lemma inner_cross {α : Type} [MeasureSpace α] {u w : ℕ → α → ℂ} {f g : α → ℂ}
    (h : L2Limit Set.univ u f) (h' : L2Limit Set.univ w g) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, inner ℂ (u p.1 x) (w p.2 x)) atTop
      (𝓝 (∫ x, inner ℂ (f x) (g x))) := by
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w h'.memLp g h'.memLp_limit).2 h'.tendsto
  rw [← prod_atTop_atTop_eq]
  simpa only [Function.comp_apply, fun k l => inner_eq_integral_of_ae (𝕜 := ℂ)
    (h.memLp k).coeFn_toLp (h'.memLp l).coeFn_toLp,
    inner_eq_integral_of_ae (𝕜 := ℂ) h.memLp_limit.coeFn_toLp h'.memLp_limit.coeFn_toLp] using
    (h1.comp (tendsto_fst (g := (atTop : Filter ℕ)))).inner (𝕜 := ℂ) (h2.comp tendsto_snd)

/-- Independent approximation indices on the bra and ket. -/
lemma mixed_limit (hv : InClosableClass ℝ v) (shift : ℝ) (i j : Fin n) (s : Fin 2) :
    ∃ b : ℂ, Tendsto (fun p : ℕ × ℕ =>
      ∫ x, pairDensity v shift (A.row p.1 i s) (A.row p.2 j s) x) atTop (𝓝 b) := by
  let d := (formDataOfInC2 v hv).toSemiboundedForm
  obtain ⟨r, t, hr, ht⟩ := A.row_completion hv i s
  obtain ⟨a, b, ha, hb⟩ := A.row_completion hv j s
  have cross {u w : ℕ → d.Test} {x y : Completion d.Test}
      (hu : Tendsto (fun k => (u k : Completion d.Test)) atTop (𝓝 x))
      (hw : Tendsto (fun k => (w k : Completion d.Test)) atTop (𝓝 y)) :
      Tendsto (fun p : ℕ × ℕ => inner ℝ (u p.1) (w p.2)) atTop (𝓝 (inner ℝ x y)) := by
    rw [← prod_atTop_atTop_eq]
    simpa only [Function.comp_apply, Completion.inner_coe] using
      (hu.comp (tendsto_fst (g := (atTop : Filter ℕ)))).inner (𝕜 := ℝ) (hw.comp tendsto_snd)
  have hr' := (Complex.continuous_ofReal.tendsto _).comp ((cross hr ha).add (cross ht hb))
  have hi' := (Complex.continuous_ofReal.tendsto _).comp ((cross hr hb).sub (cross ht ha))
  have h0 := (inner_cross (A.limit i s) (A.limit j s)).const_mul (Complex.ofReal (shift - d.shift))
  refine ⟨_, ((hr'.add (hi'.mul_const Complex.I)).add h0).congr fun p => ?_⟩
  erw [(integrable_pairDensity hv shift (A.test _ _ _) (A.test _ _ _)).2,
    (pair_integral d (A.test _ _ _) (A.test _ _ _)).2]
  rfl

lemma pair_self (hv : LocallyIntegrable v volume) (shift : ℝ) {f : R3 → ℂ} (hf : IsTest f) :
    (∫ x, pairDensity v shift f f x) =
      Complex.ofReal (potentialForm v f + shift * ∫ x, ‖f x‖ ^ 2) := by
  have he (x : R3) : pairDensity v shift f f x =
      Complex.ofReal ((1 / 2 : ℝ) * (∑ a, ‖partialDeriv a f x‖ ^ 2) +
        v x * ‖f x‖ ^ 2 + shift * ‖f x‖ ^ 2) := by
    simp only [pairDensity, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_sum]
    ring
  have hk := (integrable_finsetSum Finset.univ fun a _ =>
    hf.integrable_partialDeriv_sq a).const_mul (1 / 2 : ℝ)
  have hp := hf.integrable_potential hv
  have hm := (hf.memLp.integrable_norm_pow two_ne_zero).const_mul shift
  simp_rw [he]
  erw [integral_complex_ofReal, integral_add (hk.add hp) hm, integral_add hk hp,
    integral_const_mul, integral_const_mul shift]
  rfl

def gramEntry (k l : ℕ) (i j : Fin n) : ℂ :=
  ∑ s, ∫ x, inner ℂ (A.row k i s x) (A.row l j s x)

def formEntry (shift : ℝ) (k l : ℕ) (i j : Fin n) : ℂ :=
  ∑ s, ∫ x, pairDensity v shift (A.row k i s) (A.row l j s) x

lemma gramEntry_limit (i j : Fin n) :
    Tendsto (fun p : ℕ × ℕ => A.gramEntry p.1 p.2 i j) atTop (𝓝 (if i = j then 1 else 0)) := by
  rw [← F.orthonormal]
  exact tendsto_finsetSum _ fun s _ => inner_cross (A.limit i s) (A.limit j s)

private lemma tendsto_diag {f : ℕ × ℕ → ℂ} {z : ℂ} (h : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun k => f (k,k)) atTop (𝓝 z) := by
  rw [← prod_atTop_atTop_eq] at h
  exact h.comp (tendsto_id.prodMk tendsto_id)

lemma formEntry_limit (hv : InClosableClass ℝ v) (shift : ℝ) :
    ∃ B : Fin n → Fin n → ℂ, (∀ i j, Tendsto (fun p : ℕ × ℕ =>
      A.formEntry shift p.1 p.2 i j) atTop (𝓝 (B i j))) ∧
      ∀ i, B i i = Complex.ofReal ((∑ s, E i s) + shift) := by
  choose b hb using A.mixed_limit hv shift
  let B := fun i j => ∑ s, b i j s
  have ht (i j) : Tendsto (fun p : ℕ × ℕ => A.formEntry shift p.1 p.2 i j)
      atTop (𝓝 (B i j)) := tendsto_finsetSum _ fun s _ => hb i j s
  refine ⟨B, ht, fun i => ?_⟩
  have hdiag := tendsto_diag (ht i i)
  refine tendsto_nhds_unique hdiag ?_
  have hs := tendsto_finsetSum Finset.univ fun s _ =>
    (Complex.continuous_ofReal.tendsto _).comp (A.value i s)
  have hg := (A.gram i i).const_mul (Complex.ofReal shift)
  rw [ite_eq_left rfl, mul_one] at hg
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  refine (hs.add hg).congr fun k => ?_
  unfold formEntry
  simp_rw [pair_self hv.locallyIntegrable shift (A.test k i _), Complex.ofReal_add,
    Complex.ofReal_mul, Finset.sum_add_distrib, Finset.mul_sum, ← integral_complex_ofReal]
  simp

/-- Finite mixed determinant pairing. The tested coordinate uses the shifted
form matrix; every other coordinate uses the ordinary Gram matrix. -/
def mixedDet (G B : Fin n → Fin n → ℂ) : ℂ :=
  ∑ π : Perm (Fin n), ∑ τ : Perm (Fin n),
    (SlaterFamily.coeff τ * conj (SlaterFamily.coeff π)) *
      ∑ j : Fin n, ∏ i, (if i = j then B else G) (π i) (τ i)

lemma mixedDet_id (B : Fin n → Fin n → ℂ) :
    mixedDet (fun i j => if i = j then 1 else 0) B = ∑ i, B i i := by
  let G := fun i j : Fin n => if i = j then (1 : ℂ) else 0
  have hp (π τ : Perm (Fin n)) (j : Fin n) :
      (∏ i, (if i = j then B else G) (π i) (τ i)) = if π = τ then B (π j) (π j) else 0 := by
    by_cases h : π = τ
    · subst τ
      rw [Fintype.prod_eq_single j (fun i hi => by simp [hi, G])]
      simp
    · rw [ite_eq_right h]
      have hh : ∃ i, i ≠ j ∧ π i ≠ τ i := by
        by_contra! h'
        refine h (Equiv.ext fun i => ?_)
        by_cases hi : i = j
        · subst i
          obtain ⟨k, hk⟩ := π.surjective (τ j)
          by_cases hn : k = j
          · rwa [hn] at hk
          · exact (hn (τ.injective ((h' k hn).symm.trans hk))).elim
        · exact h' i hi
      obtain ⟨i, hi, hn⟩ := hh
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, G, hn])
  have hd (π : Perm (Fin n)) :
      (∑ τ : Perm (Fin n), (SlaterFamily.coeff τ * conj (SlaterFamily.coeff π)) *
        ∑ j : Fin n, ∏ i, (if i = j then B else G) (π i) (τ i)) =
          (n.factorial : ℂ)⁻¹ * ∑ i, B i i := by
    rw [Fintype.sum_eq_single π]
    · simp only [hp, ↓reduceIte, SlaterFamily.coeff_mul_conj]
      rw [Equiv.sum_comp π (fun i => B i i)]
    · intro τ ht
      simp [hp, Ne.symm ht]
  change mixedDet G B = _
  unfold mixedDet
  simp_rw [hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

def mixed (shift : ℝ) (k l : ℕ) :=
  mixedDet (A.gramEntry k l) (A.formEntry shift k l)

lemma mixed_tendsto (hv : InClosableClass ℝ v) (shift : ℝ) :
    Tendsto (fun p : ℕ × ℕ => A.mixed shift p.1 p.2) atTop
      (𝓝 (Complex.ofReal (∑ i, ((∑ s, E i s) + shift)))) := by
  obtain ⟨B, hb, hd⟩ := A.formEntry_limit hv shift
  let G := fun i j : Fin n => if i = j then (1 : ℂ) else 0
  have h : mixedDet G B = Complex.ofReal (∑ i, ((∑ s, E i s) + shift)) := by
    rw [mixedDet_id, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hd i
  rw [← h]
  unfold mixed mixedDet
  refine tendsto_finsetSum _ fun π _ => tendsto_finsetSum _ fun τ _ =>
    Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => tendsto_finsetProd _ fun i _ => ?_)
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    exact hb _ _
  · simp only [ite_eq_right hij]
    exact A.gramEntry_limit _ _

private def rest (k : ℕ) (π : Perm (Fin n)) (σ : Spins n) (x : Config n) (j : Fin n) :=
  ∏ i ∈ Finset.univ.erase j, A.row k (π i) (σ i) (pos x i)

private lemma partial_term (k : ℕ) (π : Perm (Fin n)) (σ : Spins n) (x : Config n)
    (j : Fin n) (a : Fin 3) :
    partialDeriv (j,a) (A.term k π σ) x = A.rest k π σ x j *
      partialDeriv a (A.row k (π j) (σ j)) (pos x j) := by
  let f := fun i => A.row k (π i) (σ i)
  have hd (i) := ((A.test k (π i) (σ i)).smooth.differentiable (by simp)
    (pos x i)).hasFDerivAt.comp x (posL i).hasFDerivAt
  change fderiv ℝ (fun z => ∏ i, (f i ∘ posL i) z) x (EuclideanSpace.single (j,a) 1) = _
  rw [fderiv_finsetProd (g := fun i => f i ∘ posL i) (fun i _ => (hd i).differentiableAt),
    sum_apply, Fintype.sum_eq_single j]
  · have he : posL j (EuclideanSpace.single (j,a) 1) = EuclideanSpace.single a 1 := by
      change pos _ _ = _
      ext b
      simp [pos]
    unfold f
    rw [(hd j).fderiv, smul_apply, ContinuousLinearMap.comp_apply, he]
    rfl
  · intro i hi
    have he : posL i (EuclideanSpace.single (j,a) 1) = 0 := by
      change pos _ _ = _
      ext b
      simp [pos, hi]
    unfold f
    rw [(hd i).fderiv, smul_apply, ContinuousLinearMap.comp_apply, he,
      map_zero, smul_zero]

private lemma partial_wave (k : ℕ) (σ : Spins n) (x : Config n) (p : Fin n × Fin 3) :
    partialDeriv p (A.wave k σ) x =
      ∑ π, SlaterFamily.coeff π * partialDeriv p (A.term k π σ) x := by
  have hd (π) := (A.isTest_term k π σ).smooth.differentiable (by simp) x
  rw [show A.wave k σ = _ from funext (A.wave_eq_sum k σ),
    partialDeriv_sum (f := fun π y => SlaterFamily.coeff π * A.term k π σ y)
      (fun π _ => (hd π).const_mul _) p]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [partialDeriv, fderiv_const_mul (hd π)]
  rfl

def slotDensity (w : R3 → ℝ) (shift : ℝ) (j : Fin n) (f g : Config n → ℂ) (x : Config n) :=
  (1 / 2 : ℂ) * (∑ a, inner ℂ (partialDeriv (j,a) f x) (partialDeriv (j,a) g x)) +
    Complex.ofReal (w (pos x j) + shift) * inner ℂ (f x) (g x)

private def factor (shift : ℝ) (k l : ℕ) (π τ : Perm (Fin n)) (j i : Fin n) (s : Fin 2)
    (y : R3) : ℂ :=
  if i = j then pairDensity v shift (A.row k (π i) s) (A.row l (τ i) s) y
  else inner ℂ (A.row k (π i) s y) (A.row l (τ i) s y)

private lemma slot_term (shift : ℝ) (k l : ℕ) (π τ : Perm (Fin n)) (j : Fin n)
    (σ : Spins n) (x : Config n) :
    slotDensity v shift j (A.term k π σ) (A.term l τ σ) x =
      ∏ i, A.factor shift k l π τ j i (σ i) (pos x i) := by
  have h (m : ℕ) (ρ : Perm (Fin n)) : A.term m ρ σ x =
      A.rest m ρ σ x j * A.row m (ρ j) (σ j) (pos x j) :=
    (Finset.prod_erase_mul _ (fun i => A.row m (ρ i) (σ i) (pos x i)) (Finset.mem_univ j)).symm
  have hp : (∏ i ∈ Finset.univ.erase j, A.factor shift k l π τ j i (σ i) (pos x i)) =
      inner ℂ (A.rest k π σ x j) (A.rest l τ σ x j) := by
    simp only [rest, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => by
      simp only [factor, ite_eq_right (Finset.mem_erase.mp hi).1, RCLike.inner_apply]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hp]
  simp only [slotDensity, A.partial_term, h, factor, ↓reduceIte, pairDensity, RCLike.inner_apply,
    map_mul, Fin.sum_univ_three]
  ring

private lemma factor_integrable (hv : InClosableClass ℝ v) (shift : ℝ) (k l : ℕ)
    (π τ : Perm (Fin n)) (j i : Fin n) (s : Fin 2) :
    Integrable (A.factor shift k l π τ j i s) := by
  unfold factor
  by_cases hi : i = j
  · simp only [ite_eq_left hi]
    exact (integrable_pairDensity hv shift (A.test _ _ _) (A.test _ _ _)).1
  simp only [ite_eq_right hi]
  have hf := (A.test k (π i) s).memLp
  have hg := (A.test l (τ i) s).memLp
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

private lemma slot_wave (shift : ℝ) (k l : ℕ) (j : Fin n) (σ : Spins n) (x : Config n) :
    slotDensity v shift j (A.wave k σ) (A.wave l σ) x =
      ∑ π, ∑ τ, (SlaterFamily.coeff τ * conj (SlaterFamily.coeff π)) *
        slotDensity v shift j (A.term k π σ) (A.term l τ σ) x := by
  simp only [slotDensity, Fin.sum_univ_three, A.partial_wave, A.wave_eq_sum, sum_inner]
  simp only [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [RCLike.inner_apply, map_mul]
  ring

private lemma slot_integrable (hv : InClosableClass ℝ v) (shift : ℝ) (k l : ℕ)
    (j : Fin n) (σ : Spins n) :
    Integrable (slotDensity v shift j (A.wave k σ) (A.wave l σ)) := by
  rw [show slotDensity v shift j (A.wave k σ) (A.wave l σ) = _ from
    funext (A.slot_wave shift k l j σ)]
  refine integrable_finsetSum _ fun π _ => integrable_finsetSum _ fun τ _ =>
    Integrable.const_mul ?_ _
  rw [show slotDensity v shift j (A.term k π σ) (A.term l τ σ) = _ from
    funext (A.slot_term shift k l π τ j σ)]
  exact integrable_pos_prod (f := fun i => A.factor shift k l π τ j i (σ i))
    (fun i => A.factor_integrable hv shift k l π τ j i _)

private lemma slot_integral (hv : InClosableClass ℝ v) (shift : ℝ) (k l : ℕ)
    (j : Fin n) :
    (∑ σ, ∫ x, slotDensity v shift j (A.wave k σ) (A.wave l σ) x) =
      ∑ π : Perm (Fin n), ∑ τ : Perm (Fin n),
        (SlaterFamily.coeff τ * conj (SlaterFamily.coeff π)) *
        ∏ i, (if i = j then A.formEntry shift k l else A.gramEntry k l) (π i) (τ i) := by
  let b (σ : Spins n) (π τ : Perm (Fin n)) (x : Config n) :=
    (SlaterFamily.coeff τ * conj (SlaterFamily.coeff π)) *
      ∏ i, A.factor shift k l π τ j i (σ i) (pos x i)
  have hi (σ π τ) : Integrable (b σ π τ) :=
    (integrable_pos_prod (f := fun i => A.factor shift k l π τ j i (σ i))
      (fun i => A.factor_integrable hv shift k l π τ j i _)).const_mul _
  have he (σ) : (∫ x, slotDensity v shift j (A.wave k σ) (A.wave l σ) x) =
      ∑ π, ∑ τ, ∫ x, b σ π τ x := by
    simp_rw [A.slot_wave, A.slot_term]
    rw [integral_finsetSum _ fun π _ => integrable_finsetSum _ fun τ _ => hi σ π τ]
    exact Finset.sum_congr rfl fun π _ => integral_finsetSum _ fun τ _ => hi σ π τ
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [b, integral_const_mul, ← Finset.mul_sum, sum_integral_spin_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = j <;> simp [factor, h, formEntry, gramEntry]

def pairing (w : R3 → ℝ) (shift : ℝ) (ψ φ : Spins n → Config n → ℂ) :=
  ∑ j, ∑ σ, ∫ x, slotDensity w shift j (ψ σ) (φ σ) x

lemma pairing_eq_mixed (hv : InClosableClass ℝ v) (shift : ℝ) (k l : ℕ) :
    pairing v shift (A.wave k) (A.wave l) = A.mixed shift k l := by
  unfold pairing mixed mixedDet
  simp_rw [A.slot_integral hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

private lemma pairing_self (shift : ℝ) {ψ : Spins n → Config n → ℂ}
    (ht : ∀ σ, IsTest (ψ σ))
    (hi : ∀ j σ, Integrable (slotDensity v shift j (ψ σ) (ψ σ))) :
    pairing v shift ψ ψ = Complex.ofReal (noninteractingSectorCore v shift ψ) := by
  unfold pairing noninteractingSectorCore
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let K := fun x => (1 / 2 : ℝ) * ∑ p, ‖partialDeriv p (ψ σ) x‖ ^ 2
  let V := fun x => (∑ j, (v (pos x j) + shift)) * ‖ψ σ x‖ ^ 2
  have he (x : Config n) :
      (∑ j, slotDensity v shift j (ψ σ) (ψ σ) x) = Complex.ofReal (K x + V x) := by
    simp only [K, V, slotDensity, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Fintype.sum_prod_type, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum]
  have hk : Integrable K := (integrable_finsetSum Finset.univ (fun p _ =>
    ((ht σ).hasH1Gradient.memLp_gradient p).integrable_norm_pow two_ne_zero)).const_mul _
  have hs := integrable_finsetSum Finset.univ (fun j _ => hi j σ)
  have hv : Integrable V := by
    refine (hs.re.sub hk).congr (ae_of_all _ fun x => ?_)
    simp [he]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j σ)]
  simp_rw [he]
  rw [integral_complex_ofReal, integral_add hk hv]
  unfold K V
  rw [integral_const_mul]

private lemma slot_sub (shift : ℝ) (k l : ℕ) (j : Fin n) (σ : Spins n) (x : Config n) :
    slotDensity v shift j ((A.wave k - A.wave l) σ) ((A.wave k - A.wave l) σ) x =
      slotDensity v shift j (A.wave k σ) (A.wave k σ) x -
      slotDensity v shift j (A.wave k σ) (A.wave l σ) x -
      slotDensity v shift j (A.wave l σ) (A.wave k σ) x +
      slotDensity v shift j (A.wave l σ) (A.wave l σ) x := by
  have h (m) := ((A.isSectorTest m).1 σ).smooth.differentiable (by simp) x
  simp only [slotDensity, Pi.sub_apply, partialDeriv, fderiv_sub (h k) (h l),
    sub_apply, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  ring

lemma core_sub (hv : InClosableClass ℝ v) (shift : ℝ) (k l : ℕ) :
    Complex.ofReal (noninteractingSectorCore v shift (A.wave k - A.wave l)) =
      A.mixed shift k k - A.mixed shift k l - A.mixed shift l k + A.mixed shift l l := by
  have ht (σ) : IsTest ((A.wave k - A.wave l) σ) :=
    ⟨((A.isSectorTest k).1 σ).smooth.sub ((A.isSectorTest l).1 σ).smooth,
      ((A.isSectorTest k).1 σ).compact.sub ((A.isSectorTest l).1 σ).compact⟩
  have hi := A.slot_integrable hv shift
  have hsub (j σ) : Integrable (slotDensity v shift j ((A.wave k - A.wave l) σ)
      ((A.wave k - A.wave l) σ)) := by
    rw [show slotDensity v shift j ((A.wave k - A.wave l) σ) ((A.wave k - A.wave l) σ) =
      _ from funext (A.slot_sub shift k l j σ)]
    exact (((hi k k j σ).sub (hi k l j σ)).sub (hi l k j σ)).add (hi l l j σ)
  rw [← pairing_self shift ht hsub]
  simp_rw [← A.pairing_eq_mixed hv]
  unfold pairing
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [A.slot_sub]
  erw [integral_add (((hi k k j σ).sub (hi k l j σ)).sub (hi l k j σ)) (hi l l j σ)]
  simp only [Pi.sub_apply]
  erw [integral_sub ((hi k k j σ).sub (hi k l j σ)) (hi l k j σ)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi k k j σ) (hi k l j σ)]

private lemma mixed_sub_limit {f : ℕ × ℕ → ℂ} {z : ℂ} (h : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun p : ℕ × ℕ => f (p.1,p.1) - f p - f (p.2,p.1) + f (p.2,p.2)) atTop (𝓝 0) := by
  have hd := tendsto_diag h
  rw [← prod_atTop_atTop_eq] at h ⊢
  have h1 := hd.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have h2 := hd.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have h3 := h.comp (tendsto_snd.prodMk tendsto_fst)
  have h4 := ((h1.sub h).sub h3).add h2
  simpa only [Function.comp_apply, sub_self, zero_sub, neg_add_cancel] using h4

theorem closed_value (A : SlaterApprox F v E) (hv : InClosableClass ℝ v) (shift : ℝ) :
    HasClosedNoninteractingSectorValue v shift F.wave (∑ i, ((∑ s, E i s) + shift)) := by
  have h := A.mixed_tendsto hv shift
  apply A.hasClosedSectorValue_of_limits
  · have h0 := (Complex.continuous_re.tendsto _).comp (mixed_sub_limit h)
    rw [Complex.zero_re] at h0
    refine h0.congr fun p => ?_
    exact (congrArg Complex.re (A.core_sub hv shift p.1 p.2)).symm
  · have he := (Complex.continuous_re.tendsto _).comp (tendsto_diag h)
    rw [Complex.ofReal_re] at he
    refine he.congr fun k => ?_
    exact congrArg Complex.re ((A.pairing_eq_mixed hv shift k k).symm.trans
      (pairing_self shift (A.isSectorTest k).1 (A.slot_integrable hv shift k k)))

end SlaterApprox

namespace SlaterFamily

variable {N : ℝ}

/-- A determinant of occupied closed-form orbitals, without any H¹ hypothesis. -/
theorem closedValue_ofOccupied {Y : DensityMatrix ℂ N} (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, Y.occupation (l i).1 ≠ 0) {e : ℕ → ℝ}
    (he : ∀ i, Y.occupation i ≠ 0 → HasClosedFormValue v (Y.orbital i) (e i))
    (hv : InClosableClass ℝ v) (shift : ℝ) :
    HasClosedNoninteractingSectorValue v shift (ofOccupied Y l h).wave
      (∑ i, (e (l i).1 + shift)) := by
  obtain ⟨A⟩ := SlaterApprox.exists_of_occupied l h he
  simpa using A.closed_value hv shift

theorem closedValue_ofOccupied_real {X : DensityMatrix ℝ N} (l : Fin n ↪ ℕ × Fin 2)
    (h : ∀ i, X.occupation (l i).1 ≠ 0) {e : ℕ → ℝ}
    (he : ∀ i, X.occupation i ≠ 0 → HasClosedFormValue v (X.orbital i) (e i))
    (hv : InClosableClass ℝ v) (shift : ℝ) :
    HasClosedNoninteractingSectorValue v shift (ofOccupied X.toComplex l h).wave
      (∑ i, (e (l i).1 + shift)) :=
  closedValue_ofOccupied (Y := X.toComplex) l h
    (fun i hi => HasClosedFormValue.ofReal (X.memLp i hi) (he i hi)) hv shift

end SlaterFamily
end MolecularGround.Fractional
