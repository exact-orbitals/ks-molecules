module

public import MolecularGround.Analysis.ContinuationSteps
public import MolecularGround.Analysis.TurnedSolution

/-!
# Functions of a complex scale

Let `Ψ(x, y)` be a function of the position `y` of electron `j` and the positions `x` of the others.
On a set `A` of configurations, a holomorphic family `V κ` continues `Ψ(κx, y)` if both agree for
real `κ` near one (`IsScaleFamily`). Such a continuation is unique (`IsScaleFamily.ae_eq`), so
continuations on different sets are parts of one function (`exists_glue`). A real factor may move
from the configuration to the scale (`IsScaleFamily.comp_stretch`). So averages of the common
function `Ψ(κx, y)` are holomorphic in `κ` on every open set of scales, also where the real part of
`κ` is far from one (`IsScaleFamily.differentiableOn_integral`).
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n}

/-- Two holomorphic functions on a convex set that agree for real numbers near one agree. -/
lemma eqOn_of_eventually_real_one {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (h1 : (1 : ℂ) ∈ U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ᶠ s : ℝ in 𝓝 1, f s = g s) : EqOn f g U := by
  have hd : Differentiable ℂ fun z : ℂ => z + 1 := by fun_prop
  have h2 : EqOn (fun z => f (z + 1)) (fun z => g (z + 1)) ((fun z => z + 1) ⁻¹' U) := by
    refine eqOn_of_eventually_real (hU.preimage hd.continuous) (hc.translate_preimage_left 1)
      (by simpa using h1) (hf.comp hd.differentiableOn fun z hz => hz)
      (hg.comp hd.differentiableOn fun z hz => hz) ?_
    have h3 : Tendsto (fun t : ℝ => t + 1) (𝓝 0) (𝓝 1) := by
      have : Continuous fun t : ℝ => t + 1 := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h3.eventually h] with t ht
    simpa using ht
  intro z hz
  simpa using h2 (x := z - 1) (by simpa using hz)

/-- Functions that agree where two of the sets overlap are parts of one function. -/
lemma exists_glue {ι X E : Type*} [Countable ι] [MeasurableSpace X] {μ : Measure X}
    {A : ι → Set X} {f : ι → X → E} (f₀ : X → E)
    (h : ∀ i i', ∀ᵐ x ∂μ, x ∈ A i → x ∈ A i' → f i x = f i' x) :
    ∃ g : X → E, ∀ i, ∀ᵐ x ∂μ, x ∈ A i → g x = f i x := by
  classical
  refine ⟨fun x => if hx : ∃ i, x ∈ A i then f hx.choose x else f₀ x, fun i => ?_⟩
  filter_upwards [ae_all_iff.2 fun i' => h i' i] with x h1 hx
  have h2 : ∃ i, x ∈ A i := ⟨i, hx⟩
  rw [dite_eq_left h2]
  exact h1 _ h2.choose_spec hx

lemma stretch_stretch (s t : ℝ) (x : Config n) :
    stretch j s (stretch j t x) = stretch j (s * t) x := by
  simp only [stretch_eq, rescale_rescale, one_mul]

lemma stretch_one (x : Config n) : stretch j 1 x = x := by rw [stretch_eq, rescale_one]

lemma continuous_stretch : Continuous fun q : ℝ × Config n => stretch j q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  by_cases hp : p.1 = j
  · simp only [hp, ite_true]
    fun_prop
  · simp only [hp, ite_false]
    fun_prop

lemma ae_comp_stretch {s : ℝ} (hs : s ≠ 0) {P : Config n → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ x, P (stretch j s x) := by
  have h1 := map_rescale_restrict (j := j) hs one_ne_zero univ
  rw [Measure.restrict_univ] at h1
  have h2 : ∀ᵐ x ∂(volume.map (rescale j s 1)), P x := by
    rw [h1]
    exact Measure.ae_smul_measure (ae_restrict_of_ae h) _
  simpa only [stretch_eq] using
    ae_of_ae_map (continuous_rescale s 1).measurable.aemeasurable h2

/-- `V κ` is holomorphic in the scale `κ`, and it is `Ψ(κx, y)` on `A` for real `κ` near one. -/
structure IsScaleFamily (j : Fin n) (Ψ : Config n → ℂ) (A : Set (Config n)) (O : Set ℂ)
    (V : ℂ → Config n → ℂ) : Prop where
  measurableSet : MeasurableSet A
  isOpen : IsOpen O
  convex : Convex ℝ O
  one_mem : (1 : ℂ) ∈ O
  memLp : ∀ κ ∈ O, MemLp (V κ) 2 volume
  holomorphic : ∀ b : Config n → ℂ, MemLp b 2 volume →
    DifferentiableOn ℂ (fun κ => ∫ x, b x * V κ x) O
  real : ∀ᶠ s : ℝ in 𝓝 1, ∀ᵐ x, x ∈ A → V s x = Ψ (stretch j s x)

namespace IsScaleFamily

variable {Ψ : Config n → ℂ} {A A' : Set (Config n)} {O O' : Set ℂ} {V V' : ℂ → Config n → ℂ}

/-- **The continuation is unique.** -/
theorem ae_eq (h : IsScaleFamily j Ψ A O V) (h' : IsScaleFamily j Ψ A' O' V') {κ : ℂ} (hκ : κ ∈ O)
    (hκ' : κ ∈ O') : ∀ᵐ x, x ∈ A → x ∈ A' → V κ x = V' κ x := by
  have hA := h.measurableSet.inter h'.measurableSet
  have hd := (h.memLp κ hκ).sub (h'.memLp κ hκ')
  set b : Config n → ℂ := (A ∩ A').indicator (star (V κ - V' κ)) with hb0
  have hb : MemLp b 2 volume := hd.star.indicator hA.nullMeasurableSet
  have h1 : EqOn (fun κ => ∫ x, b x * V κ x) (fun κ => ∫ x, b x * V' κ x) (O ∩ O') := by
    refine eqOn_of_eventually_real_one (h.isOpen.inter h'.isOpen) (h.convex.inter h'.convex)
      ⟨h.one_mem, h'.one_mem⟩ ((h.holomorphic b hb).mono inter_subset_left)
      ((h'.holomorphic b hb).mono inter_subset_right) ?_
    filter_upwards [h.real, h'.real] with s h1 h2
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x h3 h4
    by_cases hx : x ∈ A ∩ A'
    · rw [h3 hx.1, h4 hx.2]
    · simp [hb0, hx]
  have h2 : ∫ x, b x * V κ x = ∫ x, b x * V' κ x := h1 ⟨hκ, hκ'⟩
  have h3 : ∀ x, b x * V κ x - b x * V' κ x =
      (((A ∩ A').indicator (fun x => ‖V κ x - V' κ x‖ ^ 2) x : ℝ) : ℂ) := fun x => by
    by_cases hx : x ∈ A ∩ A'
    · simp only [hb0, indicator_of_mem hx, Pi.star_apply, Pi.sub_apply, ← mul_sub]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rfl
    · simp [hb0, indicator_of_notMem hx]
  have h4 := integral_sub (integrable_mul_of_memLp hb (h.memLp κ hκ))
    (integrable_mul_of_memLp hb (h'.memLp κ hκ'))
  rw [h2, sub_self] at h4
  simp only [h3] at h4
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h4
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x)
    ((hd.integrable_norm_pow two_ne_zero).indicator hA)).1 h4] with x hx h5 h6
  rw [indicator_of_mem (show x ∈ A ∩ A' from ⟨h5, h6⟩)] at hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))

/-- The family of the complex conjugate. -/
lemma of_conj (h : IsScaleFamily j (fun x => conj (Ψ x)) A O V) :
    IsScaleFamily j Ψ A (conj ⁻¹' O) fun κ x => conj (V (conj κ) x) where
  measurableSet := h.measurableSet
  isOpen := h.isOpen.preimage Complex.continuous_conj
  convex := h.convex.is_linear_preimage
    ⟨fun x y => map_add _ x y, fun c x => by simp [Complex.real_smul]⟩
  one_mem := by simpa using h.one_mem
  memLp κ hκ := (h.memLp _ hκ).star
  holomorphic b hb κ hκ := by
    have h1 := ((h.holomorphic _ hb.star).differentiableAt (h.isOpen.mem_nhds hκ)).conj_conj
    rw [Complex.conj_conj] at h1
    refine (h1.congr_of_eventuallyEq (.of_eq (funext fun z => ?_))).differentiableWithinAt
    simp only [Function.comp_apply, ← integral_conj, map_mul, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj]
  real := by
    filter_upwards [h.real] with s hs
    filter_upwards [hs] with x hx hxA
    rw [Complex.conj_ofReal, hx hxA, Complex.conj_conj]

/-- Averages of the family over stretched configurations. -/
lemma holomorphic_stretch (h : IsScaleFamily j Ψ A O V) {s : ℝ} (hs : s ≠ 0) {b : Config n → ℂ}
    (hb : MemLp b 2 volume) :
    DifferentiableOn ℂ (fun κ => ∫ x, b x * V κ (stretch j s x)) O := by
  obtain ⟨k, hk⟩ := exists_integral_comp_rescale (n := n) (j := j) hs one_ne_zero
  have h1 : ∀ κ, ∫ x, b x * V κ (stretch j s x) =
      k • ∫ x, b (rescale j s⁻¹ 1 x) * V κ x := fun κ => by
    rw [← hk]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [rescale_rescale, inv_mul_cancel₀ hs, one_mul, rescale_one, stretch_eq]
  simp only [h1]
  exact (h.holomorphic _ (memLp_comp_rescale (inv_ne_zero hs) one_ne_zero hb)).const_smul k

/-- **A real factor moves from the configuration to the scale.** -/
theorem comp_stretch (h : IsScaleFamily j Ψ A O V) : ∀ᶠ s : ℝ in 𝓝 1, ∀ κ ∈ O, s * κ ∈ O →
    ∀ᵐ x, x ∈ A → stretch j s x ∈ A → V κ (stretch j s x) = V (s * κ) x := by
  have h0 : ∀ᶠ s : ℝ in 𝓝 1, (s : ℂ) ∈ O := by
    have := Complex.continuous_ofReal.tendsto 1
    rw [Complex.ofReal_one] at this
    exact this.eventually (h.isOpen.mem_nhds h.one_mem)
  filter_upwards [h.real.eventually_nhds, h0, lt_mem_nhds one_pos] with s h1 h2 hs κ hκ hsκ
  have f1 : IsScaleFamily j (fun x => Ψ (stretch j s x)) A ((fun κ : ℂ => s * κ) ⁻¹' O)
      fun κ => V (s * κ) :=
    { measurableSet := h.measurableSet
      isOpen := h.isOpen.preimage (by fun_prop)
      convex := h.convex.is_linear_preimage
        ⟨fun x y => mul_add _ x y, fun c x => by simp only [Complex.real_smul]; ring⟩
      one_mem := by simpa using h2
      memLp := fun κ hκ => h.memLp _ hκ
      holomorphic := fun b hb => (h.holomorphic b hb).comp
        (by fun_prop : Differentiable ℂ fun κ : ℂ => s * κ).differentiableOn fun κ hκ => hκ
      real := by
        have h3 : Tendsto (fun t : ℝ => s * t) (𝓝 1) (𝓝 s) := by
          have : Continuous fun t : ℝ => s * t := by fun_prop
          simpa using this.tendsto 1
        filter_upwards [h3.eventually h1] with t ht
        filter_upwards [ht] with x hx hxA
        rw [stretch_stretch, ← hx hxA, Complex.ofReal_mul] }
  have f2 : IsScaleFamily j (fun x => Ψ (stretch j s x)) (stretch j s ⁻¹' A) O
      fun κ x => V κ (stretch j s x) :=
    { measurableSet := h.measurableSet.preimage
        (continuous_stretch.comp (Continuous.prodMk_right s)).measurable
      isOpen := h.isOpen
      convex := h.convex
      one_mem := h.one_mem
      memLp := fun κ hκ => by
        simpa only [stretch_eq] using memLp_comp_rescale hs.ne' one_ne_zero (h.memLp κ hκ)
      holomorphic := fun b hb => h.holomorphic_stretch hs.ne' hb
      real := by
        filter_upwards [h.real] with t ht
        filter_upwards [ae_comp_stretch (j := j) hs.ne' ht] with x hx hxA
        rw [hx hxA, stretch_stretch, stretch_stretch, mul_comm] }
  filter_upwards [f2.ae_eq f1 hκ hsκ] with x hx h3 h4 using hx h4 h3

/-- **Averages at complex scales are holomorphic.** The families `V i` are parts of one function
`W`. For every scale `κ` in the open set `Q`, the configurations `(Re κ x, y)` with `(x, y)` in the
compact set `K` are in the open sets `A i` of families that are defined at `κ / Re κ`. -/
theorem differentiableOn_integral {ι : Type*} {A : ι → Set (Config n)} {O : ι → Set ℂ}
    {V : ι → ℂ → Config n → ℂ} (hA : ∀ i, IsOpen (A i))
    (h : ∀ i, IsScaleFamily j Ψ (A i) (O i) (V i)) {W : ℂ → Config n → ℂ}
    (hW : ∀ i, ∀ κ ∈ O i, ∀ᵐ x, x ∈ A i → W κ x = V i κ x) {K : Set (Config n)}
    (hK : IsCompact K) {Q : Set ℂ} (hQ : ∀ κ ∈ Q, 0 < κ.re ∧ ∀ x ∈ K,
      ∃ i, κ / κ.re ∈ O i ∧ stretch j κ.re x ∈ A i) {b : Config n → ℂ} (hb : MemLp b 2 volume)
    (hbK : Function.support b ⊆ K) :
    DifferentiableOn ℂ (fun κ => ∫ x, b x * W (κ / κ.re) (stretch j κ.re x)) Q := by
  intro κ₀ hκ₀
  obtain ⟨h0, hcov⟩ := hQ κ₀ hκ₀
  set s₀ := κ₀.re with hs₀
  let P : Set (Config n) → Prop := fun S => ∃ S', MeasurableSet S' ∧ S ⊆ S' ∧
    ∀ b : Config n → ℂ, MemLp b 2 volume → Function.support b ⊆ S' →
      DifferentiableAt ℂ (fun κ => ∫ x, b x * W (κ / κ.re) (stretch j κ.re x)) κ₀ ∧
        ∀ᶠ κ in 𝓝 κ₀, Integrable fun x => b x * W (κ / κ.re) (stretch j κ.re x)
  suffices hP : P K by
    obtain ⟨S, -, hKS, hS⟩ := hP
    exact (hS b hb (hbK.trans hKS)).1.differentiableWithinAt
  refine hK.induction_on (p := P) ⟨∅, .empty, subset_rfl, fun b _ hb => ?_⟩ ?_ ?_ fun x hx => ?_
  · rw [subset_empty_iff, Function.support_eq_empty_iff] at hb
    simp [hb]
  · rintro S S' hSS ⟨R, h1, h2, h3⟩
    exact ⟨R, h1, hSS.trans h2, h3⟩
  · rintro S S' ⟨R, h1, h2, h3⟩ ⟨R', h1', h2', h3'⟩
    refine ⟨R ∪ R', h1.union h1', union_subset_union h2 h2', fun b hb hbR => ?_⟩
    obtain ⟨d1, i1⟩ := h3 _ (hb.indicator h1.nullMeasurableSet) support_indicator_subset
    obtain ⟨d2, i2⟩ := h3' _ (hb.indicator (h1.compl.nullMeasurableSet)) fun x hx => by
      have hxR : x ∉ R := fun h => hx (indicator_of_notMem (not_not.2 h) _)
      rw [Function.mem_support, indicator_of_mem hxR] at hx
      exact (hbR hx).resolve_left hxR
    have h4 : ∀ κ x, b x * W (κ / κ.re) (stretch j κ.re x) =
        R.indicator b x * W (κ / κ.re) (stretch j κ.re x) +
          Rᶜ.indicator b x * W (κ / κ.re) (stretch j κ.re x) := fun κ x => by
      rw [← add_mul, ← Pi.add_apply, indicator_self_add_compl]
    refine ⟨(d1.add d2).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [i1, i2] with κ h5 h6
      simp only [h4, Pi.add_apply]
      exact integral_add h5 h6
    · filter_upwards [i1, i2] with κ h5 h6
      simp only [h4]
      exact h5.add h6
  · -- near one point, one family is enough
    obtain ⟨i, hi, hix⟩ := hcov x hx
    obtain ⟨u, v, hu, hv, hsu, hxv, huv⟩ := isOpen_prod_iff.1
      ((hA i).preimage (continuous_stretch (j := j))) s₀ x hix
    refine ⟨v, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hxv), v, hv.measurableSet, subset_rfl,
      fun b hb hbv => ?_⟩
    have hre : Tendsto Complex.re (𝓝 κ₀) (𝓝 s₀) := Complex.continuous_re.tendsto κ₀
    have hs0 : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have hdiv : Tendsto (fun κ : ℂ => κ / κ.re) (𝓝 κ₀) (𝓝 (κ₀ / s₀)) :=
      tendsto_id.div ((Complex.continuous_ofReal.tendsto s₀).comp hre) hs0
    have hdiv' : Tendsto (fun κ : ℂ => κ / s₀) (𝓝 κ₀) (𝓝 (κ₀ / s₀)) := tendsto_id.div_const _
    have hone : Tendsto (fun κ : ℂ => κ.re / s₀) (𝓝 κ₀) (𝓝 1) := by
      simpa [h0.ne'] using hre.div_const s₀
    have hO := (h i).isOpen.mem_nhds hi
    have h5 : ∀ᶠ κ in 𝓝 κ₀, (fun x => b x * W (κ / κ.re) (stretch j κ.re x)) =ᵐ[volume]
        fun x => b x * V i (κ / s₀) (stretch j s₀ x) := by
      filter_upwards [hre.eventually (hu.mem_nhds hsu), hre.eventually (lt_mem_nhds h0),
        hdiv.eventually hO, hdiv'.eventually hO, hone.eventually (h i).comp_stretch]
        with κ c1 c2 c3 c4 c5
      have e1 : ((κ.re / s₀ : ℝ) : ℂ) * (κ / κ.re) = κ / s₀ := by
        have : (κ.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c2.ne'
        push_cast
        field_simp
      have c6 := c5 _ c3 (by rwa [e1])
      rw [e1] at c6
      filter_upwards [ae_comp_stretch (j := j) c2.ne' (hW i _ c3),
        ae_comp_stretch (j := j) h0.ne' c6] with y h6 h7
      by_cases hy : y ∈ v
      · have h8 : stretch j κ.re y ∈ A i := huv (mk_mem_prod c1 hy)
        have h9 : stretch j s₀ y ∈ A i := huv (mk_mem_prod hsu hy)
        rw [stretch_stretch, div_mul_cancel₀ _ h0.ne'] at h7
        rw [h6 h8, h7 h9 h8]
      · rw [Function.notMem_support.1 fun h => hy (hbv h)]
        simp
    refine ⟨?_, ?_⟩
    · have h6 := (((h i).holomorphic_stretch h0.ne' hb).differentiableAt hO).comp κ₀
        ((differentiableAt_id (𝕜 := ℂ)).div_const (s₀ : ℂ))
      refine h6.congr_of_eventuallyEq ?_
      filter_upwards [h5] with κ hκ using integral_congr_ae hκ
    · filter_upwards [h5, hdiv'.eventually hO] with κ hκ hκ'
      refine Integrable.congr ?_ hκ.symm
      refine integrable_mul_of_memLp hb ?_
      simpa only [stretch_eq] using memLp_comp_rescale h0.ne' one_ne_zero ((h i).memLp _ hκ')

end IsScaleFamily

end MolecularGround
