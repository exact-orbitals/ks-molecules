module
public import MolecularGround.Analysis.LogSection
public import MolecularGround.Analysis.PairFamilySource
public import MolecularGround.Analysis.PairAdmissibleSource

/-!
# The equations of a pair at small ratio

An admissible function of the ratio `t` is close to a polynomial in `log t` as `t → 0`. The tags in
the inner variable and the transport operator act on this polynomial, and the tags in the outer
variable disappear. So the equations of `m + 1` tags become the equations of the single tag at `x`.
-/

open Filter Topology MeasureTheory Polynomial Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {m : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ}

/-! ### Finite sums of functions of `t` times functions of `y` -/

/-- `G t y` is a finite sum of functions of `t` times functions of `y` in `L²`. The functions of `t`
are close to polynomials in `L = log t`, and `G₀ L y` is the sum with these polynomials. -/
def HasSpanLimit (G G₀ : ℝ → R3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → R3 → ℂ) (f : ι → ℝ → ℂ) (P : ι → ℂ[X]),
    (∀ x, MemLp (v x) 2 volume) ∧ (∀ x, HasLogLimit (f x) (P x)) ∧
    (∀ᶠ t in 𝓝[>] 0, ∀ y, G t y = ∑ x, f x t * v x y) ∧
    ∀ (L : ℝ) y, G₀ L y = ∑ x, (P x).eval (L : ℂ) * v x y

namespace HasSpanLimit

variable {G G₀ H H₀ : ℝ → R3 → ℂ}

lemma congr (hG : HasSpanLimit G G₀) (h : ∀ᶠ t in 𝓝[>] 0, ∀ y, H t y = G t y)
    (h₀ : ∀ L y, H₀ L y = G₀ L y) : HasSpanLimit H H₀ := by
  obtain ⟨ι, _, v, f, P, hv, hf, he, he₀⟩ := hG
  exact ⟨ι, inferInstance, v, f, P, hv, hf, (h.and he).mono fun t ht y => (ht.1 y).trans (ht.2 y),
    fun L y => (h₀ L y).trans (he₀ L y)⟩

lemma of_mul {v : R3 → ℂ} (hv : MemLp v 2 volume) {f : ℝ → ℂ} {P : ℂ[X]} (hf : HasLogLimit f P) :
    HasSpanLimit (fun t y => f t * v y) (fun L y => P.eval (L : ℂ) * v y) :=
  ⟨Unit, inferInstance, fun _ => v, fun _ => f, fun _ => P, fun _ => hv, fun _ => hf,
    .of_forall fun t y => by simp, fun L y => by simp⟩

lemma sum {ι : Type} [Fintype ι] {G G₀ : ι → ℝ → R3 → ℂ} (hG : ∀ i, HasSpanLimit (G i) (G₀ i)) :
    HasSpanLimit (fun t y => ∑ i, G i t y) (fun L y => ∑ i, G₀ i L y) := by
  choose κ hκ v f P hv hf he he₀ using hG
  refine ⟨Σ i, κ i, inferInstance, fun x => v x.1 x.2, fun x => f x.1 x.2, fun x => P x.1 x.2,
    fun x => hv _ _, fun x => hf _ _, (eventually_all.2 he).mono fun t ht y => ?_, fun L y => ?_⟩
  · simp only [ht _ y, Fintype.sum_sigma]
  · simp only [he₀ _ L y, Fintype.sum_sigma]

lemma add (hG : HasSpanLimit G G₀) (hH : HasSpanLimit H H₀) :
    HasSpanLimit (fun t y => G t y + H t y) (fun L y => G₀ L y + H₀ L y) := by
  simpa using sum (ι := Fin 2) (G := ![G, H]) (G₀ := ![G₀, H₀]) (Fin.forall_fin_two.2 ⟨hG, hH⟩)

lemma zero : HasSpanLimit (fun _ _ => 0) fun _ _ => 0 :=
  ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, nofun, by simp, by simp⟩

lemma sum_mem {κ : Type} {s : Finset κ} {G G₀ : κ → ℝ → R3 → ℂ}
    (hG : ∀ i ∈ s, HasSpanLimit (G i) (G₀ i)) :
    HasSpanLimit (fun t y => ∑ i ∈ s, G i t y) (fun L y => ∑ i ∈ s, G₀ i L y) :=
  (sum fun i : s => hG i i.2).congr
    (.of_forall fun _ _ => (Finset.sum_coe_sort s fun i => G i _ _).symm)
    fun _ _ => (Finset.sum_coe_sort s fun i => G₀ i _ _).symm

/-- A factor with a limit. -/
lemma mul_left (hG : HasSpanLimit G G₀) {s : ℝ → ℂ} {S : ℂ[X]} (hs : HasLogLimit s S) :
    HasSpanLimit (fun t y => s t * G t y) (fun L y => S.eval (L : ℂ) * G₀ L y) := by
  obtain ⟨ι, _, v, f, P, hv, hf, he, he₀⟩ := hG
  refine ⟨ι, inferInstance, v, fun x t => s t * f x t, fun x => S * P x, hv,
    fun x => hs.mul (hf x), he.mono fun t ht y => ?_, fun L y => ?_⟩
  · simp only [ht y, Finset.mul_sum, mul_assoc]
  · simp only [he₀ L y, Finset.mul_sum, eval_mul, mul_assoc]

/-- The integral against a function in `L²`. -/
lemma integral (hG : HasSpanLimit G G₀) {ψ : R3 → ℝ} (hψ : MemLp ψ 2 volume) :
    (∀ᶠ t in 𝓝[>] 0, Integrable fun y => ψ y • G t y) ∧
    (∀ L, Integrable fun y => ψ y • G₀ L y) ∧
    ∃ P : ℂ[X], HasLogLimit (fun t => ∫ y, ψ y • G t y) P ∧
      ∀ L : ℝ, P.eval (L : ℂ) = ∫ y, ψ y • G₀ L y := by
  obtain ⟨ι, _, v, f, P, hv, hf, he, he₀⟩ := hG
  have h1 (x : ι) : Integrable fun y => ψ y • v x y := L2Limit.integrable_smul hψ (hv x)
  have h2 (c : ι → ℂ) (y : R3) : ψ y • ∑ x, c x * v x y = ∑ x, c x * (ψ y • v x y) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => (mul_smul_comm _ _ _).symm
  have h3 (c : ι → ℂ) : Integrable (fun y => ψ y • ∑ x, c x * v x y) ∧
      ∫ y, ψ y • ∑ x, c x * v x y = ∑ x, c x * ∫ y, ψ y • v x y := by
    simp only [h2]
    refine ⟨integrable_finsetSum _ fun x _ => (h1 x).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun x _ => (h1 x).const_mul _]
    simp only [integral_const_mul]
  refine ⟨he.mono fun t ht => ?_, fun L => ?_, ∑ x, P x * C (∫ y, ψ y • v x y), ?_, fun L => ?_⟩
  · simpa only [ht] using (h3 fun x => f x t).1
  · simpa only [he₀] using (h3 fun x => (P x).eval (L : ℂ)).1
  · refine (HasLogLimit.sum fun x _ => (hf x).mul (.const _)).congr (he.mono fun t ht => ?_)
    simpa only [ht] using (h3 fun x => f x t).2
  · simp only [he₀, (h3 _).2, eval_finsetSum, eval_mul, eval_C]

/-- An equation for small `t` holds for the polynomials. -/
theorem integral_eq_zero (hG : HasSpanLimit G G₀) (hH : HasSpanLimit H H₀) {ψ χ : R3 → ℝ}
    (hψ : MemLp ψ 2 volume) (hχ : MemLp χ 2 volume)
    (h : ∀ᶠ t in 𝓝[>] 0, ∫ y, (ψ y • G t y + χ y • H t y) = 0) (L : ℝ) :
    ∫ y, (ψ y • G₀ L y + χ y • H₀ L y) = 0 := by
  obtain ⟨h1, h2, P, hP, hP₀⟩ := hG.integral hψ
  obtain ⟨h3, h4, Q, hQ, hQ₀⟩ := hH.integral hχ
  have h5 : P + Q = 0 := by
    refine (hP.add hQ).unique (C_0 (R := ℂ) ▸ (HasLogLimit.const 0).congr ?_)
    filter_upwards [h, h1, h3] with t ht ht1 ht3
    rw [← integral_add ht1 ht3, ht]
  rw [integral_add (h2 L) (h4 L), ← hP₀, ← hQ₀, ← eval_add, h5, eval_zero]

end HasSpanLimit

/-! ### Admissible functions -/

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {T : ℝ}
  {f : E × ℝ → ℝ → ℂ} {a : E}

lemma IsPairAdmissibleRatio.hasLogLimit {g : E × ℝ → ℂ} (hg : IsPairAdmissibleRatio V T g 0)
    (ha : a ∈ V) : HasLogLimit (fun t => g (a, t)) (logLimit fun t => g (a, t)) := by
  obtain ⟨K, h, hh⟩ := HasLogSection.of_laurent (hg.2.1 a ha)
  have h1 := hh.hasLogLimit.self_of_nhds
  rwa [h1.logLimit_eq]

/-- An admissible function has a limit at small ratio, also if `τ` changes a little with `t`. -/
lemma IsPairAdmissiblePolynomial.hasLogLimit (hf : IsPairAdmissiblePolynomial V T f 0) (hT : 0 < T)
    (ha : a ∈ V) {τ : ℝ} {l : ℝ → ℝ} (hl : HasLogLimit (fun t => (l t : ℂ)) (C (τ : ℂ))) :
    HasLogLimit (fun t => f (a, t) (l t)) (logLimit fun t => f (a, t) τ) := by
  obtain ⟨K, g, hg, he⟩ := hf
  have key {l : ℝ → ℝ} (hl : HasLogLimit (fun t => (l t : ℂ)) (C (τ : ℂ))) :
      HasLogLimit (fun t => f (a, t) (l t))
        (∑ j : Fin (K + 1), C (τ : ℂ) ^ (j : ℕ) * logLimit fun t => g j (a, t)) := by
    refine (HasLogLimit.sum (s := Finset.univ) fun (j : Fin (K + 1)) _ =>
      (hl.pow (j : ℕ)).mul ((hg j).hasLogLimit ha)).congr ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    simp only [he a ha t ht, Complex.real_smul, Complex.ofReal_pow]
  rw [(key (l := fun _ => τ) (.const _)).logLimit_eq]
  exact key hl

lemma IsPairAdmissiblePolynomial.section_zero (hf : IsPairAdmissiblePolynomial V T f 0)
    (hV : IsOpen V) (hT : 0 < T) (ha : a ∈ V) (τ : ℝ) :
    IsSmoothLaurentSectionAt (fun p => f p τ) a 0 := by
  obtain ⟨K, g, hg, he⟩ := hf
  refine (IsSmoothLaurentSectionAt.sum fun j =>
    ((hg j).const_smul (τ ^ (j : ℕ))).2.1 a ha).congr ?_
  filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually (hV.mem_nhds ha)),
    nhdsWithin_le_nhds (continuousAt_snd.eventually (gt_mem_nhds hT)), self_mem_nhdsWithin]
    with p hp hp' hp0
  exact he _ hp _ ⟨hp0, hp'⟩ τ

/-- The polynomial is smooth in the parameter. -/
lemma IsPairAdmissiblePolynomial.contDiffAt_logLimit (hf : IsPairAdmissiblePolynomial V T f 0)
    (hV : IsOpen V) (hT : 0 < T) (ha : a ∈ V) (τ : ℝ) {L : E → ℝ} (hL : ContDiffAt ℝ ∞ L a) :
    ContDiffAt ℝ ∞ (fun b => (logLimit fun t => f (b, t) τ).eval (L b : ℂ)) a := by
  obtain ⟨K, h, hh⟩ := HasLogSection.of_laurent (hf.section_zero hV hT ha τ)
  exact (hh.contDiffAt_eval hL).congr_of_eventuallyEq
    (hh.hasLogLimit.mono fun b hb => by simp only [hb.logLimit_eq])

/-- The derivative in `log t` acts on the polynomial. -/
lemma IsPairAdmissiblePolynomial.hasLogLimit_deriv (hf : IsPairAdmissiblePolynomial V T f 0)
    (hV : IsOpen V) (hT : 0 < T) (ha : a ∈ V) (τ : ℝ) :
    HasLogLimit (fun t => (t : ℂ) * deriv (fun s => f (a, s) τ) t)
      (derivative (logLimit fun t => f (a, t) τ)) := by
  obtain ⟨K, h, hh⟩ := HasLogSection.of_laurent (hf.section_zero hV hT ha τ)
  rw [hh.hasLogLimit.self_of_nhds.logLimit_eq]
  exact hh.hasLogLimit_deriv

end Value

/-- The transport operator of order `i` acts as `d • (∂ - i)`. -/
lemma IsPairAdmissiblePolynomial.pairTransport_hasLogLimit
    (hf : IsPairAdmissiblePolynomial V (d / D) f 0) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) {a : Config m × Config 1} (ha : a ∈ V) (r i : ℕ) (τ : ℝ) :
    HasLogLimit (fun t => pairTransport D d r i f (a, t) τ)
      (C (d : ℂ) * (derivative (logLimit fun t => f (a, t) τ) -
        C (i : ℂ) * logLimit fun t => f (a, t) τ)) := by
  have hT := div_pos hd hD
  have h1 : DifferentiableAt ℝ (fun t : ℝ => d - D * t) 0 := by fun_prop
  have h2 : DifferentiableAt ℝ (fun t : ℝ => pairCrossNormalizedJoint (a, t)) 0 :=
    ((pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain (hV' ha) 0)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have h3 : DifferentiableAt ℝ (fun t : ℝ => d * i + D * t * (r + pairPhaseResidue D d a) -
      t * (pairCrossNormalizedJoint (a, t) - pairCrossNormalizedJoint (a, 0))) 0 := by
    fun_prop
  have h4 : HasLogLimit (fun t => f (a, t) τ) _ := hf.hasLogLimit hT ha (l := fun _ => τ) (.const _)
  refine (((HasLogLimit.ofReal h1).mul (hf.hasLogLimit_deriv hV hT ha τ)).add
    (((HasLogLimit.ofReal h3).mul h4).const_mul (-1))).congr (.of_forall fun t => ?_)
      |>.trans_poly ?_
  · simp only [pairTransport, Complex.real_smul]
    push_cast
    ring
  · simp
    ring

/-! ### The inner variable -/

/-- The coefficient as a function of the inner variable and the ratio is a section at zero. -/
theorem IsPairAdmissiblePolynomial.pairInnerPath_section
    (hf : IsPairAdmissiblePolynomial V (d / D) f 0) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) (τ : ℝ) {a : Config m × Config 1} (ha : a ∈ V) :
    IsSmoothLaurentSectionAt (fun p : Config 1 × ℝ => pairInnerPath D d f (a, p.2) τ p.1)
      a.2 0 := by
  have hT : 0 < d / D := div_pos hd hD
  obtain ⟨K, g, hg, he⟩ := hf
  let η : Config 1 → Config m × Config 1 := fun Y => (a.1, Y)
  have hη : AnalyticAt ℝ η a.2 := analyticAt_const.prod analyticAt_id
  have hu0 : 0 < ‖a.2‖ := norm_pos_iff.2 (hV' ha).2.1
  have hu : AnalyticAt ℝ (fun Y : Config 1 => ‖Y‖⁻¹) a.2 :=
    analyticAt_invNorm_euclidean _ (hV' ha).2.1
  let ρ : Config 1 → ℝ := fun Y => ‖Y‖ / ‖a.2‖
  have hρ : AnalyticAt ℝ ρ a.2 := by
    simpa [ρ, div_eq_mul_inv] using
      (hu.fun_inv (inv_ne_zero hu0.ne')).fun_mul (analyticAt_const (v := ‖a.2‖⁻¹))
  have hρ0 : 0 < ρ a.2 := div_pos hu0 hu0
  have h1 : AnalyticAt ℝ (fun p : Config 1 × ℝ => 1 - D * (p.2 * ρ p.1) / d) (a.2, 0) :=
    analyticAt_const.sub ((analyticAt_const.mul (analyticAt_snd.mul
      (hρ.comp_of_eq analyticAt_fst rfl))).div_const)
  have h2 := analyticAt_log_comp h1 (by simp)
  have h2' : AnalyticAt ℝ (fun p : Config 1 × ℝ => Real.log (1 - D * p.2 / d)) (a.2, 0) :=
    analyticAt_log_comp (analyticAt_const.sub
      ((analyticAt_const.mul analyticAt_snd).div_const)) (by simp)
  have h3 : AnalyticAt ℝ (fun p : Config 1 × ℝ => Real.exp (pairPhaseResidue D d (η p.1) *
      Real.log (1 - D * (p.2 * ρ p.1) / d))) (a.2, 0) :=
    ((((pairPhaseResidue_analyticAt D d (hV' ha)).comp_of_eq hη rfl).comp_of_eq
      analyticAt_fst rfl).fun_mul h2).rexp'
  have h4 : AnalyticAt ℝ (fun p : Config 1 × ℝ => τ + -Real.log (1 - D * p.2 / d) +
      Real.log (1 - D * (p.2 * ρ p.1) / d)) (a.2, 0) :=
    (analyticAt_const.fun_add h2'.fun_neg).fun_add h2
  have h5 (j : Fin (K + 1)) := (IsSmoothLaurentSectionAt.of_section (.of_analyticAt
    (h3.fun_mul (h4.fun_pow j)))).smul (IsSmoothLaurentSectionAt.comp_analyticAt (η := η)
      ((hg j).2.1 a ha) hη hρ hρ0)
  refine (zero_add (0 : ℤ) ▸ IsSmoothLaurentSectionAt.sum h5).congr ?_
  have h6 : ∀ᶠ p : Config 1 × ℝ in 𝓝 (a.2, 0), η p.1 ∈ V ∧ 0 < ρ p.1 ∧ p.2 * ρ p.1 < d / D := by
    have h7 : ContinuousAt (fun p : Config 1 × ℝ => ρ p.1) (a.2, 0) :=
      ContinuousAt.comp (g := ρ) (x := (a.2, (0 : ℝ))) hρ.continuousAt continuousAt_fst
    have h8 : ContinuousAt (fun p : Config 1 × ℝ => η p.1) (a.2, 0) :=
      ContinuousAt.comp (g := η) (x := (a.2, (0 : ℝ))) hη.continuousAt continuousAt_fst
    exact (h8.eventually (hV.mem_nhds ha)).and ((h7.eventually (lt_mem_nhds hρ0)).and
      ((continuousAt_snd.mul h7).eventually (gt_mem_nhds (by simpa using hT))))
  filter_upwards [nhdsWithin_le_nhds h6, self_mem_nhdsWithin] with p hp hp0
  simp only [pairInnerPath]
  rw [he _ hp.1 _ ⟨mul_pos hp0 hp.2.1, hp.2.2⟩, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  rfl

/-- The polynomial of the coefficient at the inner variable `Y`. -/
lemma IsPairAdmissiblePolynomial.pairInnerPath_hasLogLimit
    (hf : IsPairAdmissiblePolynomial V (d / D) f 0) (hV' : V ⊆ pairNonparallel m) (hD : 0 < D)
    (hd : 0 < d) (τ : ℝ) {a : Config m × Config 1} (ha : ‖a.2‖ = 1) {Y : Config 1}
    (hY : (a.1, Y) ∈ V) :
    HasLogLimit (fun t => pairInnerPath D d f (a, t) τ Y)
      ((logLimit fun t => f ((a.1, Y), t) τ).comp (X + C (Real.log ‖Y‖ : ℂ))) := by
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 (hV' hY).2.1
  have h1 (c : ℝ) : DifferentiableAt ℝ (fun t : ℝ => Real.log (1 - D * (t * c) / d)) 0 := by
    refine DifferentiableAt.log (by fun_prop) (by simp)
  have h2 (c : ℝ) : HasLogLimit (fun t : ℝ => (Real.log (1 - D * (t * c) / d) : ℂ)) (C 0) := by
    simpa using HasLogLimit.ofReal (h1 c)
  have h3 : HasLogLimit (fun t : ℝ => ((τ - Real.log (1 - D * (t * ‖Y‖⁻¹) / d) +
      Real.log (1 - D * (t * 1) / d) : ℝ) : ℂ)) (C (τ : ℂ)) := by
    have := ((HasLogLimit.const (τ : ℂ)).add ((h2 ‖Y‖⁻¹).const_mul (-1))).add (h2 1)
    rw [map_zero, mul_zero, add_zero, add_zero] at this
    exact this.congr (.of_forall fun t => by push_cast; ring)
  have h4 := (hf.hasLogLimit (div_pos hd hD) hY h3).comp_mul_right hY0
  have h5 : HasLogLimit (fun t : ℝ => ((Real.exp (pairPhaseResidue D d (a.1, Y) *
      Real.log (1 - D * (t * ‖Y‖) / d)) : ℝ) : ℂ)) (C 1) := by
    simpa using HasLogLimit.ofReal ((h1 ‖Y‖).const_mul (pairPhaseResidue D d (a.1, Y))).exp
  have h6 := h5.mul h4
  rw [map_one, one_mul] at h6
  refine h6.congr (.of_forall fun t => ?_)
  simp only [pairInnerPath, ha, div_one, pairCharacteristicOuterLog, Complex.real_smul, mul_one,
    mul_inv_cancel_right₀ hY0.ne']

/-- The part of a tag that does not depend on the electrons that stay. -/
def tagRest {k : ℕ} (h : ℕ) (γ : Config k → ℝ) (j : ℤ) (l : ℝ) (X : Config k) (z : ℂ)
    (z₁ z₂ : Fin k × Fin 3 → ℂ) : ℂ :=
  let g := seriesLogAmplitude γ j l
  if h = 2 then (1 / 2 : ℝ) • ∑ e, (z₂ e + ((2 * partialDeriv e g X) • z₁ e +
    (partialDeriv e (partialDeriv e g) X + partialDeriv e g X ^ 2) • z)) else 0

lemma exists_tagRest_limit {k : ℕ} {S : Set (Config k)} (hS : IsOpenCone S) {γ : Config k → ℝ}
    (hγ : ContDiffOn ℝ ∞ γ S) {Y : Config k} (hY : Y ∈ S) (h : ℕ) (j : ℤ) {l : ℝ → ℝ} {τ : ℝ}
    (hl : HasLogLimit (fun t => (l t : ℂ)) (X + C (τ : ℂ))) {z : ℝ → ℂ}
    {z₁ z₂ : ℝ → Fin k × Fin 3 → ℂ} {P : ℂ[X]} {P₁ P₂ : Fin k × Fin 3 → ℂ[X]}
    (h0 : HasLogLimit z P) (h1 : ∀ e, HasLogLimit (z₁ · e) (P₁ e))
    (h2 : ∀ e, HasLogLimit (z₂ · e) (P₂ e)) :
    ∃ Q, HasLogLimit (fun t => tagRest h γ j (l t) Y (z t) (z₁ t) (z₂ t)) Q ∧ ∀ L : ℝ,
      Q.eval (L : ℂ) = tagRest h γ j (L + τ) Y (P.eval (L : ℂ)) (fun e => (P₁ e).eval (L : ℂ))
        fun e => (P₂ e).eval (L : ℂ) := by
  by_cases hh : h = 2
  · let A (e : Fin k × Fin 3) : ℝ := partialDeriv e (seriesLogAmplitude γ j 0) Y
    let A' (e : Fin k × Fin 3) : ℝ := partialDeriv e (partialDeriv e (seriesLogAmplitude γ j 0)) Y
    let B (e : Fin k × Fin 3) : ℝ := partialDeriv e γ Y
    let B' (e : Fin k × Fin 3) : ℝ := partialDeriv e (partialDeriv e γ) Y
    have e1 (l : ℝ) (z : ℂ) (z₁ z₂ : Fin k × Fin 3 → ℂ) : tagRest h γ j l Y z z₁ z₂ =
        (1 / 2) * ∑ e, (z₂ e + (2 * (A e + -(B e) * l) * z₁ e +
          ((A' e + -(B' e) * l) + (A e + -(B e) * l) ^ 2) * z)) := by
      simp only [tagRest, hh, ite_true, Complex.real_smul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      obtain ⟨h3, h4⟩ := partialDeriv_seriesLogAmplitude_affine hS hγ j l hY e
      rw [h3, h4]
      simp only [A, A', B, B']
      push_cast
      ring
    have h3 (e : Fin k × Fin 3) := (HasLogLimit.const (A e)).add (hl.const_mul (-(B e)))
    have h4 (e : Fin k × Fin 3) := (HasLogLimit.const (A' e)).add (hl.const_mul (-(B' e)))
    refine ⟨_, ((HasLogLimit.sum (s := Finset.univ) fun e _ => (h2 e).add
      ((((h3 e).const_mul 2).mul (h1 e)).add (((h4 e).add ((h3 e).pow 2)).mul h0))).const_mul
        (1 / 2)).congr (.of_forall fun t => e1 _ _ _ _), fun L => ?_⟩
    rw [e1]
    simp [eval_finsetSum]
  · refine ⟨C 0, (HasLogLimit.const 0).congr (.of_forall fun t => ?_), fun L => ?_⟩ <;>
      simp [tagRest, hh]

lemma tagForm_eq_tagRest {k q : ℕ} (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ)
    (j : ℤ) (l : ℝ) (X : Config k) (z : ℂ) (z₁ z₂ : Fin k × Fin 3 → ℂ) :
    tagForm mol h y γ j l X z z₁ z₂ =
      mol.tagMultipole (h - 1) X y • z - tagRest h γ j l X z z₁ z₂ := rfl

/-- Near a unit vector the log can be inserted in the function. -/
lemma normalizedHigherTag_congr_log {k q : ℕ} {b : ℝ → Config k → ℂ} {φ : Config k → ℂ} {l : ℝ}
    {X : Config k} (hX : ‖X‖ = 1) (hb : (fun Y => b (l + Real.log ‖Y‖) Y) =ᶠ[𝓝 X] φ)
    (mol : Molecule) (h : ℕ) (y : Fin q → R3) (γ : Config k → ℝ) (j : ℤ) :
    normalizedHigherTag mol h y γ j l b X = normalizedHigherTag mol h y γ j l (fun _ => φ) X := by
  have h1 : b l X = φ X := by simpa [hX] using hb.eq_of_nhds
  simp only [normalizedHigherTag, (InnerProductSpace.laplacian_congr_nhds hb).eq_of_nhds,
    partialDeriv, hb.fderiv_eq, h1]

/-- A higher tag of a function with a finite expansion in `log t`. -/
theorem hasSpanLimit_normalizedHigherTag {k K : ℕ} {S : Set (Config k)} (hS : IsDirectionCone S)
    (hS' : IsOpenCone S) {γ : Config k → ℝ} (hγ : ContDiffOn ℝ ∞ γ S) {X₀ : Config k}
    (hX : X₀ ∈ S) (hX' : ‖X₀‖ = 1) (mol : Molecule) {h : ℕ} (hh : 2 ≤ h) (j : ℤ)
    {g : Fin (K + 1) → Config k × ℝ → ℂ} {Ψ : Config k × ℝ → ℂ} (hg : HasLogSection g Ψ X₀)
    (hΨ : ∀ᶠ t in 𝓝[>] 0, ContDiffAt ℝ ∞ (fun Y => Ψ (Y, t)) X₀) {Λ : Config k → ℂ[X]} {τ : ℝ}
    (hΛ : ∀ᶠ Y in 𝓝 X₀, logSectionPoly g Y = (Λ Y).comp (X + C (Real.log ‖Y‖ : ℂ))) {l : ℝ → ℝ}
    (hl : HasLogLimit (fun t => (l t : ℂ)) (X + C (τ : ℂ))) {q : ℝ} (hq : 0 < q) {w : R3 → ℂ}
    (hw : HasWeight q w) :
    HasSpanLimit
      (fun t y => normalizedHigherTag mol h (fun _ : Fin 1 => y) γ j (l t)
        (fun _ Y => Ψ (Y, t)) X₀ * w y)
      (fun L y => normalizedHigherTag mol h (fun _ : Fin 1 => y) γ j (L + τ)
        (fun r Y => (Λ Y).eval ((r - τ : ℝ) : ℂ)) X₀ * w y) := by
  let v (e : Fin k × Fin 3) : Config k := EuclideanSpace.single e 1
  have h0 := hg.hasLogLimit.self_of_nhds
  have h1 (e : Fin k × Fin 3) := (hg.fderiv_fst (v e)).hasLogLimit.self_of_nhds
  have h2 (e : Fin k × Fin 3) := ((hg.fderiv_fst (v e)).fderiv_fst (v e)).hasLogLimit.self_of_nhds
  obtain ⟨Q, hQ, hQ'⟩ := exists_tagRest_limit hS' hγ hX h j hl h0 h1 h2
  -- the function of `y`
  obtain ⟨hc, A, p, hA⟩ := tagMultipole_growth (q := 1) mol hS hX (h := h - 1) (by omega)
  have hM : MemLp (fun y : R3 => (mol.tagMultipole (h - 1) X₀ (fun _ : Fin 1 => y) : ℂ) * w y) 2
      volume := by
    have h3 := HasWeight.polynomial_mul (ε := q) (t := 0) (K := A) (p := p) (by simpa using hw) hq
      (by simpa using (norm_nonneg _).trans (hA 0))
      (hc.comp oneConfig.continuous).aestronglyMeasurable fun y => by simpa using hA (oneConfig y)
    simpa only [Function.comp_apply, ← pos_oneConfig_eq] using h3.memLp le_rfl
  have hslice {φ : Config k → ℂ} (hφ : ContDiffAt ℝ ∞ φ X₀) (l : ℝ) (y : R3) :
      normalizedHigherTag mol h (fun _ : Fin 1 => y) γ j l (fun _ Y => φ Y) X₀ =
        tagForm mol h (fun _ : Fin 1 => y) γ j l X₀ (φ X₀) (fun e => fderiv ℝ φ X₀ (v e))
          fun e => fderiv ℝ (fun b => fderiv ℝ φ b (v e)) X₀ (v e) :=
    normalizedHigherTag_slice (w := id) (T := .id ℝ (Config k)) (fun Y => hasFDerivAt_id Y)
      contDiff_id hφ mol h (fun _ : Fin 1 => y) γ j l
  refine ((HasSpanLimit.of_mul hM h0).add (.of_mul ((hw.mono hq.le).memLp le_rfl)
    (hQ.const_mul (-1)))).congr (hΨ.mono fun t ht y => ?_) fun L y => ?_
  · rw [hslice ht, tagForm_eq_tagRest, Complex.real_smul]
    ring
  · have h3 : (fun Y => (Λ Y).eval ((L + τ + Real.log ‖Y‖ - τ : ℝ) : ℂ)) =ᶠ[𝓝 X₀]
        fun Y => (logSectionPoly g Y).eval (L : ℂ) := hΛ.mono fun Y hY => by
      simp only [hY, eval_comp, eval_add, eval_X, eval_C, ← Complex.ofReal_add]
      congr 2
      ring
    have h4 (e : Fin k × Fin 3) : (fun b => fderiv ℝ (fun Y => (logSectionPoly g Y).eval (L : ℂ)) b
        (v e)) =ᶠ[𝓝 X₀] _ := hg.eval_fderiv_fst (v e) L
    have h5 (e : Fin k × Fin 3) := ((hg.fderiv_fst (v e)).eval_fderiv_fst (v e) L).self_of_nhds
    rw [normalizedHigherTag_congr_log hX' h3, hslice (hg.contDiffAt_eval contDiffAt_const),
      tagForm_eq_tagRest,
      Complex.real_smul]
    simp only [(h4 _).fderiv_eq, (h4 _).eq_of_nhds, h5, eval_mul, eval_C, hQ']
    ring

/-- **The tag in the inner variable at small ratio.** It is the tag of the polynomials. -/
theorem IsPairAdmissiblePolynomial.hasSpanLimit_pairInnerTag
    (hf : IsPairAdmissiblePolynomial V (d / D) f 0) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) {a : Config m × Config 1} (ha : a ∈ V) (ha' : ‖a.2‖ = 1)
    {q : ℝ} (hq : 0 < q) {w : R3 → ℂ} (hw : HasWeight q w) (mol : Molecule) {h : ℕ} (hh : 2 ≤ h)
    (j : ℤ) (τ : ℝ) :
    HasSpanLimit
      (fun t y => pairInnerTag mol D d h (fun _ : Fin 1 => y) (tagExponent mol 1 d) j f (a, t) τ *
        w y)
      (fun L y => normalizedHigherTag mol h (fun _ : Fin 1 => y) (tagExponent mol 1 d) j (L + τ)
        (fun r Y => (logLimit fun t => f ((a.1, Y), t) τ).eval ((r - τ : ℝ) : ℂ)) a.2 * w y) := by
  have hT := div_pos hd hD
  obtain ⟨K, g, hg⟩ := HasLogSection.of_laurent (hf.pairInnerPath_section hV hV' hD hd τ ha)
  have hx := norm_ne_zero_iff.2 (hV' ha).1
  have h1 : DifferentiableAt ℝ (fun t : ℝ => Real.log (1 - D * t / d)) 0 :=
    DifferentiableAt.log (by fun_prop) (by simp)
  have h2 : HasLogLimit (fun t => (pairCharacteristicInnerLog D d τ t : ℂ)) (X + C (τ : ℂ)) := by
    refine ((HasLogLimit.log.add (.const (τ : ℂ))).add ((HasLogLimit.ofReal h1).const_mul
      (-1))).congr (.of_forall fun t => ?_) |>.trans_poly (by simp)
    simp only [pairCharacteristicInnerLog, pairCharacteristicOuterLog]
    push_cast
    ring
  have h3 : HasLogLimit (fun t : ℝ => ((Real.exp (-(pairPhaseResidue D d a *
      Real.log (1 - D * t / d))) : ℝ) : ℂ)) (C 1) := by
    simpa using HasLogLimit.ofReal ((h1.const_mul (pairPhaseResidue D d a)).neg.exp)
  refine ((hasSpanLimit_normalizedHigherTag isDirectionCone_single isOpenCone_compl_zero
    (isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl).smooth (hV' ha).2.1 ha' mol
    hh j hg (Λ := fun Y => logLimit fun t => f ((a.1, Y), t) τ) ?_ ?_ h2 hq hw).mul_left h3).congr
      (.of_forall fun t y => ?_) fun L y => ?_
  · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    simp only [pairInnerPath_eq (hV' ha)]
    refine ((hf.fderiv_pairPath hV hV' hD hd (b := a) ha ?_).1).comp a.2
      (contDiffAt_const.prodMk contDiffAt_id)
    rwa [ha', div_one, one_div, mul_inv_cancel_right₀ hx]
  · filter_upwards [hg.hasLogLimit, (hV.preimage (Continuous.prodMk_right a.1)).mem_nhds ha]
      with Y h4 h5
    exact h4.unique (hf.pairInnerPath_hasLogLimit hV' hD hd τ ha' h5)
  · simp only [pairInnerTag, Complex.real_smul, mul_assoc]
  · simp

/-- A finite sum with admissible functions has a limit at small ratio. -/
lemma IsPairSpan.exists_hasSpanLimit {T q : ℝ} {G : (Config m × Config 1) × ℝ → ℝ → R3 → ℂ}
    (hG : IsPairSpan V T q G) (hq : 0 < q) (hT : 0 < T) {a : Config m × Config 1} (ha : a ∈ V)
    (τ : ℝ) : ∃ G₀, HasSpanLimit (fun t y => G (a, t) τ y) G₀ := by
  obtain ⟨ι, _, v, S, hv, hS, he⟩ := hG
  refine ⟨_, ι, inferInstance, v, fun x t => S x (a, t) τ, fun x => logLimit fun t => S x (a, t) τ,
    fun x => (hv x 0 hq).memLp le_rfl,
    fun x => (hS x).hasLogLimit hT ha (l := fun _ => τ) (.const _), ?_, fun L y => rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht using he a ha t ht τ

/-- A positive power of the ratio removes a finite sum. -/
lemma IsPairSpan.hasSpanLimit_pow {T q : ℝ} {G : (Config m × Config 1) × ℝ → ℝ → R3 → ℂ}
    (hG : IsPairSpan V T q G) (hq : 0 < q) (hT : 0 < T) {a : Config m × Config 1} (ha : a ∈ V)
    (τ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    HasSpanLimit (fun t y => (t ^ n : ℝ) • G (a, t) τ y) fun _ _ => 0 := by
  obtain ⟨G₀, h⟩ := hG.exists_hasSpanLimit hq hT ha τ
  have h1 : HasLogLimit (fun t : ℝ => ((t ^ n : ℝ) : ℂ)) (C 0) := by
    simpa [hn] using HasLogLimit.ofReal (l := fun t => t ^ n) (by fun_prop)
  exact (h.mul_left h1).congr (.of_forall fun t y => by rw [Complex.real_smul]) fun L y => by simp

end MolecularGround
