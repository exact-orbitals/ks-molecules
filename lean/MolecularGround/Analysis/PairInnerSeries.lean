module
public import MolecularGround.Analysis.PairInnerEquation
public import MolecularGround.Analysis.PairBoundedContinuation
public import MolecularGround.Analysis.PairPhaseCarrier

/-!
# The inner series of a solution in the ratio

A family of admissible functions that solves the equations of `m + 1` tags order by order in the
ratio `t = |x| / |X|` is close to polynomials in `log t` as `t → 0`. These polynomials are an inner
series: they solve the equations of the single tag at `x`.
-/

open Filter Topology MeasureTheory Polynomial Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {m : ℕ}

/-! ### The coefficients of the polynomials -/

section Coefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {T : ℝ} {g : E × ℝ → ℂ}

lemma IsPairAdmissibleRatio.contDiffOn_logLimit_coeff (hg : IsPairAdmissibleRatio V T g 0) (p : ℕ) :
    ContDiffOn ℝ ∞ (fun b => (logLimit fun t => g (b, t)).coeff p) V := fun a ha => by
  obtain ⟨K, h, hh⟩ := HasLogSection.of_laurent (hg.2.1 a ha)
  exact ((hh.contDiffAt_coeff p).congr_of_eventuallyEq
    (hh.hasLogLimit.mono fun b hb => by simp only [hb.logLimit_eq])).contDiffWithinAt

/-- On a compact set the degrees are bounded. -/
lemma IsPairAdmissibleRatio.exists_natDegree_logLimit_le (hg : IsPairAdmissibleRatio V T g 0)
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ M, ∀ b ∈ K, (logLimit fun t => g (b, t)).natDegree ≤ M := by
  refine hK.induction_on (p := fun s => ∃ M, ∀ b ∈ s, (logLimit fun t => g (b, t)).natDegree ≤ M)
    ⟨0, by simp⟩ (fun s t hst ⟨M, hM⟩ => ⟨M, fun b hb => hM b (hst hb)⟩)
    (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun b hb => hb.elim (fun h => (hM b h).trans
      (le_max_left _ _)) fun h => (hN b h).trans (le_max_right _ _)⟩) fun a ha => ?_
  obtain ⟨M, h, hh⟩ := HasLogSection.of_laurent (hg.2.1 a (hKV ha))
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hh.hasLogLimit, M, fun b hb => by
    rw [HasLogLimit.logLimit_eq hb]
    exact logSectionPoly_natDegree_le h b⟩

end Coefficient

/-! ### Finite sums of monomials -/

/-- `φ` is a finite sum of monomials in `a`, `l` and `λ`. The coefficients are smooth functions of
the two directions. -/
def IsLogMonomialSum (V : Set (Config m × Config 1))
    (φ : ℝ → ℝ → ℝ → Config m × Config 1 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p q r : ι → ℕ) (c : ι → Config m × Config 1 → ℂ),
    (∀ j, ContDiffOn ℝ ∞ (c j) V ∧
      ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ V, c j (s • X.1, t • X.2) = c j X) ∧
    ∀ a l lam : ℝ, ∀ X ∈ V,
      φ a l lam X = ∑ j, (a ^ p j * l ^ q j * lam ^ r j : ℝ) • c j X

namespace IsLogMonomialSum

variable {V : Set (Config m × Config 1)} {φ ψ : ℝ → ℝ → ℝ → Config m × Config 1 → ℂ}

lemma congr (hφ : IsLogMonomialSum V φ) (h : ∀ a l lam, ∀ X ∈ V, ψ a l lam X = φ a l lam X) :
    IsLogMonomialSum V ψ := by
  obtain ⟨ι, _, p, q, r, c, hc, he⟩ := hφ
  exact ⟨ι, inferInstance, p, q, r, c, hc, fun a l lam X hX =>
    (h a l lam X hX).trans (he a l lam X hX)⟩

lemma of_coeff {c : Config m × Config 1 → ℂ} (hc : ContDiffOn ℝ ∞ c V)
    (hc' : ∀ s t : ℝ, 0 < s → 0 < t → ∀ X ∈ V, c (s • X.1, t • X.2) = c X) :
    IsLogMonomialSum V fun _ _ _ => c :=
  ⟨Unit, inferInstance, 0, 0, 0, fun _ => c, fun _ => ⟨hc, hc'⟩, by simp⟩

lemma sum {ι : Type} [Fintype ι] {φ : ι → ℝ → ℝ → ℝ → Config m × Config 1 → ℂ}
    (hφ : ∀ i, IsLogMonomialSum V (φ i)) :
    IsLogMonomialSum V fun a l lam X => ∑ i, φ i a l lam X := by
  choose κ hκ p q r c hc he using hφ
  refine ⟨Σ i, κ i, inferInstance, fun x => p x.1 x.2, fun x => q x.1 x.2, fun x => r x.1 x.2,
    fun x => c x.1 x.2, fun x => hc _ _, fun a l lam X hX => ?_⟩
  simp only [he _ a l lam X hX, Fintype.sum_sigma]

lemma add (hφ : IsLogMonomialSum V φ) (hψ : IsLogMonomialSum V ψ) :
    IsLogMonomialSum V fun a l lam X => φ a l lam X + ψ a l lam X := by
  simpa using sum (ι := Fin 2) (φ := ![φ, ψ]) (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)

lemma mul_monomial (hφ : IsLogMonomialSum V φ) (p' q' r' : ℕ) : IsLogMonomialSum V
    fun a l lam X => (a ^ p' * l ^ q' * lam ^ r' : ℝ) • φ a l lam X := by
  obtain ⟨ι, _, p, q, r, c, hc, he⟩ := hφ
  refine ⟨ι, inferInstance, fun j => p' + p j, fun j => q' + q j, fun j => r' + r j, c, hc,
    fun a l lam X hX => ?_⟩
  simp only [he a l lam X hX, Finset.smul_sum, smul_smul, pow_add]
  exact Finset.sum_congr rfl fun j _ => by congr 1; ring

lemma neg (hφ : IsLogMonomialSum V φ) : IsLogMonomialSum V fun a l lam X => -φ a l lam X := by
  obtain ⟨ι, _, p, q, r, c, hc, he⟩ := hφ
  exact ⟨ι, inferInstance, p, q, r, fun j X => -c j X, fun j => ⟨(hc j).1.neg,
    fun s t hs ht X hX => congrArg Neg.neg ((hc j).2 s t hs ht X hX)⟩, fun a l lam X hX => by
      simp only [he a l lam X hX, smul_neg, Finset.sum_neg_distrib]⟩

/-- The factor `(l - a) ^ n`. -/
lemma sub_pow_mul (hφ : IsLogMonomialSum V φ) (n : ℕ) :
    IsLogMonomialSum V fun a l lam X => ((l - a : ℝ) : ℂ) ^ n * φ a l lam X := by
  induction n with
  | zero => simpa using hφ
  | succ n ih =>
    refine ((ih.mul_monomial 0 1 0).add (ih.mul_monomial 1 0 0).neg).congr fun a l lam X _ => ?_
    simp only [Complex.real_smul]
    push_cast
    ring

end IsLogMonomialSum

/-- The coefficient of an admissible function at ratio zero is a finite sum of monomials, on a set
of directions whose unit vectors lie in a compact set. -/
theorem IsPairAdmissiblePolynomial.isLogMonomialSum {V V₁ K : Set (Config m × Config 1)} {T : ℝ}
    {f : (Config m × Config 1) × ℝ → ℝ → ℂ} (hf : IsPairAdmissiblePolynomial V T f 0) (hT : 0 < T)
    (hV' : V ⊆ pairNonparallel m) (hu : ∀ a ∈ V, (pairUnit a.1, pairUnit a.2) ∈ V)
    (hfs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ, f ((s • a.1, t • a.2), ρ) τ = f (a, ρ) τ)
    (hK : IsCompact K) (hKV : K ⊆ V) (hV₁ : V₁ ⊆ V)
    (hK₁ : ∀ a ∈ V₁, (pairUnit a.1, pairUnit a.2) ∈ K) :
    IsLogMonomialSum V₁ fun a l _ X => (logLimit fun t => f (X, t) a).eval ((l - a : ℝ) : ℂ) := by
  obtain ⟨n, g, hg, he⟩ := hf
  choose M hM using fun j => (hg j).exists_natDegree_logLimit_le hK hKV
  let c (j : Fin (n + 1)) (p : ℕ) (X : Config m × Config 1) : ℂ :=
    (logLimit fun t => g j ((pairUnit X.1, pairUnit X.2), t)).coeff p
  have hc (j p) : IsLogMonomialSum V₁ fun _ _ _ => c j p := by
    have h1 := (hg j).contDiffOn_logLimit_coeff p
    have h2 : ContDiffOn ℝ ∞ (fun X : Config m × Config 1 => (pairUnit X.1, pairUnit X.2)) V₁ :=
      fun X hX => (analyticAt_pairUnit_prod (hV' (hV₁ hX))).contDiffAt.contDiffWithinAt
    refine .of_coeff (h1.comp h2 fun X hX => hu X (hV₁ hX)) fun s t hs ht X _ => ?_
    simp only [c, pairUnit_smul hs, pairUnit_smul ht]
  have h0 := IsLogMonomialSum.sum fun j => (IsLogMonomialSum.sum fun p : Fin (M j + 1) =>
    (hc j p).sub_pow_mul p).mul_monomial j 0 0
  refine h0.congr fun a l _ X hX => ?_
  have hX' := hu X (hV₁ hX)
  have h1 : (fun t => f (X, t) a) = fun t => f ((pairUnit X.1, pairUnit X.2), t) a := by
    funext t
    exact (hfs _ _ (inv_pos.2 (norm_pos_iff.2 (hV' (hV₁ hX)).1))
      (inv_pos.2 (norm_pos_iff.2 (hV' (hV₁ hX)).2.1)) X t a).symm
  have h2 (j : Fin (n + 1)) := ((hg j).hasLogLimit hX').const_mul ((a : ℂ) ^ (j : ℕ))
  have h3 := (HasLogLimit.sum (s := Finset.univ) fun j _ => h2 j).congr
    (g := fun t => f ((pairUnit X.1, pairUnit X.2), t) a) (by
      filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      simp only [he _ hX' t ht, Complex.real_smul, Complex.ofReal_pow])
  rw [h1, h3.logLimit_eq, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_eq_sum_range' (Nat.lt_succ_of_le (hM j _ (hK₁ X hX))),
    Finset.sum_range, Complex.real_smul]
  simp only [pow_zero, mul_one, Complex.ofReal_pow]
  exact congrArg _ (Finset.sum_congr rfl fun p _ => mul_comm _ _)

section InnerSeries

variable {mol : Molecule} {D d e : ℝ} {r : ℕ} {V : Set (Config m × Config 1)}
  {K N : ℕ → ℕ} {w : ∀ i, Fin (K i) → R3 → ℂ} {q : ℝ}
  {F : ∀ i, Fin (K i) → Fin (N i + 1) → (Config m × Config 1) × ℝ → ℝ → ℂ}
  {c : Fin (K 0) → Config m × Config 1 → ℝ → ℂ}

/-- **The inner series.** Let `e ^ (λ κ) • ∑ k, λ ^ k • F i j k` solve the equations for every real
number `λ`. Let the functions of order zero depend only on `τ + λ`, and let them have limits at
ratio zero. Then near each direction the terms without a factor `t` are an inner series. -/
theorem exists_isInnerSeries (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    (hsep : ∀ a ∈ V, IsSeparated a.1) (hq : 0 < q)
    (hw : ∀ i j, Continuous (w i j) ∧ IsWeightedH2 q (w i j) ∧ w i j 0 = 0)
    (hF : ∀ i j k, IsPairAdmissiblePolynomial V (d / D) (F i j k) 0)
    (hFs : ∀ i j k, ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ,
      F i j k ((s • a.1, t • a.2), ρ) τ = F i j k (a, ρ) τ)
    (heq : ∀ lam : ℝ, IsPairSolution mol D d e r V w fun i j p τ =>
      Real.exp (lam * pairPhaseResidue D d p.1) •
        ∑ k : Fin (N i + 1), (lam ^ (k : ℕ) : ℝ) • F i j k p τ)
    (hlead : ∀ j, ∀ a ∈ V, ∀ t ∈ Set.Ioo 0 (d / D), ∀ τ lam : ℝ,
      ∑ k : Fin (N 0 + 1), (lam ^ (k : ℕ) : ℝ) • F 0 j k (a, t) τ = F 0 j 0 (a, t) (τ + lam))
    (hc : ∀ j, ∀ a ∈ V, ∀ τ, Tendsto (fun t => F 0 j 0 (a, t) τ) (𝓝[>] 0) (𝓝 (c j a τ)))
    {a₀ : Config m × Config 1} (ha₀ : a₀ ∈ V) :
    ∃ V₁ ⊆ V, IsOpen V₁ ∧ a₀ ∈ V₁ ∧
      (∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V₁, (s • a.1, t • a.2) ∈ V₁) ∧
      ∃ B, IsInnerSeries mol D d e V₁ (pairOuterPhaseConstant D) B ∧
        ∀ a l lam : ℝ, ∀ X ∈ V₁, ∀ y, B 0 a l lam X y = ∑ j, c j X (a + lam) * w 0 j y := by
  have hT := div_pos hd hD
  obtain ⟨S, hSV, hS, V₁, hV₁, hV₁o, ha₁, hs₁, hu₁⟩ := exists_cone_compact_directions hV hV' hs ha₀
  have hu : ∀ a ∈ V, (pairUnit a.1, pairUnit a.2) ∈ V := fun a ha =>
    hs _ _ (inv_pos.2 (norm_pos_iff.2 (hV' ha).1)) (inv_pos.2 (norm_pos_iff.2 (hV' ha).2.1)) a ha
  let G (lam : ℝ) (i : ℕ) (j : Fin (K i)) (p : (Config m × Config 1) × ℝ) (τ : ℝ) : ℂ :=
    ∑ k : Fin (N i + 1), (lam ^ (k : ℕ) : ℝ) • F i j k p τ
  let B (i : ℕ) (a l lam : ℝ) : Config m × Config 1 → R3 → ℂ :=
    innerCoefficient (w i) (G lam i) a l
  -- the first coefficient
  have hB0 (a l lam : ℝ) {X} (hX : X ∈ V) (y : R3) :
      B 0 a l lam X y = ∑ j, c j X (a + lam) * w 0 j y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : HasLogLimit (fun t => G lam 0 j (X, t) a) _ :=
      ((hF 0 j 0).hasLogLimit hT hX (l := fun _ => a + lam) (.const _)).congr (by
        filter_upwards [Ioo_mem_nhdsGT hT] with t ht using hlead j X hX t ht a lam)
    have h2 := h1.logLimit_eq.trans (((hF 0 j 0).hasLogLimit hT hX (l := fun _ => a + lam)
      (.const _)).eq_C_of_tendsto (hc j X hX (a + lam)))
    rw [h2, eval_C]
  refine ⟨V₁, hV₁, hV₁o, ha₁, hs₁, B, ⟨fun i => ?_, fun a l lam X hX => ?_,
    fun i a l lam X hX => ?_, fun J a l lam η hη X hX => ?_⟩,
      fun a l lam X hX y => hB0 a l lam (hV₁ hX) y⟩
  · have h1 (j : Fin (K i)) : IsLogMonomialSum V₁ fun a l lam X =>
        (logLimit fun t => G lam i j (X, t) a).eval ((l - a : ℝ) : ℂ) := by
      refine (IsLogMonomialSum.sum fun k => ((hF i j k).isLogMonomialSum hT hV' hu (hFs i j k) hS
        hSV hV₁ hu₁).mul_monomial 0 0 k).congr fun a l lam X hX => ?_
      have h2 := HasLogLimit.sum (s := Finset.univ) fun (k : Fin (N i + 1)) _ =>
        ((hF i j k).hasLogLimit hT (hV₁ hX) (l := fun _ => a) (.const _)).const_smul
          (lam ^ (k : ℕ) : ℝ)
      rw [h2.logLimit_eq, eval_finsetSum]
      simp only [eval_mul, eval_C, pow_zero, one_mul, Complex.real_smul]
    choose ι hι p q' r' b hb he using h1
    exact ⟨q, hq, Σ j, ι j, inferInstance, fun x => w i x.1, fun x => p x.1 x.2,
      fun x => q' x.1 x.2, fun x => r' x.1 x.2, fun x => b x.1 x.2,
      fun x => ⟨(hw i x.1).1, (hw i x.1).2.1⟩, fun x => hb _ _, fun a l lam X hX y => by
        simp only [B, innerCoefficient, he _ a l lam X hX, Finset.sum_mul, Fintype.sum_sigma]⟩
  · funext y
    rw [hB0 a l lam (hV₁ hX), hB0 (a + lam) 0 0 (hV₁ hX), add_zero]
  · simp only [B, innerCoefficient, (hw i _).2.2, mul_zero, Finset.sum_const_zero]
  · have h1 (i : ℕ) (y : R3) : (fun (l : ℝ) (x : Config 1) => innerCoefficient (w i)
        (fun j p τ => Real.exp (lam * pairPhaseResidue D d p.1) • G lam i j p τ) a l (X.1, x) y) =
        fun l x => Real.exp (lam * (outerPhase D d X.1 x - pairOuterPhaseConstant D X.1)) •
          B i a l lam (X.1, x) y := by
      funext l x
      simp only [B, innerCoefficient, logLimit_const_smul (Real.exp_pos _).ne',
        pairPhaseResidue_eq_outerPhase hD, eval_mul, eval_C, Finset.smul_sum]
      simp only [Complex.real_smul, mul_assoc]
    have h2 := (heq lam).inner_equation hD hd hV hV' hs hsep hq (fun i j => (hw i j).2.1.1)
      (fun i j => ?_) (fun i j s t hs ht b ρ τ => ?_) (hV₁ hX) a l hη J
    · simpa only [← h1] using h2
    · exact (IsPairAdmissiblePolynomial.of_ratio (.of_contDiffOn hV hT (contDiffOn_const.mul
        (pairPhaseResidue_contDiffOn D d hV')).exp)).smul (.sum fun k =>
          (IsPairAdmissiblePolynomial.const_mul (hF i j k) ((lam ^ (k : ℕ) : ℝ) : ℂ)).congr
            fun a _ t _ τ => Complex.real_smul)
    · simp only [hFs i j _ s t hs ht, pairPhaseResidue, pairCrossNormalizedJoint, pairUnit_smul hs,
        pairUnit_smul ht]

/-- A single solution from a solution in the ratio whose first coefficient is not zero. -/
theorem hasSingleSolution_of_isPairSolution (hm : 1 ≤ m) (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m)
    (hs : ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ∈ V, (s • a.1, t • a.2) ∈ V)
    (hsep : ∀ a ∈ V, IsSeparated a.1) (hq : 0 < q)
    (hw : ∀ i j, Continuous (w i j) ∧ IsWeightedH2 q (w i j) ∧ w i j 0 = 0)
    (hF : ∀ i j k, IsPairAdmissiblePolynomial V (d / D) (F i j k) 0)
    (hFs : ∀ i j k, ∀ s t : ℝ, 0 < s → 0 < t → ∀ a ρ τ,
      F i j k ((s • a.1, t • a.2), ρ) τ = F i j k (a, ρ) τ)
    (heq : ∀ lam : ℝ, IsPairSolution mol D d e r V w fun i j p τ =>
      Real.exp (lam * pairPhaseResidue D d p.1) •
        ∑ k : Fin (N i + 1), (lam ^ (k : ℕ) : ℝ) • F i j k p τ)
    (hlead : ∀ j, ∀ a ∈ V, ∀ t ∈ Set.Ioo 0 (d / D), ∀ τ lam : ℝ,
      ∑ k : Fin (N 0 + 1), (lam ^ (k : ℕ) : ℝ) • F 0 j k (a, t) τ = F 0 j 0 (a, t) (τ + lam))
    (hc : ∀ j, ∀ a ∈ V, ∀ τ, Tendsto (fun t => F 0 j 0 (a, t) τ) (𝓝[>] 0) (𝓝 (c j a τ)))
    (hne : ∃ a ∈ V, ∃ τ y, ∑ j, c j a τ * w 0 j y ≠ 0) : HasSingleSolution mol e := by
  obtain ⟨a₀, ha₀, τ, y, hy⟩ := hne
  obtain ⟨V₁, h1, h2, h3, h4, B, hB, hB0⟩ :=
    exists_isInnerSeries hD hd hV hV' hs hsep hq hw hF hFs heq hlead hc ha₀
  refine hB.hasSingleSolution hm hD hd h2 h4 (fun X hX => ⟨hsep X (h1 hX), ?_, fun i h => ?_⟩)
    ⟨τ, a₀, h3, fun h => hy ?_⟩
  · refine ⟨fun i h => (hV' (h1 hX)).2.1 ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩
    ext ⟨i', j⟩
    obtain rfl : i' = i := Subsingleton.elim _ _
    exact congrArg (· j) h
  · obtain ⟨j, k, h5⟩ := (hV' (h1 hX)).2.2 i
    have h6 : D / ‖X.1‖ ≠ 0 := div_ne_zero hD.ne' (norm_ne_zero_iff.2 (hV' (h1 hX)).1)
    refine h5 (mul_left_cancel₀ h6 ?_)
    have h7 (j) : D / ‖X.1‖ * pos X.1 i j = d / ‖X.2‖ * pos X.2 0 j := congrArg (· j) h
    linear_combination pos X.2 0 k * h7 j - pos X.2 0 j * h7 k
  · simpa [hB0 _ _ _ _ h3] using congrFun h y

end InnerSeries

end MolecularGround
