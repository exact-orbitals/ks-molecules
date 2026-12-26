module
public import MolecularGround.Analysis.PairSolution
public import MolecularGround.Analysis.PairTauGrid
public import MolecularGround.Analysis.PairAdmissibleLinearMap
public import MolecularGround.Analysis.OneElectronPolynomialWeight
public import MolecularGround.Analysis.PairNormalizedAngular

/-!
# The source of a family of admissible functions

The source of order `i + 1` of any family of admissible functions is a finite sum of admissible
functions times functions of the position `y` of the electron that stays. If the family has the form
`e ^ (λ κ) • ∑ k, λ ^ k • F i j k`, then the source has the same form, with a degree in `λ` that is
larger by two.
-/

open Filter Topology MeasureTheory Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-! ### Polynomials in `λ` -/

section Polynomial

open Polynomial

/-- The values of a polynomial of degree at most `n` at the real numbers. -/
def IsRealPolynomial (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ x : ℝ, f x = P.eval (x : ℂ)

namespace IsRealPolynomial

variable {n k : ℕ} {f g : ℝ → ℂ}

lemma mul_const (hf : IsRealPolynomial n f) (c : ℂ) : IsRealPolynomial n fun x => f x * c := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨P * C c, (natDegree_mul_C_le _ _).trans hP, fun x => by simp [hf]⟩

end IsRealPolynomial

end Polynomial

/-! ### Finite sums of admissible functions times functions of `y` -/

section Span

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {T q : ℝ}
  {G : E × ℝ → ℝ → R3 → ℂ}

/-- `G` is a finite sum of admissible functions times functions of `y`, which have every
exponential weight below `q`. -/
def IsPairSpan (V : Set E) (T q : ℝ) (G : E × ℝ → ℝ → R3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → R3 → ℂ) (S : ι → E × ℝ → ℝ → ℂ),
    (∀ x, ∀ q' < q, HasWeight q' (v x)) ∧ (∀ x, IsPairAdmissiblePolynomial V T (S x) 0) ∧
    ∀ a ∈ V, ∀ t ∈ Ioo 0 T, ∀ τ y, G (a, t) τ y = ∑ x, S x (a, t) τ * v x y

lemma IsPairSpan.sum {ι : Type} [Fintype ι] {G : ι → E × ℝ → ℝ → R3 → ℂ}
    (hG : ∀ i, IsPairSpan V T q (G i)) : IsPairSpan V T q fun p τ y => ∑ i, G i p τ y := by
  choose κ hκ v S hv hS he using hG
  refine ⟨Σ i, κ i, inferInstance, fun x => v x.1 x.2, fun x => S x.1 x.2, fun x => hv _ _,
    fun x => hS _ _, fun a ha t ht τ y => ?_⟩
  simp only [he _ a ha t ht τ y, Fintype.sum_sigma]

lemma IsPairSpan.add {G' : E × ℝ → ℝ → R3 → ℂ} (hG : IsPairSpan V T q G)
    (hG' : IsPairSpan V T q G') : IsPairSpan V T q fun p τ y => G p τ y + G' p τ y := by
  simpa using IsPairSpan.sum (ι := Fin 2) (G := ![G, G']) (Fin.forall_fin_two.2 ⟨hG, hG'⟩)

lemma IsPairSpan.smul {s : E × ℝ → ℝ → ℝ} (hs : IsPairAdmissiblePolynomial V T s 0)
    (hG : IsPairSpan V T q G) : IsPairSpan V T q fun p τ y => s p τ • G p τ y := by
  obtain ⟨ι, _, v, S, hv, hS, he⟩ := hG
  refine ⟨ι, inferInstance, v, fun x p τ => s p τ • S x p τ, hv,
    fun x => zero_add (0 : ℤ) ▸ hs.smul (hS x), fun a ha t ht τ y => ?_⟩
  simp only [he a ha t ht τ y, Finset.smul_sum, smul_mul_assoc]

/-- A function of polynomial growth in `y` costs an arbitrarily small part of the weight. -/
lemma IsPairAdmissibleSplit.isPairSpan {m : ℕ} {V : Set (Config m × Config 1)}
    {f : Config 1 → (Config m × Config 1) × ℝ → ℝ → ℂ} (hf : IsPairAdmissibleSplit V T f 0)
    {w : R3 → ℂ} (hw : HasWeight q w) :
    IsPairSpan V T q fun p τ y => f (oneConfig y) p τ * w y := by
  obtain ⟨ι, _, g, F, hg, hF, he⟩ := hf
  refine ⟨ι, inferInstance, fun x y => g x (oneConfig y) * w y, F, fun x q' hq => ?_, hF,
    fun a ha t ht τ y => ?_⟩
  · obtain ⟨hc, A, p, hA⟩ := hg x
    exact HasWeight.polynomial_mul (ε := q - q') (K := A) (p := p) (by simpa using hw)
      (sub_pos.2 hq) (by simpa using (norm_nonneg _).trans (hA 0))
      (hc.comp oneConfig.continuous).aestronglyMeasurable fun y => by simpa using hA (oneConfig y)
  · simp only [he _ a ha t ht τ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

lemma HasWeight.integrable_inner {φ v : R3 → ℂ} (hφ : MemLp φ 2 volume) (hv : HasWeight 0 v) :
    Integrable fun y => inner ℂ (φ y) (v y) := by
  have h := hv.memLp le_rfl
  refine (L2.integrable_inner (𝕜 := ℂ) (hφ.toLp φ) (h.toLp _)).congr ?_
  filter_upwards [hφ.coeFn_toLp, h.coeFn_toLp] with y h1 h2
  rw [h1, h2]

lemma IsPairSpan.integrable_inner (hG : IsPairSpan V T q G) (hq : 0 < q) {φ : R3 → ℂ}
    (hφ : MemLp φ 2 volume) {a : E} (ha : a ∈ V) {t : ℝ} (ht : t ∈ Ioo 0 T) (τ : ℝ) :
    Integrable fun y => inner ℂ (φ y) (G (a, t) τ y) := by
  obtain ⟨ι, _, v, S, hv, hS, he⟩ := hG
  simp only [he a ha t ht τ, inner_sum]
  exact integrable_finsetSum _ fun x _ => (((hv x 0 hq).integrable_inner hφ).const_mul
    (S x (a, t) τ)).congr (.of_forall fun y => by simp only [RCLike.inner_apply]; ring)

/-- The projection of a finite sum is admissible. -/
lemma IsPairSpan.integral_inner (hG : IsPairSpan V T q G) (hq : 0 < q) {φ : R3 → ℂ}
    (hφ : MemLp φ 2 volume) :
    IsPairAdmissiblePolynomial V T (fun p τ => ∫ y, inner ℂ (φ y) (G p τ y)) 0 := by
  obtain ⟨ι, _, v, S, hv, hS, he⟩ := hG
  refine (IsPairAdmissiblePolynomial.sum fun x =>
    IsPairAdmissiblePolynomial.const_mul (hS x) (∫ y, inner ℂ (φ y) (v x y))).congr
      fun a ha t ht τ => ?_
  simp only [he a ha t ht τ, inner_sum]
  rw [integral_finsetSum _ fun x _ => (((hv x 0 hq).integrable_inner hφ).const_mul
    (S x (a, t) τ)).congr (.of_forall fun y => by simp only [RCLike.inner_apply]; ring)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun y => by simp only [RCLike.inner_apply]; ring)

end Span

section Source

variable {m : ℕ} {mol : Molecule} {D d q : ℝ} {C : Set (Config m)}
  {V : Set (Config m × Config 1)} {K : ℕ → ℕ} {w : ∀ i, Fin (K i) → R3 → ℂ}

lemma pos_oneConfig_eq (y : R3) : (fun _ : Fin 1 => y) = pos (oneConfig y) :=
  funext fun j => (pos_oneConfig y j).symm

lemma isPairSpan_pairInnerTag (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) {f : (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hf : IsPairAdmissiblePolynomial V (d / D) f 0) {v : R3 → ℂ} (hv : HasWeight q v) {h : ℕ}
    (hh : 2 ≤ h) (j : ℤ) :
    IsPairSpan V (d / D) q fun p τ y =>
      pairInnerTag mol D d h (fun _ : Fin 1 => y) (tagExponent mol 1 d) j f p τ * v y := by
  simp only [pos_oneConfig_eq]
  exact (hf.innerTag hD hd hV hV'
    (isConeExponent_tagExponent mol 1 d isDirectionCone_single le_rfl).smooth hh j).isPairSpan hv

lemma isPairSpan_pairOuterTag (hC : IsDirectionCone C) (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) (hVC : ∀ a ∈ V, a.1 ∈ C)
    {f : (Config m × Config 1) × ℝ → ℝ → ℂ} (hf : IsPairAdmissiblePolynomial V (d / D) f 0)
    {v : R3 → ℂ} (hv : HasWeight q v) {h : ℕ} (hh : 2 ≤ h) (j : ℤ) :
    IsPairSpan V (d / D) q fun p τ y =>
      pairOuterTag mol D d h (fun _ : Fin 1 => y) (tagExponent mol 2 D) j f p τ * v y := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, nofun⟩
  simp only [pos_oneConfig_eq]
  exact (hf.outerTag hC hD hd hV hV' hVC (isConeExponent_tagExponent mol 2 D hC
    (one_le_of_mem_pairNonparallel (hV' ha))).smooth hh j).isPairSpan hv

lemma IsPairSpan.pow_smul {T : ℝ} (hT : 0 < T) {G : (Config m × Config 1) × ℝ → ℝ → R3 → ℂ}
    (hG : IsPairSpan V T q G) (n : ℕ) :
    IsPairSpan V T q fun p τ y => (p.2 ^ n : ℝ) • G p τ y :=
  hG.smul (s := fun p _ => p.2 ^ n)
    (.of_ratio (.of_analyticAt hT fun _ _ _ _ => analyticAt_snd.pow _))

/-- The source of a family of admissible functions is a finite sum of admissible functions times
functions of `y`. -/
theorem isPairSpan_pairSource (hC : IsDirectionCone C) (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) (hVC : ∀ a ∈ V, a.1 ∈ C) {i : ℕ}
    (hw : ∀ k < i, ∀ j, HasWeight q (w k j))
    {F : ∀ i, Fin (K i) → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hF : ∀ k < i, ∀ j, IsPairAdmissiblePolynomial V (d / D) (F k j) 0) (r : ℕ) :
    IsPairSpan V (d / D) q (pairSource mol D d r w F i) := by
  unfold pairSource
  simp only [Finset.sum_range]
  exact .add (.sum fun k => .sum fun j => isPairSpan_pairInnerTag hD hd hV hV' (hF k k.2 j)
    (hw k k.2 j) (by omega) _) (.sum fun h => .pow_smul (div_pos hd hD) (.sum fun j =>
      isPairSpan_pairOuterTag hC hD hd hV hV' hVC (hF _ (by omega) j) (hw _ (by omega) j)
        (by omega) _) _)

/-- The projection of the source is admissible, and it is the sum of the projected tags. -/
theorem integral_inner_pairSource (hC : IsDirectionCone C) (hD : 0 < D) (hd : 0 < d)
    (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m) (hVC : ∀ a ∈ V, a.1 ∈ C) {i : ℕ} (hq : 0 < q)
    (hw : ∀ k < i, ∀ j, HasWeight q (w k j))
    {F : ∀ i, Fin (K i) → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hF : ∀ k < i, ∀ j, IsPairAdmissiblePolynomial V (d / D) (F k j) 0) (r : ℕ) {φ : R3 → ℂ}
    (hφ : MemLp φ 2 volume) :
    IsPairAdmissiblePolynomial V (d / D)
      (fun p τ => ∫ y, inner ℂ (φ y) (pairSource mol D d r w F i p τ y)) 0 ∧
    ∀ a ∈ V, ∀ t ∈ Ioo 0 (d / D), ∀ τ,
      ∫ y, inner ℂ (φ y) (pairSource mol D d r w F i (a, t) τ y) =
        (∑ k ∈ Finset.range i, ∑ j, ∫ y, inner ℂ (φ y)
          (pairInnerTag mol D d (i + 1 - k) (fun _ : Fin 1 => y) (tagExponent mol 1 d) (-(k : ℤ))
            (F k j) (a, t) τ * w k j y)) +
        ∑ h ∈ Finset.range i, (t ^ (h + 2) : ℝ) • ∑ j, ∫ y, inner ℂ (φ y)
          (pairOuterTag mol D d (h + 2) (fun _ : Fin 1 => y) (tagExponent mol 2 D) (-(r : ℤ))
            (F (i - 1 - h) j) (a, t) τ * w (i - 1 - h) j y) := by
  refine ⟨(isPairSpan_pairSource hC hD hd hV hV' hVC hw hF r).integral_inner hq hφ,
    fun a ha t ht τ => ?_⟩
  have h1 (k) (hk : k ∈ Finset.range i) (j) := (isPairSpan_pairInnerTag (mol := mol) hD hd hV hV'
    (hF k (Finset.mem_range.1 hk) j) (hw k (Finset.mem_range.1 hk) j) (h := i + 1 - k)
      (by have := Finset.mem_range.1 hk; omega) (-(k : ℤ))).integrable_inner hq hφ ha ht τ
  have h2 (h) (hh : h ∈ Finset.range i) (j) :=
    have h3 : i - 1 - h < i := by have := Finset.mem_range.1 hh; omega
    (isPairSpan_pairOuterTag (mol := mol) hC hD hd hV hV' hVC (hF _ h3 j) (hw _ h3 j) (h := h + 2)
      (by omega) (-(r : ℤ))).integrable_inner hq hφ ha ht τ
  simp only [pairSource, inner_add_right, inner_sum, inner_smul_right_eq_smul]
  rw [integral_add (integrable_finsetSum _ fun k hk => integrable_finsetSum _ fun j _ => h1 k hk j)
    (integrable_finsetSum _ fun h hh => (integrable_finsetSum _ fun j _ => h2 h hh j).fun_smul _),
    integral_finsetSum _ fun k hk => integrable_finsetSum _ fun j _ => h1 k hk j,
    integral_finsetSum _ fun h hh => (integrable_finsetSum _ fun j _ => h2 h hh j).fun_smul _]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => integral_finsetSum _ fun j _ => h1 k hk j
  · refine Finset.sum_congr rfl fun h hh => ?_
    rw [integral_smul, integral_finsetSum _ fun j _ => h2 h hh j]

/-! ### The form of the source in `λ` -/

end Source

end MolecularGround
