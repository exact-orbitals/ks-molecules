module
public import MolecularGround.Analysis.PairAdmissibleTags
public import MolecularGround.Analysis.PairAdmissibleLinearMap
public import MolecularGround.Analysis.OneElectronPolynomialWeight
public import MolecularGround.Analysis.PairSourceBounds

/-!
# The source of the next order is admissible

The projected source of order `i` is an integral over the position `y` of the electron that stays.
Its integrand is a finite sum of tags of the lower coordinates. A tag depends on `y` only through
one multipole, which multiplies the value. So the integral of the series of a tag is a combination
of two series, and the integral of the sum is a finite combination of admissible functions.
-/

open Filter Topology MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-! ### Integrals over the electron that stays -/

section Integral

variable {φ w : R3 → ℂ} {r : ℝ}

lemma integrable_inner_mul_of_growth (hφ : MemLp φ 2 volume) (hr : 0 < r) (hw : HasWeight r w)
    {g : Config 1 → ℂ} (hg : Continuous g ∧ ∃ (A : ℝ) (p : ℕ), ∀ y, ‖g y‖ ≤ A * (1 + ‖y‖) ^ p) :
    Integrable (fun y => inner ℂ (φ y) (g (oneConfig y) * w y)) := by
  obtain ⟨hg, A, p, hA⟩ := hg
  have h1 : HasWeight 0 (fun y => g (oneConfig y) * w y) :=
    HasWeight.polynomial_mul (ε := r) (K := A) (p := p) (by simpa using hw) hr
      (by simpa using (norm_nonneg _).trans (hA 0))
      (hg.comp oneConfig.continuous).aestronglyMeasurable fun y => by simpa using hA (oneConfig y)
  refine (L2.integrable_inner (𝕜 := ℂ) (hφ.toLp φ) ((h1.memLp le_rfl).toLp _)).congr ?_
  filter_upwards [hφ.coeFn_toLp, (h1.memLp le_rfl).coeFn_toLp] with y h2 h3
  rw [h2, h3]

lemma integral_const_mul_sum (hφ : MemLp φ 2 volume) (hr : 0 < r) (hw : HasWeight r w) {ι : Type*}
    [Fintype ι] {g : ι → Config 1 → ℂ} (hg : ∀ i, Continuous (g i) ∧ ∃ (A : ℝ) (p : ℕ),
      ∀ y, ‖g i y‖ ≤ A * (1 + ‖y‖) ^ p) (z : ι → ℂ) :
    ∫ y, inner ℂ (φ y) ((∑ i, g i (oneConfig y) * z i) * w y) =
      ∑ i, (∫ y, inner ℂ (φ y) (g i (oneConfig y) * w y)) * z i := by
  have h1 (i : ι) := (integrable_inner_mul_of_growth hφ hr hw (hg i)).mul_const (z i)
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun i _ => h1 i]
  congr 1
  funext y
  simp only [RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An integrand that depends on `y` only through the factor `M` of one number. -/
lemma integral_inner_affine (hφ : MemLp φ 2 volume) (hr : 0 < r) (hw : HasWeight r w)
    {M : Config 1 → ℂ} (hM : Continuous M ∧ ∃ (A : ℝ) (p : ℕ), ∀ y, ‖M y‖ ≤ A * (1 + ‖y‖) ^ p)
    {u : Config 1 → ℂ} {z : ℂ} (hu : ∀ y, u y = u 0 + (M y - M 0) * z) :
    Integrable (fun y => inner ℂ (φ y) (u (oneConfig y) * w y)) ∧
      ∫ y, inner ℂ (φ y) (u (oneConfig y) * w y) = u 0 * (∫ y, inner ℂ (φ y) (w y)) +
        z * ((∫ y, inner ℂ (φ y) (M (oneConfig y) * w y)) -
          M 0 * (∫ y, inner ℂ (φ y) (w y))) := by
  have h1 := integrable_inner_mul_of_growth hφ hr hw hM
  have h2 : Integrable (fun y => inner ℂ (φ y) (w y)) := by
    simpa using integrable_inner_mul_of_growth hφ hr hw (g := fun _ => 1)
      ⟨continuous_const, 1, 0, fun y => by simp⟩
  have h3 : (fun y => inner ℂ (φ y) (u (oneConfig y) * w y)) = fun y =>
      (u 0 - M 0 * z) * inner ℂ (φ y) (w y) + z * inner ℂ (φ y) (M (oneConfig y) * w y) := by
    funext y
    simp only [hu (oneConfig y), RCLike.inner_apply]
    ring
  rw [h3]
  refine ⟨(h2.const_mul _).add (h1.const_mul _), ?_⟩
  rw [integral_add (h2.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The sum over the order and the integral over `y` commute. -/
lemma hasSum_integral_inner_affine (hφ : MemLp φ 2 volume) (hr : 0 < r) (hw : HasWeight r w)
    {M : Config 1 → ℂ} (hM : Continuous M ∧ ∃ (A : ℝ) (p : ℕ), ∀ y, ‖M y‖ ≤ A * (1 + ‖y‖) ^ p)
    {u : ℕ → Config 1 → ℂ} {v : Config 1 → ℂ} {z : ℕ → ℂ} {x : ℂ}
    (hu : ∀ n y, u n y = u n 0 + (M y - M 0) * z n) (hz : HasSum z x)
    (hs : ∀ y, HasSum (u · y) (v y)) :
    HasSum (fun n => ∫ y, inner ℂ (φ y) (u n (oneConfig y) * w y))
      (∫ y, inner ℂ (φ y) (v (oneConfig y) * w y)) := by
  have h1 (y : Config 1) : v y = v 0 + (M y - M 0) * x := by
    refine (hs y).unique ?_
    simpa only [← hu] using (hs 0).add (hz.mul_left (M y - M 0))
  rw [(integral_inner_affine hφ hr hw hM h1).2]
  simp only [fun n => (integral_inner_affine hφ hr hw hM (hu n)).2]
  exact ((hs 0).mul_right _).add (hz.mul_right _)

lemma tagMultipole_growth (mol : Molecule) {k q : ℕ} {C : Set (Config k)} (hC : IsDirectionCone C)
    {X : Config k} (hX : X ∈ C) {h : ℕ} (hh : h ≠ 0) :
    Continuous (fun y : Config q => (mol.tagMultipole h X (pos y) : ℂ)) ∧
      ∃ (A : ℝ) (p : ℕ), ∀ y : Config q,
        ‖(mol.tagMultipole h X (pos y) : ℂ)‖ ≤ A * (1 + ‖y‖) ^ p := by
  obtain ⟨h1, K, -, p, h2⟩ := (IsSplit.tagMultipole (q := q) mol hC hh).fixed_polynomial_bound hX
  exact ⟨h1, K, p, h2⟩

lemma normalizedHigherTag_sub {k q : ℕ} (mol : Molecule) (h : ℕ) (y y₀ : Fin q → R3)
    (γ : Config k → ℝ) (j : ℤ) (l : ℝ) (b : ℝ → Config k → ℂ) (X : Config k) :
    normalizedHigherTag mol h y γ j l b X = normalizedHigherTag mol h y₀ γ j l b X +
      ((mol.tagMultipole (h - 1) X y : ℂ) - mol.tagMultipole (h - 1) X y₀) * b l X := by
  simp only [normalizedHigherTag, Complex.real_smul]
  ring

end Integral

/-! ### Sources that are expansions of admissible functions -/

section Source

variable {m : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}

/-- The series with the terms `s n`, at the inner log, the outer log and the angles, is the
expansion of an admissible function. -/
def HasAdmissibleSum (V : Set (Config m × Config 1)) (D d : ℝ)
    (s : ℕ → ℝ → ℝ → Config m × Config 1 → ℂ) : Prop :=
  ∃ G, IsPairAdmissiblePolynomial V (d / D) G 0 ∧ ∀ a ∈ V, ∀ᶠ t in 𝓝[>] 0, ∀ τ,
    HasSum (fun n => (t ^ n : ℝ) •
        s n (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) a)
      (Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) • G (a, t) τ)

namespace HasAdmissibleSum

variable {s s' : ℕ → ℝ → ℝ → Config m × Config 1 → ℂ}

lemma sum {ι : Type*} [Fintype ι] {s : ι → ℕ → ℝ → ℝ → Config m × Config 1 → ℂ}
    (hs : ∀ i, HasAdmissibleSum V D d (s i)) :
    HasAdmissibleSum V D d fun n l₀ l a => ∑ i, s i n l₀ l a := by
  choose G hG hs using hs
  refine ⟨fun p τ => ∑ i, G i p τ, .sum hG, fun a ha => ?_⟩
  filter_upwards [eventually_all.2 fun i => hs i a ha] with t ht τ
  simpa only [Finset.smul_sum] using hasSum_sum fun i _ => ht i τ

lemma add (hs : HasAdmissibleSum V D d s) (hs' : HasAdmissibleSum V D d s') :
    HasAdmissibleSum V D d fun n l₀ l a => s n l₀ l a + s' n l₀ l a := by
  simpa using sum (s := ![s, s']) (Fin.forall_fin_two.2 ⟨hs, hs'⟩)

lemma neg (hs : HasAdmissibleSum V D d s) : HasAdmissibleSum V D d fun n l₀ l a => -s n l₀ l a := by
  obtain ⟨G, hG, hs⟩ := hs
  refine ⟨fun p τ => -1 * G p τ, hG.const_mul _, fun a ha => ?_⟩
  filter_upwards [hs a ha] with t ht τ
  simpa only [smul_neg, neg_one_mul] using (ht τ).neg

/-- A shift of the order by `p` is the factor `t ^ p`. -/
lemma shift (hT : 0 < d / D) (hs : HasAdmissibleSum V D d s) (p : ℕ) :
    HasAdmissibleSum V D d fun n l₀ l a => if p ≤ n then s (n - p) l₀ l a else 0 := by
  obtain ⟨G, hG, hs⟩ := hs
  refine ⟨fun q τ => q.2 ^ p • G q τ, zero_add (0 : ℤ) ▸ (IsPairAdmissiblePolynomial.of_ratio
    (.of_analyticAt hT fun a _ t _ => analyticAt_snd.pow p)).smul hG, fun a ha => ?_⟩
  filter_upwards [hs a ha] with t ht τ
  rw [smul_comm]
  refine ((add_left_injective p).hasSum_iff fun n hn => ?_).1 ?_
  · rw [ite_eq_right fun h => hn ⟨n - p, Nat.sub_add_cancel h⟩, smul_zero]
  · refine (congrArg (HasSum · _) (funext fun n => ?_)).mpr ((ht τ).const_smul (t ^ p))
    simp only [Function.comp_apply, Nat.le_add_left, ite_true, Nat.add_sub_cancel, smul_smul,
      pow_add, mul_comm]

/-- The polynomials of a source are an expansion of the admissible function. -/
lemma exists_hasPairExpansion (hs : HasAdmissibleSum V D d s) :
    ∃ G, IsPairAdmissiblePolynomial V (d / D) G 0 ∧
      ∀ g : ℕ → Config m × Config 1 → PairLogPolynomial,
        (∃ K : ℕ, ∀ n, ∀ a ∈ V, (g n a).totalDegree ≤ K) →
        (∀ a ∈ V, PairGeometric fun n => g n a) →
        (∀ n l₀ l, ∀ a ∈ V, pairLogEval l₀ l (g n a) = s n l₀ l a) →
        HasPairExpansion V D d G g := by
  obtain ⟨G, hG, hs⟩ := hs
  refine ⟨G, hG, fun g hK hg h => ⟨hK, fun a ha => ⟨hg a ha, ?_⟩⟩⟩
  obtain ⟨R, hR, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs a ha)
  refine ⟨R, hR, fun t ht htR τ => ?_⟩
  rw [← (h1 ⟨ht, htR⟩ τ).tsum_eq, pairCharacteristicSum]
  refine tsum_congr fun n => ?_
  rw [pairCharacteristicTerm, h n _ _ a ha, Complex.real_smul, Complex.ofReal_pow]

end HasAdmissibleSum

/-- The series of the value converges for small ratios. -/
lemma HasPairExpansion.eventually_hasSum {f : (Config m × Config 1) × ℝ → ℝ → ℂ}
    {c : ℕ → Config m × Config 1 → PairLogPolynomial} (hc : HasPairExpansion V D d f c)
    {a : Config m × Config 1} (ha : a ∈ V) : ∀ᶠ t in 𝓝[>] 0, ∀ τ,
      HasSum (fun n => (t ^ n : ℝ) • pairLogEval (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) (c n a))
        (Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) • f (a, t) τ) := by
  obtain ⟨⟨K, hK⟩, hc⟩ := hc
  obtain ⟨⟨A, hA, B, hB, hg⟩, R, hR, h1⟩ := hc a ha
  filter_upwards [Ioo_mem_nhdsGT hR, Ioo_mem_nhdsGT (inv_pos.2 hB)] with t ht ht' τ
  rw [h1 t ht.1 ht.2 τ]
  refine (congrArg (HasSum · _) (funext fun n => ?_)).mpr (pairCharacteristicTerm_summable D d τ _
    (hK · a ha) hA.le hB ht.1 ((lt_inv_mul_iff₀ hB).1 (by simpa using ht'.2)) hg).hasSum
  rw [pairCharacteristicTerm, Complex.real_smul, Complex.ofReal_pow]

lemma pairPhaseResidue_unit {a : Config m × Config 1} (ha : a ∈ pairNonparallel m) :
    pairPhaseResidue D d (pairUnit a.1, pairUnit a.2) = pairPhaseResidue D d a := by
  simp only [pairPhaseResidue, pairCrossNormalizedJoint, pairUnit_eq_self _ (pairUnit_norm _ ha.1),
    pairUnit_eq_self _ (pairUnit_norm _ ha.2.1)]

lemma pairUnit_mem_pairNonparallel {a : Config m × Config 1} (ha : a ∈ pairNonparallel m) :
    (pairUnit a.1, pairUnit a.2) ∈ pairNonparallel m := by
  have h1 := inv_ne_zero (norm_ne_zero_iff.2 ha.1)
  have h2 := inv_ne_zero (norm_ne_zero_iff.2 ha.2.1)
  refine ⟨smul_ne_zero h1 ha.1, smul_ne_zero h2 ha.2.1, fun ν => ?_⟩
  obtain ⟨j, k, h⟩ := ha.2.2 ν
  refine ⟨j, k, fun h3 => h ?_⟩
  have h4 : (‖a.1‖⁻¹ * ‖a.2‖⁻¹) * (pos a.1 ν j * pos a.2 0 k - pos a.1 ν k * pos a.2 0 j) = 0 := by
    rw [← h3]
    simp only [pairUnit, pos_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h1 h2)

/-- The projection of the tags of an expansion, at unit vectors. The tag depends on `y` through the
multipole `M`. -/
lemma HasAdmissibleSum.of_split (hT : 0 < d / D) {φ w : R3 → ℂ} {r : ℝ}
    (hφ : MemLp φ 2 volume) (hr : 0 < r) (hw : HasWeight r w) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m)
    (hu : ∀ a ∈ V, (pairUnit a.1, pairUnit a.2) ∈ V)
    {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {c : ℕ → Config m × Config 1 → PairLogPolynomial}
    (hc : HasPairExpansion V D d f c) {S : Config 1 → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hS : IsPairAdmissibleSplit V (d / D) S 0) {M : Config m × Config 1 → Config 1 → ℂ}
    (hM : ∀ a ∈ V, Continuous (M a) ∧ ∃ (A : ℝ) (p : ℕ), ∀ y, ‖M a y‖ ≤ A * (1 + ‖y‖) ^ p)
    {U : ℕ → ℝ → ℝ → Config m × Config 1 → Config 1 → ℂ}
    (hU : ∀ n l₀ l a y, U n l₀ l a y = U n l₀ l a 0 + (M a y - M a 0) * pairLogEval l₀ l (c n a))
    (hs : ∀ a ∈ V, ‖a.1‖ = 1 → ‖a.2‖ = 1 → ∃ R > 0, ∀ t, 0 < t → t < R → ∀ τ y,
      HasSum (fun n => (t ^ n : ℝ) • U n (pairCharacteristicInnerLog D d τ t)
          (pairCharacteristicOuterLog D d τ t) a y)
        (Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) • S y (a, t) τ)) :
    HasAdmissibleSum V D d fun n l₀ l a =>
      ∫ y, inner ℂ (φ y) (U n l₀ l (pairUnit a.1, pairUnit a.2) (oneConfig y) * w y) := by
  obtain ⟨ι, _, g, F, hg, hF, he⟩ := hS
  refine ⟨fun p τ => ∑ i, (∫ y, inner ℂ (φ y) (g i (oneConfig y) * w y)) *
    F i ((pairUnit p.1.1, pairUnit p.1.2), p.2) τ,
    .sum fun i => ((hF i).comp_unit hV hV' hu).const_mul _, fun a ha => ?_⟩
  have hb := hu a ha
  obtain ⟨R, hR, h1⟩ := hs _ hb (pairUnit_norm _ (hV' ha).1) (pairUnit_norm _ (hV' ha).2.1)
  filter_upwards [Ioo_mem_nhdsGT hR, Ioo_mem_nhdsGT hT, hc.eventually_hasSum hb]
    with t ht ht' h2 τ
  have h3 := hasSum_integral_inner_affine hφ hr hw (hM _ hb) (fun n y => by
    rw [hU n _ _ _ y, smul_add, mul_smul_comm]) (h2 τ) (h1 t ht.1 ht.2 τ)
  rw [pairPhaseResidue_unit (hV' ha)] at h3
  convert h3 using 1
  · funext n
    rw [← integral_smul]
    congr 1
    funext y
    simp only [RCLike.inner_apply, Complex.real_smul]
    ring
  · rw [← integral_const_mul_sum hφ hr hw hg]
    rw [← integral_smul]
    congr 1
    funext y
    simp only [he _ _ hb t ht', RCLike.inner_apply, Complex.real_smul]
    ring

end Source

namespace PairConeInitial

variable {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- If the coordinates of all lower orders are expansions of admissible functions, the projected
source of order `i` is the expansion of an admissible function. -/
theorem SecondExpansion.exists_admissible_source (E : SecondExpansion B W slow)
    (hD : 0 < D) (hC : IsDirectionCone C) (hm : 1 ≤ m) (i : ℕ)
    (K : ℕ → ℕ) (w : ∀ k, Fin (K k) → R3 → ℂ)
    (hcoord : ∀ k n l₀ l X U, U ∈ ({0}ᶜ : Set (Config 1)) →
      (E.doubleCoeff k n l₀ l X U ∘ oneConfig) =ᵐ[volume]
        fun y => ∑ a, pairLogEval l₀ l (E.shiftedLogPoly (w k a) k n X U) • w k a y)
    {t : ℝ} (ht : 0 < t) (hw : ∀ k a, HasWeight t (w k a))
    {φ : R3 → ℂ} (hφ : MemLp φ 2 volume)
    (F : ∀ k, Fin (K k) → (Config m × Config 1) × ℝ → ℝ → ℂ)
    (hF : ∀ k < i, ∀ a, IsPairAdmissiblePolynomial
      ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate / D) (F k a) 0)
    (hFc : ∀ k < i, ∀ a, HasPairExpansion ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) D slow.rate (F k a)
      (fun n x => E.shiftedLogPoly (w k a) k n x.1 x.2)) :
    ∃ G, IsPairAdmissiblePolynomial ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) (slow.rate / D) G 0 ∧
      ∀ g : ℕ → Config m × Config 1 → PairLogPolynomial,
        PairFamilyGrowth (C ×ˢ {0}ᶜ) g →
        (∀ n l₀ l, ∀ a ∈ C ×ˢ ({0}ᶜ : Set (Config 1)), pairLogEval l₀ l (g n a) =
          -(∫ y, inner ℂ (φ y)
            (E.shiftedLower i n l₀ l (pairUnit a.1) (pairUnit a.2) (oneConfig y)))) →
        HasPairExpansion ((C ×ˢ {0}ᶜ) ∩ pairNonparallel m) D slow.rate G g := by
  have hd := slow.rate_pos
  have hT := div_pos hd hD
  set V : Set (Config m × Config 1) := (C ×ˢ {0}ᶜ) ∩ pairNonparallel m with hVdef
  have hV : IsOpen V :=
    (hC.isOpen.prod isOpen_compl_singleton).inter (pairNonparallel_open m)
  have hV' : V ⊆ pairNonparallel m := Set.inter_subset_right
  have hu : ∀ a ∈ V, (pairUnit a.1, pairUnit a.2) ∈ V := fun a ha =>
    have h := pairUnit_mem_pairNonparallel (hV' ha)
    ⟨⟨hC.smul_mem _ (inv_pos.2 (norm_pos_iff.2 (hV' ha).1)) _ ha.1.1, h.2.1⟩, h⟩
  have hγ₁ := (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single le_rfl).smooth
  have hγ₂ := (isConeExponent_tagExponent mol 2 D hC hm).smooth
  -- the tags of the inner variable
  have h1 (k : Fin i) (a : Fin (K k)) := HasAdmissibleSum.of_split hT hφ ht (hw k a) hV hV' hu
    (hFc k k.2 a) ((hF k k.2 a).innerTag (q := 1) hD hd hV hV' hγ₁
      (show 2 ≤ i + 1 - (k : ℕ) by omega) (-(k : ℤ)))
    (M := fun x y => (mol.tagMultipole (i + 1 - k - 1) x.2 (pos y) : ℂ))
    (fun x hx => tagMultipole_growth mol isDirectionCone_single hx.1.2 (by omega))
    (fun n l₀ l x y => normalizedHigherTag_sub mol _ (pos y) (pos 0) _ (n + -(k : ℤ)) l₀
      (fun r Y => pairLogEval r l (E.shiftedLogPoly (w k a) k n x.1 Y)) x.2)
    (fun x hx _ hx' => by
      obtain ⟨R, hR, h⟩ := (hFc k k.2 a).innerTag (q := 1) (mol := mol) hD hd hV hV' hγ₁
        (show 2 ≤ i + 1 - (k : ℕ) by omega) (-(k : ℤ)) (hF k k.2 a) hx hx'
      exact ⟨R, hR, fun t ht htR τ y => h t ht htR τ (pos y)⟩)
  -- the tags of the outer variable
  have h2 (a : Fin i) (b : Fin (K (i - 1 - a))) := HasAdmissibleSum.of_split hT hφ ht
    (hw (i - 1 - a) b) hV hV' hu (hFc (i - 1 - a) (by omega) b)
    ((hF (i - 1 - a) (by omega) b).outerTag (q := 1) hC hD hd hV hV' (fun x hx => hx.1.1) hγ₂
      (show 2 ≤ (a : ℕ) + 2 by omega) (-(slow.index : ℤ)))
    (M := fun x y => (mol.tagMultipole (a + 2 - 1) x.1 (pos y) : ℂ))
    (fun x hx => tagMultipole_growth mol hC hx.1.1 (by omega))
    (fun n l₀ l x y => normalizedHigherTag_sub mol _ (pos y) (pos 0) _ (-(slow.index : ℤ) - n) l
      (fun r Y => pairLogEval l₀ r (E.shiftedLogPoly (w (i - 1 - a) b) (i - 1 - a) n Y x.2)) x.1)
    (fun x hx hx' _ => by
      obtain ⟨R, hR, h⟩ := (hFc (i - 1 - a) (by omega) b).outerTag (q := 1) (mol := mol) hC hD hd
        hV hV' (fun x hx => hx.1.1) hγ₂ (show 2 ≤ (a : ℕ) + 2 by omega) (-(slow.index : ℤ))
        (hF (i - 1 - a) (by omega) b) hx hx'
      exact ⟨R, hR, fun t ht htR τ y => h t ht htR τ (pos y)⟩)
  obtain ⟨G, hG, h⟩ := ((HasAdmissibleSum.sum fun k : Fin i => .sum (h1 k)).add
    (.sum fun a : Fin i => (HasAdmissibleSum.sum (h2 a)).shift hT (a + 2))).neg
      |>.exists_hasPairExpansion
  refine ⟨G, hG, fun g ⟨J, _, hJ, hg⟩ he => h g ⟨J, fun n a ha => hJ n a ha.1⟩
    (fun a ha => hg a ha.1 []) fun n l₀ l a ha => ?_⟩
  rw [he n l₀ l a ha.1]
  congr 1
  have h3 := hu a ha
  -- each term is integrable
  have h4 {k : ℕ} {C' : Set (Config k)} (hC' : IsDirectionCone C') {X : Config k} (hX : X ∈ C')
      {h : ℕ} (hh : 2 ≤ h) (γ : Config k → ℝ) (j : ℤ) (l : ℝ) (b : ℝ → Config k → ℂ) {J : ℕ}
      (e : Fin (K J)) : Integrable (fun y : R3 => inner ℂ (φ y)
        (normalizedHigherTag mol h (pos (oneConfig y)) γ j l b X * w J e y)) :=
    (integral_inner_affine hφ ht (hw J e) (tagMultipole_growth mol hC' hX (by omega))
      (u := fun y => normalizedHigherTag mol h (pos y) γ j l b X)
      fun y => normalizedHigherTag_sub mol h (pos y) (pos 0) γ j l b X).1
  have h5 (k : Fin i) (e : Fin (K k)) := h4 isDirectionCone_single h3.1.2
    (show 2 ≤ i + 1 - (k : ℕ) by omega) (tagExponent mol 1 slow.rate) ((n : ℤ) - (k : ℤ)) l₀
    (fun z Y => pairLogEval z l (E.shiftedLogPoly (w k e) k n (pairUnit a.1) Y)) e
  have h6 (k : Fin i) (e : Fin (K (i - 1 - k))) := h4 hC h3.1.1
    (show 2 ≤ (k : ℕ) + 2 by omega) (tagExponent mol 2 D)
    (-((slow.index + n - (k + 2) : ℕ) : ℤ)) l
    (fun z Y => pairLogEval l₀ z (E.shiftedLogPoly (w (i - 1 - k) e) (i - 1 - k) (n - (k + 2)) Y
      (pairUnit a.2))) e
  have h7 (k : Fin i) : Integrable (fun y : R3 => if (k : ℕ) + 2 ≤ n then ∑ e, inner ℂ (φ y)
      (normalizedHigherTag mol (k + 2) (pos (oneConfig y)) (tagExponent mol 2 D)
        (-((slow.index + n - (k + 2) : ℕ) : ℤ)) l
        (fun z Y => pairLogEval l₀ z (E.shiftedLogPoly (w (i - 1 - k) e) (i - 1 - k)
          (n - (k + 2)) Y (pairUnit a.2))) (pairUnit a.1) * w (i - 1 - k) e y) else 0) := by
    split_ifs
    · exact integrable_finsetSum _ fun e _ => h6 k e
    · exact integrable_zero _ _ _
  rw [integral_congr_ae ((E.shiftedLower_coordinates hC hm K w hcoord i n l₀ l h3.1.1 h3.1.2
    (pairUnit_norm _ (hV' ha).1) (pairUnit_norm _ (hV' ha).2.1)).mono fun y hy =>
      congrArg (inner ℂ (φ y)) hy)]
  simp only [Finset.sum_range, inner_add_right, inner_sum, apply_ite (inner ℂ (φ _)),
    inner_zero_right]
  rw [integral_add (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun e _ => h5 k e)
    (integrable_finsetSum _ fun k _ => h7 k), integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun e _ => h5 k e, integral_finsetSum _ fun k _ => h7 k]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun e _ => h5 k e]
    rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [integral_finsetSum _ fun e _ => h6 k e]
      have h8 : -((slow.index + n - (k + 2) : ℕ) : ℤ) = -(slow.index : ℤ) - (n - (k + 2) : ℕ) := by
        omega
      simp only [h8]
    · exact integral_zero _ _

end PairConeInitial
end MolecularGround
