module

public import MolecularGround.Analysis.DifferenceQuotients
public import MolecularGround.Analysis.StateSpace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Functions that vanish on a periodic set of small cubes

There are finitely many functions `χ` of one variable, periodic with a small period, with holes at
different places (`exists_smallCubes`). A function in `H¹` that vanishes where `χ(x_p) = 0` for all
coordinates `p` is small compared to its gradient. In return, every configuration has a neighborhood
in which `χ(x_p) = 1` for all `p` and one of these functions, and a partition of the identity
belongs to these neighborhoods.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Translations -/

section Translations

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}

/-- **A translation changes a function in `H¹` little.** -/
lemma HasH1Gradient.integral_sq_translate_sub_le (h : HasH1Gradient f g) (τ : EuclideanSpace ℝ ι) :
    MemLp (fun x => f (x + τ)) 2 volume ∧
    ∫ x, ‖f (x + τ) - f x‖ ^ 2 ≤ Fintype.card ι * ∑ i, τ i ^ 2 * ∫ x, ‖g i x‖ ^ 2 := by
  have h0 := memLp_translate h.memLp τ
  refine ⟨h0, ?_⟩
  obtain ⟨u, hu, h1, h2, -⟩ := h.exists_smoothing
  have h3 : L2Limit Set.univ (fun k x => u k (x + τ)) fun x => f (x + τ) :=
    .of_integral_sq_sub (fun k => memLp_translate (h1.memLp k) _) h0
      (h1.tendsto_integral_sq_sub.congr fun k =>
        (integral_add_right_eq_self (fun x => ‖u k x - f x‖ ^ 2) τ).symm)
  have h4 := (h3.add (h1.mono_univ.const_smul (-1))).tendsto_integral_sq
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h4
  refine le_of_tendsto_of_tendsto' h4 ((tendsto_finsetSum Finset.univ fun i _ =>
    (h2 i).tendsto_integral_sq.const_mul (τ i ^ 2)).const_mul (Fintype.card ι : ℝ)) fun k => ?_
  set ζ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator 1 with hζ
  have hζi : Integrable ζ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hJ : Measurable fun s : ℝ => s • τ := by fun_prop
  have h6 : ∫ s, |ζ s| = 1 := by
    have h7 : ∀ s, |ζ s| = ζ s := fun s =>
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) s)
    simp only [h7]
    rw [hζ, integral_indicator_one measurableSet_Icc]
    simp
  -- The difference is an average of derivatives.
  have h7 : ∀ x, Integrable (fun s : ℝ => ζ s • fderiv ℝ (u k) (x + s • τ) τ) ∧
      u k (x + τ) - u k x = ∫ s, ζ s • fderiv ℝ (u k) (x + s • τ) τ := by
    intro x
    have hc : Continuous fun s : ℝ => fderiv ℝ (u k) (x + s • τ) τ := by
      have := (hu k).continuous_fderiv (by simp)
      fun_prop
    have h8 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => u k (x + s • τ))
        (fderiv ℝ (u k) (x + s • τ) τ) s := fun s _ => by
      have h9 : HasDerivAt (fun s : ℝ => x + s • τ) τ s := by
        simpa using ((hasDerivAt_id s).smul_const τ).const_add x
      exact ((hu k).differentiable (by simp) (x + s • τ)).hasFDerivAt.comp_hasDerivAt s h9
    have h10 := intervalIntegral.integral_eq_sub_of_hasDerivAt h8 (hc.intervalIntegrable 0 1)
    have h11 : (fun s : ℝ => ζ s • fderiv ℝ (u k) (x + s • τ) τ) =
        (Set.Icc (0 : ℝ) 1).indicator fun s => fderiv ℝ (u k) (x + s • τ) τ := by
      ext1 s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · simp only [hζ, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
      · simp only [hζ, Set.indicator_of_notMem hs, zero_smul]
    rw [h11]
    refine ⟨(integrable_indicator_iff measurableSet_Icc).2 hc.continuousOn.integrableOn_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, h10]
    simp
  have h8 : ∀ i, MemLp (translationAverage ζ (fun s : ℝ => s • τ) (partialDeriv i (u k))) 2 volume ∧
      ∫ x, ‖translationAverage ζ (fun s : ℝ => s • τ) (partialDeriv i (u k)) x‖ ^ 2 ≤
        ∫ x, ‖partialDeriv i (u k) x‖ ^ 2 := fun i => by
    have := memLp_translationAverage hJ hζi ((h2 i).memLp k)
    rwa [h6, one_pow, one_mul] at this
  have h9 : ∀ x, u k (x + τ) - u k x = ∑ i, τ i •
      translationAverage ζ (fun s : ℝ => s • τ) (partialDeriv i (u k)) x := by
    intro x
    have hc : ∀ i, Integrable fun s : ℝ => ζ s • partialDeriv i (u k) (x + s • τ) := fun i => by
      have h10 : (fun s : ℝ => ζ s • partialDeriv i (u k) (x + s • τ)) =
          (Set.Icc (0 : ℝ) 1).indicator fun s => partialDeriv i (u k) (x + s • τ) := by
        ext1 s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
        · simp only [hζ, Set.indicator_of_mem hs, Pi.one_apply, one_smul]
        · simp only [hζ, Set.indicator_of_notMem hs, zero_smul]
      rw [h10]
      have := (contDiff_partialDeriv (hu k) i).continuous
      exact (integrable_indicator_iff measurableSet_Icc).2
        (by fun_prop : Continuous fun s : ℝ =>
          partialDeriv i (u k) (x + s • τ)).continuousOn.integrableOn_Icc
    simp only [(h7 x).2, translationAverage, ← integral_smul]
    refine Eq.trans ?_ (integral_finsetSum Finset.univ fun i _ => (hc i).smul (τ i))
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [fderiv_apply_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [h9]
  refine (integral_sq_norm_sum_le fun i => (h8 i).1.const_smul (τ i)).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  simp only [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h8 i).2 (sq_nonneg _)

/-- **A function that vanishes near every point is small.** If one of finitely many small
translations takes every point to a set on which `f` is zero, then the gradient controls `f`. -/
lemma HasH1Gradient.integral_sq_le_of_translates (h : HasH1Gradient f g)
    {S : Set (EuclideanSpace ℝ ι)} (hS : ∀ᵐ x, x ∈ S → f x = 0) {T : Type*} [Fintype T]
    {τ : T → EuclideanSpace ℝ ι} {t : ℝ} (hτ : ∀ k i, |τ k i| ≤ t) (hT : ∀ x, ∃ k, x + τ k ∈ S) :
    ∫ x, ‖f x‖ ^ 2 ≤ Fintype.card T * (Fintype.card ι * t ^ 2) * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
  have h1 := fun k => h.integral_sq_translate_sub_le (τ k)
  have i1 : ∀ k, Integrable fun x => ‖f (x + τ k) - f x‖ ^ 2 := fun k =>
    ((h1 k).1.sub h.memLp).integrable_norm_pow two_ne_zero
  have h2 : ∀ᵐ x, ∀ k, x + τ k ∈ S → f (x + τ k) = 0 := ae_all_iff.2 fun k =>
    (measurePreserving_add_right volume (τ k)).quasiMeasurePreserving.ae hS
  calc ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, ∑ k, ‖f (x + τ k) - f x‖ ^ 2 := by
        refine integral_mono_ae (h.memLp.integrable_norm_pow two_ne_zero)
          (integrable_finsetSum _ fun k _ => i1 k) ?_
        filter_upwards [h2] with x hx
        obtain ⟨k, hk⟩ := hT x
        have h3 : ‖f (x + τ k) - f x‖ ^ 2 = ‖f x‖ ^ 2 := by rw [hx k hk, zero_sub, norm_neg]
        rw [← h3]
        exact Finset.single_le_sum (f := fun k => ‖f (x + τ k) - f x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    _ = ∑ k, ∫ x, ‖f (x + τ k) - f x‖ ^ 2 := integral_finsetSum _ fun k _ => i1 k
    _ ≤ ∑ _k : T, Fintype.card ι * t ^ 2 * ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => (h1 k).2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (τ k i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hτ k i) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Translations

/-! ## Products of bounded smooth functions -/

section Bounded

variable {a b : EuclideanSpace ℝ ι → ℝ}

lemma isBoundedSmooth_const (c : ℝ) : IsBoundedSmooth fun _ : EuclideanSpace ℝ ι => c :=
  ⟨contDiff_const, ⟨|c|, fun _ => le_rfl⟩, ⟨0, fun q x => by simp [partialDeriv]⟩⟩

lemma IsBoundedSmooth.mul (ha : IsBoundedSmooth a) (hb : IsBoundedSmooth b) :
    IsBoundedSmooth fun x => a x * b x := by
  obtain ⟨A, hA⟩ := ha.bounded
  obtain ⟨A', hA'⟩ := ha.bounded_deriv
  obtain ⟨B, hB⟩ := hb.bounded
  obtain ⟨B', hB'⟩ := hb.bounded_deriv
  refine ⟨ha.smooth.mul hb.smooth, ⟨|A| * |B|, fun x => ?_⟩,
    ⟨|A| * |B'| + |A'| * |B|, fun q x => ?_⟩⟩
  · rw [abs_mul]
    exact mul_le_mul ((hA x).trans (le_abs_self _)) ((hB x).trans (le_abs_self _)) (abs_nonneg _)
      (abs_nonneg _)
  · rw [partialDeriv_mul (ha.smooth.differentiable (by simp) x)
      (hb.smooth.differentiable (by simp) x)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ((hA x).trans (le_abs_self _)) ((hB' q x).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)) (mul_le_mul ((hA' q x).trans (le_abs_self _))
      ((hB x).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))

lemma IsBoundedSmooth.prod {κ : Type*} {a : κ → EuclideanSpace ℝ ι → ℝ} (s : Finset κ)
    (ha : ∀ k ∈ s, IsBoundedSmooth (a k)) : IsBoundedSmooth fun x => ∏ k ∈ s, a k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedSmooth_const 1
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (ha k (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma IsBoundedSmooth.one_sub (ha : IsBoundedSmooth a) : IsBoundedSmooth fun x => 1 - a x := by
  obtain ⟨A, hA⟩ := ha.bounded
  obtain ⟨A', hA'⟩ := ha.bounded_deriv
  refine ⟨contDiff_const.sub ha.smooth, ⟨1 + A, fun x => ?_⟩, ⟨A', fun q x => ?_⟩⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith [hA x]
  · rw [partialDeriv, fderiv_const_sub]
    simpa [partialDeriv] using hA' q x

/-- A smooth function of one coordinate. -/
lemma partialDeriv_coordinate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p q : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv q (fun x => f (x p)) x = if q = p then deriv f (x p) else 0 := by
  have h1 := ((hf.differentiable (by simp)) (x p)).hasDerivAt.comp_hasFDerivAt x
    (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
  have h2 : partialDeriv q (fun x => f (x p)) x = _ :=
    congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ => L (EuclideanSpace.single q 1)) h1.fderiv
  rw [h2]
  by_cases h : q = p
  · subst h; simp
  · simp [h, Ne.symm h]

lemma isBoundedSmooth_coordinate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A A' : ℝ}
    (hA : ∀ s, |f s| ≤ A) (hA' : ∀ s, |deriv f s| ≤ A') (p : ι) :
    IsBoundedSmooth fun x : EuclideanSpace ℝ ι => f (x p) := by
  refine ⟨hf.comp (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff,
    ⟨A, fun x => hA _⟩, ⟨A', fun q x => ?_⟩⟩
  rw [partialDeriv_coordinate hf]
  split_ifs
  · exact hA' _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hA' 0)

end Bounded

/-! ## Periodic functions with holes -/

section Holes

/-- The point of the unit circle with the angle `2πs`. -/
private def turn (s : ℝ) : ℂ := Complex.exp (Complex.I * (2 * Real.pi * s : ℝ))

private lemma contDiff_turn : ContDiff ℝ ∞ turn :=
  Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)))

private lemma turn_add_int (s : ℝ) (k : ℤ) : turn (s + k) = turn s := by
  unfold turn
  rw [show Complex.I * ((2 * Real.pi * (s + k) : ℝ) : ℂ) =
    Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_periodic.int_mul k _

private lemma norm_turn_sub_le (s t : ℝ) : ‖turn s - turn t‖ ≤ 2 * Real.pi * |s - t| := by
  have h1 : turn s - turn t =
      turn t * (Complex.exp (Complex.I * (2 * Real.pi * (s - t) : ℝ)) - 1) := by
    rw [turn, turn, mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  have h2 : ‖turn t‖ = 1 := by
    rw [turn, mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, norm_mul, h2, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

private lemma turn_injective : Function.Injective fun m : ℕ => turn (1 / (m + 2)) := by
  intro m k h
  have h0 : ∀ m : ℕ, (Complex.I * ((2 * Real.pi * (1 / (m + 2)) : ℝ) : ℂ)).im =
      2 * Real.pi / (m + 2) := fun m => by
    rw [Complex.I_mul_im, Complex.ofReal_re]
    ring
  have h1 : ∀ m : ℕ, -Real.pi < 2 * Real.pi / ((m : ℝ) + 2) ∧
      2 * Real.pi / ((m : ℝ) + 2) ≤ Real.pi :=
    fun m => by
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      refine ⟨(neg_neg_of_pos Real.pi_pos).trans (div_pos Real.two_pi_pos hm), ?_⟩
      rw [div_le_iff₀ hm]
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  have h2 := congrArg Complex.im (Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [h0]; exact (h1 m).1)
    (by rw [h0]; exact (h1 m).2) (by rw [h0]; exact (h1 k).1) (by rw [h0]; exact (h1 k).2) h)
  rw [h0, h0, div_eq_div_iff (by positivity) (by positivity)] at h2
  have h3 := mul_left_cancel₀ Real.two_pi_pos.ne' h2
  exact_mod_cast (add_right_cancel h3).symm

/-- A smooth function on the circle, as a function of the angle divided by the period `ℓ`. -/
private lemma bounded_turn {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (fun s => f (turn (s / ℓ))) ∧
      ∃ L, ∀ s, |f (turn (s / ℓ))| ≤ L ∧ |deriv (fun s => f (turn (s / ℓ))) s| ≤ L ∧
        |deriv (deriv fun s => f (turn (s / ℓ))) s| ≤ L := by
  have h1 : ContDiff ℝ ∞ fun s => f (turn (s / ℓ)) :=
    hf.comp (contDiff_turn.comp (contDiff_id.div_const ℓ))
  have hp : Function.Periodic (fun s => f (turn (s / ℓ))) ℓ := fun s => by
    have := turn_add_int (s / ℓ) 1
    simp only [add_div, div_self hℓ.ne']
    rw [Int.cast_one] at this
    rw [this]
  have hd : ∀ {g : ℝ → ℝ}, Function.Periodic g ℓ → Function.Periodic (deriv g) ℓ := fun hg s => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g s) (funext hg)
  have hb : ∀ {g : ℝ → ℝ}, Continuous g → Function.Periodic g ℓ → ∃ L, ∀ s, |g s| ≤ L :=
    fun hg hgp => by
      obtain ⟨L, hL⟩ := (hgp.isBounded_of_continuous hℓ.ne' hg).exists_norm_le
      exact ⟨L, fun s => hL _ ⟨s, rfl⟩⟩
  have h2 : ContDiff ℝ ∞ (deriv fun s => f (turn (s / ℓ))) := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨A, hA⟩ := hb h1.continuous hp
  obtain ⟨B, hB⟩ := hb h2.continuous (hd hp)
  obtain ⟨C, hC⟩ := hb (contDiff_infty_iff_deriv.1 h2).2.continuous (hd (hd hp))
  exact ⟨h1, max A (max B C), fun s => ⟨(hA s).trans (le_max_left _ _),
    (hB s).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC s).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Steps of the length `1 / K` reach every angle up to `1 / K`. -/
private lemma exists_turn_near {K : ℕ} (hK : 0 < K) (s a : ℝ) :
    ∃ i : Fin K, ‖turn (s + i / K) - turn a‖ ≤ 2 * Real.pi / K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set y : ℝ := ⌈s - a⌉ - (s - a) with hy
  have hy0 : 0 ≤ y := sub_nonneg.2 (Int.le_ceil _)
  have hy1 : y < 1 := by linarith [Int.ceil_lt_add_one (s - a)]
  have h1 : (⌊K * y⌋₊ : ℝ) ≤ K * y := Nat.floor_le (by positivity)
  have h2 := Nat.lt_floor_add_one (K * y)
  have h3 : ⌊K * y⌋₊ < K := by
    have : (⌊K * y⌋₊ : ℝ) < K := h1.trans_lt (by nlinarith)
    exact_mod_cast this
  refine ⟨⟨_, h3⟩, ?_⟩
  rw [← turn_add_int a ⌈s - a⌉]
  refine (norm_turn_sub_le _ _).trans ?_
  rw [mul_div_assoc]
  have h4 : s + (⌊K * y⌋₊ : ℝ) / K - (a + ⌈s - a⌉) = ⌊K * y⌋₊ / K - y := by rw [hy]; ring
  have h5 : (⌊K * y⌋₊ : ℝ) / K ≤ y := by rwa [div_le_iff₀' hK']
  have h6 : y ≤ ⌊K * y⌋₊ / K + 1 / K := by
    rw [← add_div, le_div_iff₀' hK']
    exact h2.le
  have h7 : |s + (⌊K * y⌋₊ : ℝ) / K - (a + ⌈s - a⌉)| ≤ 1 / K := by
    rw [h4, abs_le]
    constructor <;> linarith [one_div_pos.2 hK']
  calc 2 * Real.pi * |s + (⌊K * y⌋₊ : ℝ) / K - (a + ⌈s - a⌉)| ≤ 2 * Real.pi * (1 / K) :=
        mul_le_mul_of_nonneg_left h7 Real.two_pi_pos.le
    _ = 2 * (Real.pi / K) := by ring

end Holes

/-- Functions `χ m` of one variable with small holes. A function that vanishes where `χ m (x_p) = 0`
for all `p` is controlled by its gradient, with the factor `ε`. The partition `θ` of the identity is
supported where `χ m = 1` near all coordinates. -/
structure IsSmallCubes (ε L : ℝ) {N : ℕ} (χ : Fin N → ℝ → ℝ)
    (θ : Fin N → EuclideanSpace ℝ ι → ℝ) : Prop where
  smooth : ∀ m, ContDiff ℝ ∞ (χ m)
  bounded : ∀ m s, |χ m s| ≤ L ∧ |deriv (χ m) s| ≤ L ∧ |deriv (deriv (χ m)) s| ≤ L
  isBoundedSmooth : ∀ m, IsBoundedSmooth (θ m)
  sum_eq_one : ∀ x, ∑ m, θ m x = 1
  eq_one : ∀ m x, θ m x ≠ 0 → ∀ p, χ m =ᶠ[𝓝 (x p)] fun _ => 1
  integral_sq_le : ∀ (m) (u : EuclideanSpace ℝ ι → ℂ) (g : ι → EuclideanSpace ℝ ι → ℂ),
    HasH1Gradient u g → (∀ᵐ x, (∀ p, χ m (x p) = 0) → u x = 0) →
      ∫ x, ‖u x‖ ^ 2 ≤ ε * ∑ p, ∫ x, ‖g p x‖ ^ 2

variable (ι) in
/-- **Small cubes exist.** There are more functions than coordinates, and their holes are disjoint.
So one of the functions is one near all coordinates of a given point. The number of the
translations that reach a hole does not depend on the period. -/
theorem exists_smallCubes {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (χ : Fin N → ℝ → ℝ) (θ : Fin N → EuclideanSpace ℝ ι → ℝ) (L : ℝ),
      IsSmallCubes ε L χ θ := by
  classical
  let c : Fin (Fintype.card ι + 1) → ℂ := fun m => turn (1 / ((m : ℕ) + 2))
  have hc : Function.Injective c := fun m k h => Fin.ext (turn_injective h)
  obtain ⟨r, hr, hrc⟩ : ∃ r > 0, ∀ m k, m ≠ k → 8 * r < dist (c m) (c k) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ m k, m ≠ k → 8 * r < dist (c m) (c k) := by
      refine eventually_all.2 fun m => eventually_all.2 fun k => ?_
      by_cases h : m = k
      · exact Eventually.of_forall fun r h' => (h' h).elim
      · have h2 : Tendsto (fun r : ℝ => 8 * r) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun r : ℝ => 8 * r := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [h2.eventually (gt_mem_nhds (dist_pos.2 (hc.ne h)))] with r hr _ using hr
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  let b : ∀ m, ContDiffBump (c m) := fun m => ⟨r, 2 * r, hr, by linarith⟩
  let B : ∀ m, ContDiffBump (c m) := fun m => ⟨3 * r, 4 * r, by linarith, by linarith⟩
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℕ, 0 < K ∧ 2 * Real.pi / K ≤ r := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / r)
    have hK0 : (0 : ℝ) < K := (div_pos Real.two_pi_pos hr).trans hK
    exact ⟨K, Nat.cast_pos.1 hK0, by rw [div_le_iff₀ hK0]; exact ((div_lt_iff₀' hr).1 hK).le⟩
  set A : ℝ := Fintype.card (ι → Fin K) * Fintype.card ι with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨ℓ, hℓ, hℓε⟩ : ∃ ℓ > 0, A * ℓ ^ 2 ≤ ε := by
    refine ⟨√(ε / (A + 1)), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hb := fun m => bounded_turn (contDiff_const.sub (b m).contDiff : ContDiff ℝ ∞ fun w =>
    1 - b m w) hℓ
  have hB := fun m => bounded_turn (contDiff_const.sub (B m).contDiff : ContDiff ℝ ∞ fun w =>
    1 - B m w) hℓ
  choose L hL using fun m => (hb m).2
  choose L' hL' using fun m => (hB m).2
  let Θ : Fin (Fintype.card ι + 1) → EuclideanSpace ℝ ι → ℝ := fun m x =>
    ∏ p, (1 - B m (turn (x p / ℓ)))
  have hΘ : ∀ m, IsBoundedSmooth (Θ m) := fun m => .prod _ fun p _ =>
    isBoundedSmooth_coordinate (hB m).1 (fun s => (hL' m s).1) (fun s => (hL' m s).2.1) p
  -- At every point one of the products is one.
  have hone : ∀ x, ∃ m, Θ m x = 1 := by
    intro x
    by_contra! h
    have h1 : ∀ m, ∃ p, B m (turn (x p / ℓ)) ≠ 0 := fun m => by
      by_contra! h2
      exact h m (Finset.prod_eq_one fun p _ => by rw [h2, sub_zero])
    choose f hf using h1
    have h2 : Function.Injective f := fun m k hmk => by
      by_contra hne
      have h3 : ∀ m, dist (turn (x (f m) / ℓ)) (c m) < 4 * r := fun m => by
        by_contra! h4
        exact hf m ((B m).zero_of_le_dist h4)
      have h4 := h3 m
      have h5 := h3 k
      rw [← hmk] at h5
      linarith [hrc m k hne, dist_triangle_left (c m) (c k) (turn (x (f m) / ℓ))]
    have h3 := Fintype.card_le_of_injective f h2
    rw [Fintype.card_fin] at h3
    omega
  refine ⟨Fintype.card ι + 1, fun m s => 1 - b m (turn (s / ℓ)),
    fun m x => Θ m x * ∏ j with j < m, (1 - Θ j x), ∑ m, |L m|, fun m => (hb m).1, fun m s => ?_,
    fun m => (hΘ m).mul (.prod _ fun j _ => (hΘ j).one_sub), fun x => ?_, fun m x hx p => ?_,
    fun m u g h h0 => ?_⟩
  · have h1 : L m ≤ ∑ m, |L m| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun m => |L m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m))
    exact ⟨(hL m s).1.trans h1, (hL m s).2.1.trans h1, (hL m s).2.2.trans h1⟩
  · have h1 := Finset.prod_one_sub_ordered Finset.univ fun m => Θ m x
    obtain ⟨m, hm⟩ := hone x
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (by rw [hm, sub_self])] at h1
    linarith
  · have h1 : 1 - B m (turn (x p / ℓ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) p (Finset.mem_univ p)
    have h2 : 3 * r < dist (turn (x p / ℓ)) (c m) := by
      by_contra! h3
      exact h1 (by rw [(B m).one_of_mem_closedBall h3, sub_self])
    have h3 : Continuous fun s : ℝ => dist (turn (s / ℓ)) (c m) :=
      (contDiff_turn.continuous.comp (continuous_id.div_const ℓ)).dist continuous_const
    filter_upwards [h3.continuousAt.eventually (lt_mem_nhds h2)] with s hs
    rw [(b m).zero_of_le_dist (by change 2 * r ≤ _; linarith), sub_zero]
  · have h1 := h.integral_sq_le_of_translates (T := ι → Fin K)
      (S := {x | ∀ p, 1 - b m (turn (x p / ℓ)) = 0}) h0 (t := ℓ)
      (τ := fun k => WithLp.toLp 2 fun p => ℓ * ((k p : ℕ) / K)) (fun k p => ?_) fun x => ?_
    · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rwa [← mul_assoc]
    · have h2 : ((k p : ℕ) : ℝ) / K ≤ 1 :=
        (div_le_one (Nat.cast_pos.2 hK0)).2 (Nat.cast_le.2 (k p).2.le)
      change |ℓ * (((k p : ℕ) : ℝ) / K)| ≤ ℓ
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hℓ.le h2
    · choose i hi using fun p => exists_turn_near hK0 (x p / ℓ) (1 / ((m : ℕ) + 2))
      refine ⟨i, fun p => ?_⟩
      have h2 : (x p + ℓ * (((i p : ℕ) : ℝ) / K)) / ℓ = x p / ℓ + ((i p : ℕ) : ℝ) / K := by
        field_simp
      change 1 - b m (turn ((x p + ℓ * (((i p : ℕ) : ℝ) / K)) / ℓ)) = 0
      rw [h2, (b m).one_of_mem_closedBall, sub_self]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hi p).trans hK

end MolecularGround
