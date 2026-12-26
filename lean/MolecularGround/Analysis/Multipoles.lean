module

public import MolecularGround.Analysis.ExpansionWeight
public import MolecularGround.Analysis.Interaction
public import MolecularGround.ConeExpansions

/-!
# The expansion of the Coulomb energy far away

* `exists_split_multipole`: `multipole h x z` is a finite sum of products `f(x) p(z)`, where `f` is
  smooth and homogeneous of degree `-(h + 1)` and `p` is a polynomial.
* `exists_multipole_remainder_le`: the difference of `1/|x - z|` and the sum of the first terms.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-! ## One pair of particles -/

lemma isOpenCone_compl_zero {ι : Type*} [Fintype ι] :
    IsOpenCone ({0}ᶜ : Set (EuclideanSpace ℝ ι)) where
  isOpen := isOpen_compl_singleton
  smul_mem _ ht _ hX := smul_ne_zero ht.ne' hX
  ne_zero _ hX := hX

/-- The derivatives of `s ↦ 1/|x - s z|` as finite sums of products. -/
lemma exists_split_iteratedDeriv (h : ℕ) : ∃ (ν : Type) (_ : Fintype ν) (f p : ν → R3 → ℝ),
    (∀ j, ContDiffOn ℝ ∞ (f j) {0}ᶜ ∧ HasDegree {0}ᶜ (f j) (-(h + 1))) ∧
    (∀ j, ContDiff ℝ ∞ (p j) ∧ (∀ t : ℝ, ∀ z, p j (t • z) = t^h * p j z) ∧
      ∀ z, |p j z| ≤ ‖z‖ ^ h) ∧
    ∀ (x z : R3) (s : ℝ), x - s • z ≠ 0 →
      iteratedDeriv h (fun s : ℝ => 1 / ‖x - s • z‖) s = ∑ j, f j (x - s • z) * p j z := by
  induction h with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ x => 1 / ‖x‖, fun _ _ => 1, fun _ => ⟨?_, ?_⟩,
      fun _ => ⟨contDiff_const, fun t z => by simp, fun z => by simp⟩, fun x z s _ => by simp⟩
    · exact contDiffOn_const.div isOpenCone_compl_zero.contDiffOn_norm fun x hx =>
        norm_ne_zero_iff.2 hx
    · intro l x _
      simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le, smul_eq_mul, Nat.cast_zero,
        zero_add, neg_one_mul, Real.exp_neg]
      field_simp
  | succ h ih =>
    obtain ⟨ν, _, f, p, hf, hp, h1⟩ := ih
    refine ⟨ν × Fin 3, inferInstance, fun j x => -partialDeriv j.2 (f j.1) x,
      fun j z => z j.2 * p j.1 z, fun j => ⟨?_, ?_⟩, fun j => ⟨?_, fun t z => ?_, fun z => ?_⟩,
      fun x z s hs => ?_⟩
    · exact (contDiffOn_partialDeriv isOpen_compl_singleton (hf j.1).1 j.2).neg
    · intro l x hx
      simp only [HasDegree.partialDeriv isOpenCone_compl_zero (hf j.1).1 (hf j.1).2 j.2 l x hx,
        smul_eq_mul]
      push_cast
      ring_nf
    · exact (EuclideanSpace.proj j.2 : R3 →L[ℝ] ℝ).contDiff.mul (hp j.1).1
    · change (t • z) j.2 * p j.1 (t • z) = t^(h+1)*(z j.2*p j.1 z)
      rw [(hp j.1).2.1 t z, pow_succ]
      simp only [PiLp.smul_apply,smul_eq_mul]
      ring
    · rw [abs_mul, pow_succ']
      exact mul_le_mul (PiLp.norm_apply_le z j.2) ((hp j.1).2.2 z)
        (abs_nonneg _) (norm_nonneg _)
    · rw [iteratedDeriv_succ]
      have h2 : iteratedDeriv h (fun s : ℝ => 1 / ‖x - s • z‖) =ᶠ[𝓝 s]
          fun s => ∑ j, f j (x - s • z) * p j z := by
        have h3 : Continuous fun s : ℝ => x - s • z := by fun_prop
        filter_upwards [(isOpen_compl_singleton.preimage h3).mem_nhds hs] with s hs
          using h1 x z s hs
      have h4 : HasDerivAt (fun s : ℝ => x - s • z) (-z) s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_sub x
      have h5 : ∀ j, HasDerivAt (fun s : ℝ => f j (x - s • z) * p j z)
          (fderiv ℝ (f j) (x - s • z) (-z) * p j z) s := fun j => by
        have h6 := (((hf j).1.contDiffAt (isOpen_compl_singleton.mem_nhds hs)).differentiableAt
          (by simp)).hasFDerivAt
        exact (h6.comp_hasDerivAt s h4).mul_const _
      rw [h2.deriv_eq, (HasDerivAt.fun_sum fun j _ => h5 j).deriv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_neg, ← sum_mul_partialDeriv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring

/-- `multipole h x z` is a finite sum of products. -/
lemma exists_split_multipole (h : ℕ) : ∃ (ν : Type) (_ : Fintype ν) (f p : ν → R3 → ℝ),
    (∀ j, ContDiffOn ℝ ∞ (f j) {0}ᶜ ∧ HasDegree {0}ᶜ (f j) (-(h + 1))) ∧
    (∀ j, ContDiff ℝ ∞ (p j) ∧ (∀ t : ℝ, ∀ z, p j (t • z)=t^h*p j z) ∧
      ∀ z, |p j z| ≤ ‖z‖ ^ h) ∧
    ∀ x z : R3, x ≠ 0 → multipole h x z = ∑ j, f j x * p j z := by
  obtain ⟨ν, _, f, p, hf, hp, h1⟩ := exists_split_iteratedDeriv h
  have h2 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast h.factorial_pos
  refine ⟨ν, inferInstance, f, fun j z => p j z / h.factorial, hf, fun j =>
    ⟨(hp j).1.div_const _, fun t z => ?_, fun z => ?_⟩, fun x z hx => ?_⟩
  · change p j (t • z) / (h.factorial:ℝ) = t^h*(p j z/(h.factorial:ℝ))
    rw [(hp j).2.1 t z]
    ring
  · rw [abs_div, abs_of_pos (a := (h.factorial : ℝ)) (by positivity)]
    exact (div_le_self (abs_nonneg _) h2).trans ((hp j).2.2 z)
  · have h3 := h1 x z 0 (by simpa using hx)
    rw [zero_smul, sub_zero] at h3
    rw [multipole, h3, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _

/-- For a fixed first position the multipole is a smooth homogeneous function of the second one,
with a bound of the same degree. -/
lemma multipole_snd_smooth_homogeneous (h : ℕ) {x : R3} (hx : x ≠ 0) :
    ContDiff ℝ ∞ (multipole h x) ∧
      (∀ t : ℝ, ∀ z, multipole h x (t • z) = t ^ h * multipole h x z) ∧
      ∃ C ≥ 0, ∀ z, |multipole h x z| ≤ C * ‖z‖ ^ h := by
  obtain ⟨ν,hν,f,p,hf,hp,he⟩ := exists_split_multipole h
  have heq : multipole h x = fun z => ∑ j, f j x*p j z := funext fun z => he x z hx
  rw [heq]
  refine ⟨ContDiff.sum fun j _ => contDiff_const.mul (hp j).1,fun t z => ?_,
    ⟨∑ j, |f j x|,by positivity,fun z => ?_⟩⟩
  · simp only [(hp _).2.1 t z,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hp j).2.2 z) (abs_nonneg _))

lemma HasDegree.exists_abs_le {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ} {κ : ℝ}
    (hf : ContinuousOn f {0}ᶜ) (h : HasDegree {0}ᶜ f κ) :
    ∃ C, 0 ≤ C ∧ ∀ x ≠ 0, |f x| ≤ C * ‖x‖ ^ κ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_bound_of_continuousOn
    (hf.mono fun x hx h0 => by simp [Set.mem_singleton_iff.1 h0] at hx)
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := h (Real.log ‖x‖) (‖x‖⁻¹ • x) (smul_ne_zero (inv_ne_zero hr.ne') hx)
  rw [Real.exp_log hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, mul_comm κ,
    ← Real.rpow_def_of_pos hr, smul_eq_mul] at h1
  rw [h1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr κ), mul_comm]
  refine mul_le_mul_of_nonneg_right ((hC _ ?_).trans (le_max_left _ _)) (by positivity)
  simp [norm_smul, hr.ne']

/-- The derivatives of `s ↦ 1/|x - s z|` are bounded where `|x - s z| ≥ |x|/2`. -/
lemma exists_abs_iteratedDeriv_le (h : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (x z : R3) (s : ℝ), x ≠ 0 →
    ‖x‖ / 2 ≤ ‖x - s • z‖ → |iteratedDeriv h (fun s : ℝ => 1 / ‖x - s • z‖) s| ≤
      C * (‖z‖ / ‖x‖) ^ h * (1 / ‖x‖) := by
  obtain ⟨ν, _, f, p, hf, hp, h1⟩ := exists_split_iteratedDeriv h
  choose C hC0 hC using fun j => (hf j).2.exists_abs_le (hf j).1.continuousOn
  refine ⟨∑ j, C j * 2 ^ (h + 1), Finset.sum_nonneg fun j _ => mul_nonneg (hC0 j) (by positivity),
    fun x z s hx hs => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs0 : 0 < ‖x - s • z‖ := (by positivity : 0 < ‖x‖ / 2).trans_le hs
  rw [h1 x z s (norm_pos_iff.1 hs0), Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  have h2 : ‖x - s • z‖ ^ (-((h : ℝ) + 1)) ≤ 2 ^ (h + 1) * (1 / ‖x‖) ^ (h + 1) := by
    have h3 : ‖x - s • z‖ ^ (-((h : ℝ) + 1)) = (1 / ‖x - s • z‖) ^ (h + 1) := by
      rw [Real.rpow_neg hs0.le, one_div, inv_pow]
      congr 1
      exact_mod_cast Real.rpow_natCast _ (h + 1)
    rw [h3, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_one_div, div_le_div_iff₀ hs0 hr]
    linarith
  calc |f j (x - s • z)| * |p j z|
      ≤ (C j * (2 ^ (h + 1) * (1 / ‖x‖) ^ (h + 1))) * ‖z‖ ^ h :=
        mul_le_mul ((hC j _ (norm_pos_iff.1 hs0)).trans (mul_le_mul_of_nonneg_left h2 (hC0 j)))
          ((hp j).2.2 z) (abs_nonneg _) (mul_nonneg (hC0 j) (by positivity))
    _ = C j * 2 ^ (h + 1) * (‖z‖ / ‖x‖) ^ h * (1 / ‖x‖) := by
        rw [div_pow, div_pow, pow_succ ‖x‖, one_pow]
        field_simp

/-- **The remainder.** The difference of `1/|x - z|` and the sum of its first `H` parts. -/
theorem exists_multipole_remainder_le (H : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x z : R3, x ≠ 0 →
    |1 / ‖x - z‖ - ∑ h ∈ Finset.range H, multipole h x z| ≤
      C * (‖z‖ / ‖x‖) ^ H * (1 / ‖x‖ + 1 / ‖x - z‖) := by
  choose B hB0 hB using exists_abs_iteratedDeriv_le
  have h0 : ∀ h, ∀ x z : R3, x ≠ 0 →
      |multipole h x z| ≤ B h * (‖z‖ / ‖x‖) ^ h * (1 / ‖x‖) := fun h x z hx => by
    have h1 := hB h x z 0 hx (by
      rw [zero_smul, sub_zero]
      linarith [norm_nonneg x])
    rw [multipole, abs_div, abs_of_pos (a := (h.factorial : ℝ)) (by positivity)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast h.factorial_pos)).trans h1
  refine ⟨B H + 2 ^ H * (1 + ∑ h ∈ Finset.range H, B h), by
    have := Finset.sum_nonneg fun h (_ : h ∈ Finset.range H) => hB0 h
    have := hB0 H
    positivity, fun x z hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hS : 0 ≤ ∑ h ∈ Finset.range H, B h := Finset.sum_nonneg fun h _ => hB0 h
  have hS' : 0 ≤ B H * (‖z‖ / ‖x‖) ^ H := mul_nonneg (hB0 H) (by positivity)
  set t := ‖z‖ / ‖x‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ha : 0 ≤ 1 / ‖x‖ := by positivity
  have hb : 0 ≤ 1 / ‖x - z‖ := by positivity
  have far : 1 ≤ 2 * t ∨ H = 0 → |1 / ‖x - z‖ - ∑ h ∈ Finset.range H, multipole h x z| ≤
      (B H + 2 ^ H * (1 + ∑ h ∈ Finset.range H, B h)) * t ^ H * (1 / ‖x‖ + 1 / ‖x - z‖) := by
    intro h2
    have h3 : ∀ h ≤ H, t ^ h ≤ 2 ^ H * t ^ H := fun h hh => by
      rcases h2 with h2 | rfl
      · rw [← mul_pow]
        exact (pow_le_pow_left₀ ht0 (by linarith) h).trans (pow_le_pow_right₀ h2 hh)
      · simp [Nat.le_zero.1 hh]
    have h4 : |∑ h ∈ Finset.range H, multipole h x z| ≤
        (∑ h ∈ Finset.range H, B h) * (2 ^ H * t ^ H) * (1 / ‖x‖) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh =>
        (h0 h x z hx).trans ?_)
      gcongr
      · exact hB0 h
      · exact h3 h (Finset.mem_range.1 hh).le
    have h5 : 1 ≤ 2 ^ H * t ^ H := by simpa using h3 0 H.zero_le
    calc _ ≤ |1 / ‖x - z‖| + |∑ h ∈ Finset.range H, multipole h x z| := abs_sub _ _
      _ ≤ 2 ^ H * t ^ H * (1 / ‖x - z‖) +
          (∑ h ∈ Finset.range H, B h) * (2 ^ H * t ^ H) * (1 / ‖x‖) := by
        rw [abs_of_nonneg hb]
        exact add_le_add (le_mul_of_one_le_left hb h5) h4
      _ ≤ _ := by
        have h6 : 0 ≤ 2 ^ H * t ^ H := by positivity
        nlinarith [mul_nonneg hS' ha, mul_nonneg hS' hb, mul_nonneg h6 ha,
          mul_nonneg (mul_nonneg hS h6) hb]
  by_cases hz : ‖z‖ ≤ ‖x‖ / 2
  swap
  · refine far (.inl ?_)
    rw [ht, mul_div_assoc', le_div_iff₀ hr]
    linarith
  cases H with
  | zero => exact far (.inr rfl)
  | succ k =>
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖x‖ / 2 ≤ ‖x - s • z‖ := fun s hs => by
      have h2 : ‖s • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      linarith [norm_sub_norm_le x (s • z)]
    have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun s : ℝ => 1 / ‖x - s • z‖) s := by
      intro s hs
      have h3 : x - s • z ≠ 0 := norm_pos_iff.1 ((by positivity : 0 < ‖x‖ / 2).trans_le (h1 s hs))
      exact contDiffAt_const.div ((contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)).norm
        ℝ h3) (norm_ne_zero_iff.2 h3)
    have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
    have h3 : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin j (fun s : ℝ => 1 / ‖x - s • z‖) (Set.Icc 0 1) s =
          iteratedDeriv j (fun s : ℝ => 1 / ‖x - s • z‖) s := fun j s hs =>
      iteratedDerivWithin_eq_iteratedDeriv hu ((h2 s hs).of_le (by exact_mod_cast le_top)) hs
    have h4 := taylor_mean_remainder_bound (f := fun s : ℝ => 1 / ‖x - s • z‖) (a := 0) (b := 1)
      (n := k) (C := B (k + 1) * t ^ (k + 1) * (1 / ‖x‖))
      (fun s hs => ((h2 s hs).of_le (by exact_mod_cast le_top)).contDiffWithinAt)
      (Set.right_mem_Icc.2 zero_le_one) fun s hs => by
        rw [h3 _ s hs]
        exact hB (k + 1) x z s hx (h1 s hs)
    have h5 : taylorWithinEval (fun s : ℝ => 1 / ‖x - s • z‖) k (Set.Icc 0 1) 0 1 =
        ∑ h ∈ Finset.range (k + 1), multipole h x z := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [h3 _ 0 (Set.left_mem_Icc.2 zero_le_one), multipole]
      simp only [sub_zero, one_pow, mul_one, smul_eq_mul]
      rw [div_eq_inv_mul]
    rw [h5, one_smul, sub_zero, one_pow, mul_one, Real.norm_eq_abs] at h4
    refine h4.trans ((div_le_self (by positivity) (by exact_mod_cast k.factorial_pos)).trans ?_)
    have h6 : 0 ≤ 2 ^ (k + 1) * (1 + ∑ h ∈ Finset.range (k + 1), B h) := by positivity
    have h7 : 0 ≤ t ^ (k + 1) := by positivity
    nlinarith [mul_nonneg hS' hb, mul_nonneg (mul_nonneg h6 h7) ha,
      mul_nonneg (mul_nonneg h6 h7) hb]

/-! ## Finite sums of products -/

variable {n m q : ℕ} {𝒞 : Set (Config m)}

/-- `s(X, y)` is a finite sum of products `f(X) g(y)`, where `f` is real, smooth on `𝒞` and
homogeneous of degree `κ`, and `g` is continuous and grows at most like a power of `|y|`. -/
def IsSplit (𝒞 : Set (Config m)) (κ : ℝ) (s : Config m → Config q → ℂ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (f : ν → Config m → ℝ) (g : ν → Config q → ℂ),
    (∀ j, ContDiffOn ℝ ∞ (f j) 𝒞 ∧ HasDegree 𝒞 (f j) κ) ∧
    (∀ j, Continuous (g j) ∧ ∃ (C : ℝ) (p : ℕ), ∀ y, ‖g j y‖ ≤ C * (1 + ‖y‖) ^ p) ∧
    ∀ X ∈ 𝒞, ∀ y, s X y = ∑ j, f j X • g j y

namespace IsSplit

variable {κ : ℝ} {s s' : Config m → Config q → ℂ}

lemma of_isSourceFactor {k : ℕ} (h : IsSourceFactor 𝒞 k s) : IsSplit 𝒞 k s := by
  obtain ⟨N, f, g, hf, hg, h⟩ := h
  refine ⟨Fin N, inferInstance, f, g, fun j => ⟨(hf j).1, fun l X hX => ?_⟩, hg, h⟩
  rw [(hf j).2 _ (Real.exp_pos l) X hX, ← Real.exp_nat_mul, smul_eq_mul]

lemma sum {α : Type} [Fintype α] {s : α → Config m → Config q → ℂ}
    (h : ∀ a, IsSplit 𝒞 κ (s a)) : IsSplit 𝒞 κ fun X y => ∑ a, s a X y := by
  choose ν hν f g hf hg h using h
  refine ⟨Σ a, ν a, inferInstance, fun j => f j.1 j.2, fun j => g j.1 j.2, fun j => hf _ _,
    fun j => hg _ _, fun X hX y => ?_⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => h a X hX y

lemma const_mul (h : IsSplit 𝒞 κ s) (c : ℂ) : IsSplit 𝒞 κ fun X y => c * s X y := by
  obtain ⟨ν, _, f, g, hf, hg, h⟩ := h
  refine ⟨ν, inferInstance, f, fun j y => c * g j y, hf, fun j => ⟨(hg j).1.const_mul c, ?_⟩,
    fun X hX y => ?_⟩
  · obtain ⟨C, p, h1⟩ := (hg j).2
    refine ⟨‖c‖ * C, p, fun y => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 y) (norm_nonneg c)
  · simp only [h X hX y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

lemma add (h : IsSplit 𝒞 κ s) (h' : IsSplit 𝒞 κ s') : IsSplit 𝒞 κ fun X y => s X y + s' X y := by
  have h1 := sum (s := fun b : Bool => if b then s else s') (Bool.rec (by simpa) (by simpa))
  simpa using h1

lemma multipole (h𝒞 : IsDirectionCone 𝒞) (h : ℕ) (i : Fin m) {z : Config q → R3}
    (hz : Continuous z) {C : ℝ} (hC : ∀ y, ‖z y‖ ≤ C * (1 + ‖y‖)) :
    IsSplit 𝒞 (-(h + 1)) fun X y => (multipole h (pos X i) (z y) : ℂ) := by
  obtain ⟨ν, _, f, p, hf, hp, h1⟩ := exists_split_multipole h
  have h2 : Set.MapsTo (fun X : Config m => pos X i) 𝒞 {0}ᶜ := fun X hX => (h𝒞.separated X hX).1 i
  refine ⟨ν, inferInstance, fun j X => f j (pos X i), fun j y => (p j (z y) : ℂ), fun j => ⟨?_, ?_⟩,
    fun j => ⟨?_, C ^ h, h, fun y => ?_⟩, fun X hX y => ?_⟩
  · exact (hf j).1.comp (posL i).contDiff.contDiffOn h2
  · exact fun l X hX => (hf j).2 l (pos X i) (h2 hX)
  · exact Complex.continuous_ofReal.comp ((hp j).1.continuous.comp hz)
  · rw [Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
    exact ((hp j).2.2 _).trans (pow_le_pow_left₀ (norm_nonneg _) (hC y) h)
  · simp only [h1 _ _ (h2 hX)]
    push_cast
    exact Finset.sum_congr rfl fun j _ => (Complex.real_smul).symm

/-- The parts of positive order of the Coulomb energy of the electrons that leave. -/
lemma tagMultipole (mol : Molecule) (h𝒞 : IsDirectionCone 𝒞) {h : ℕ} (hh : h ≠ 0) :
    IsSplit (q := q) 𝒞 (-(h + 1)) fun X y => (mol.tagMultipole h X (pos y) : ℂ) := by
  have h1 : ∀ (X : Config m) (y : Config q), (mol.tagMultipole h X (pos y) : ℂ) =
      ∑ i, (∑ j, (MolecularGround.multipole h (pos X i) (pos y j) : ℂ) + ∑ a, (-mol.charge a : ℂ) *
        (MolecularGround.multipole h (pos X i) (mol.position a) : ℂ)) := fun X y => by
    simp only [Molecule.tagMultipole, ite_eq_right hh, add_zero]
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp only [h1]
  refine sum fun i => (sum fun j => ?_).add (sum fun a => (?_ : IsSplit _ _ _).const_mul _)
  · exact multipole h𝒞 h i (continuous_pos j) (C := 1) fun y => by
      linarith [norm_pos_le y j]
  · exact multipole h𝒞 h i continuous_const (C := ‖mol.position a‖) fun y =>
      le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg y])

end IsSplit

/-! ## The Coulomb energy of the electrons that leave -/

/-- The Coulomb energy of electrons at `X` in the field of the nuclei and of electrons at `y`, and
among each other. -/
def Molecule.tagEnergy (mol : Molecule) (X : Config m) (y : Config q) : ℝ :=
  ∑ i, (∑ j, 1 / ‖pos X i - pos y j‖ - ∑ a, mol.charge a * (1 / ‖pos X i - mol.position a‖)) +
    ∑ i, ∑ j, if i < j then 1 / dist (pos X i) (pos X j) else 0

lemma coulombEnergy_join (mol : Molecule) (e : Division n m q) (X : Config m) (y : Config q) :
    mol.coulombEnergy (e.join X y) = mol.coulombEnergy y + mol.tagEnergy X y := by
  have h1 := coulombEnergy_sub_staying mol e (e.join X y)
  rw [sub_eq_iff_eq_add'] at h1
  simp only [e.staying_join, e.leaving_join, e.pos_join_inl, e.pos_join_inr] at h1
  rw [h1, Molecule.tagEnergy, sum_lt_eq (s := fun i j => 1 / dist (pos X i) (pos X j)) fun i j => by
    rw [dist_comm], Finset.sum_comm (f := fun (j : Fin q) (i : Fin m) =>
      1 / dist (pos y j) (pos X i))]
  simp only [Finset.sum_sub_distrib, Molecule.potential, dist_eq_norm, mul_one_div,
    norm_sub_rev (pos y _)]
  ring

/-- A bound for the singularities of the Coulomb energy of the electrons that leave. -/
def Molecule.singular (mol : Molecule) (X : Config m) (y : Config q) : ℝ :=
  1 + ∑ i, (∑ j, (1 + 1 / ‖pos X i - pos y j‖) + ∑ a, (1 + 1 / ‖pos X i - mol.position a‖))

lemma Molecule.one_le_singular (mol : Molecule) (X : Config m) (y : Config q) :
    1 ≤ mol.singular X y :=
  le_add_of_nonneg_right (by positivity)

lemma IsDirectionCone.exists_le_norm_pos (h𝒞 : IsDirectionCone 𝒞) {K : Set (Config m)}
    (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) : ∃ c > 0, ∀ X ∈ K, ∀ i, c ≤ ‖pos X i‖ := by
  have h1 : ∀ i, ∃ c > 0, ∀ X ∈ K, c ≤ ‖pos X i‖ := fun i => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun X hX => absurd hX (Set.notMem_empty X)⟩
    · obtain ⟨X₀, hX₀, h⟩ := hK.exists_isMinOn hne (continuous_pos i).norm.continuousOn
      exact ⟨_, norm_pos_iff.2 ((h𝒞.separated X₀ (hK𝒞 hX₀)).1 i), fun X hX => h hX⟩
  choose c hc h using h1
  obtain ⟨c₀, hc₀, h2⟩ : ∃ c₀ > 0, ∀ i, c₀ ≤ c i := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min c
      exact ⟨c i, hc i, hi⟩
  exact ⟨c₀, hc₀, fun X hX i => (h2 i).trans (h i X hX)⟩

/-- **The remainder of the Coulomb energy.** -/
theorem exists_tagEnergy_remainder_le (mol : Molecule) (h𝒞 : IsDirectionCone 𝒞) {K : Set (Config m)}
    (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {H : ℕ} (hH : H ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ X ∈ K,
      ∀ y : Config q, |mol.tagEnergy (Real.exp l • X) y -
        ∑ h ∈ Finset.range H, mol.tagMultipole h (Real.exp l • X) (pos y)| ≤
      C * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H * mol.singular (Real.exp l • X) y := by
  obtain ⟨c, hc, h1⟩ := h𝒞.exists_le_norm_pos hK hK𝒞
  obtain ⟨B, hB0, hB⟩ := exists_multipole_remainder_le H
  obtain ⟨P, hP1, hP⟩ : ∃ P, 1 ≤ P ∧ ∀ a, ‖mol.position a‖ ≤ P :=
    ⟨1 + ∑ a, ‖mol.position a‖, le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => norm_nonneg _),
      fun a => (Finset.single_le_sum (f := fun a => ‖mol.position a‖) (fun a _ => norm_nonneg _)
        (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)⟩
  let A : ℝ := B * (P / c) ^ H * (1 + 1 / c)
  have hA : 0 ≤ A := by positivity
  let Q : ℝ := ∑ a, mol.charge a
  have hQ : ∀ a, mol.charge a ≤ Q := fun a =>
    Finset.single_le_sum (fun a _ => (mol.charge_pos a).le) (Finset.mem_univ a)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => (mol.charge_pos a).le
  refine ⟨A * (1 + Q), by positivity, fun l hl X hX y => ?_⟩
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  let T : ℝ := A * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H
  have hT : 0 ≤ T := by positivity
  let d (x z : R3) : ℝ := 1 / ‖x - z‖ - ∑ h ∈ Finset.range H, multipole h x z
  have h2 : ∀ (i : Fin m) (z : R3), ‖z‖ ≤ P * (1 + ‖y‖) →
      |d (pos (Real.exp l • X) i) z| ≤ T * (1 + 1 / ‖pos (Real.exp l • X) i - z‖) := by
    intro i z hz
    have h3 : c * Real.exp l ≤ ‖pos (Real.exp l • X) i‖ := by
      rw [pos_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos l).le, mul_comm]
      exact mul_le_mul_of_nonneg_left (h1 X hX i) (Real.exp_pos l).le
    have h4 : 0 < c * Real.exp l := by positivity
    have h5 : 0 < ‖pos (Real.exp l • X) i‖ := h4.trans_le h3
    have h6 : 1 / ‖pos (Real.exp l • X) i‖ ≤ 1 / c :=
      one_div_le_one_div_of_le hc ((le_mul_of_one_le_right hc.le (Real.one_le_exp hl)).trans h3)
    have h7 : (‖z‖ / ‖pos (Real.exp l • X) i‖) ^ H ≤
        (P / c) ^ H * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H := by
      have h8 : Real.exp (-(H * l)) = (Real.exp l)⁻¹ ^ H := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg]
      rw [h8, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ H
      calc ‖z‖ / ‖pos (Real.exp l • X) i‖ ≤ P * (1 + ‖y‖) / (c * Real.exp l) := by gcongr
        _ = P / c * (Real.exp l)⁻¹ * (1 + ‖y‖) := by field_simp
    have h9 : 0 ≤ 1 / ‖pos (Real.exp l • X) i - z‖ := by positivity
    have h10 : 0 ≤ 1 / c := by positivity
    calc _ ≤ _ := hB _ z (norm_pos_iff.1 h5)
      _ ≤ B * ((P / c) ^ H * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H) *
          ((1 + 1 / c) * (1 + 1 / ‖pos (Real.exp l • X) i - z‖)) := by
        gcongr
        nlinarith [mul_nonneg h10 h9]
      _ = _ := by
        simp only [T, A]
        ring
  have h3 : mol.tagEnergy (Real.exp l • X) y -
      ∑ h ∈ Finset.range H, mol.tagMultipole h (Real.exp l • X) (pos y) =
      ∑ i, (∑ j, d (pos (Real.exp l • X) i) (pos y j) -
        ∑ a, mol.charge a * d (pos (Real.exp l • X) i) (mol.position a)) := by
    have h4 : ∀ c : ℝ, ∑ h ∈ Finset.range H, (if h = 0 then c else 0) = c := fun c => by
      rw [Finset.sum_ite_eq' (Finset.range H) 0,
        ite_eq_left (Finset.mem_range.2 (Nat.pos_of_ne_zero hH))]
    simp only [Molecule.tagEnergy, Molecule.tagMultipole, Finset.sum_add_distrib, h4, d, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range H), Finset.sum_comm (s := Finset.range H)]
    simp only [Finset.sum_comm (s := Finset.range H)]
    ring
  rw [h3, Molecule.singular, mul_add, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_left (by positivity)))
  have h4 : ∀ z : R3, 0 ≤ 1 + 1 / ‖pos (Real.exp l • X) i - z‖ := fun z => by positivity
  have h5 : |∑ j, d (pos (Real.exp l • X) i) (pos y j)| ≤
      T * ∑ j, (1 + 1 / ‖pos (Real.exp l • X) i - pos y j‖) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h2 i _ ?_)
    nlinarith [norm_pos_le y j]
  have h6 : |∑ a, mol.charge a * d (pos (Real.exp l • X) i) (mol.position a)| ≤
      Q * (T * ∑ a, (1 + 1 / ‖pos (Real.exp l • X) i - mol.position a‖)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_pos (mol.charge_pos a)]
    exact mul_le_mul (hQ a) (h2 i _ ((hP a).trans (le_mul_of_one_le_right (by linarith)
      (by linarith)))) (abs_nonneg _) hQ0
  have h7 : 0 ≤ ∑ j, (1 + 1 / ‖pos (Real.exp l • X) i - pos y j‖) :=
    Finset.sum_nonneg fun j _ => h4 _
  have h8 : 0 ≤ ∑ a, (1 + 1 / ‖pos (Real.exp l • X) i - mol.position a‖) :=
    Finset.sum_nonneg fun a _ => h4 _
  refine (abs_sub _ _).trans ((add_le_add h5 h6).trans ?_)
  have h9 : A * (1 + Q) * Real.exp (-(H * l)) * (1 + ‖y‖) ^ H = T * (1 + Q) := by
    simp only [T]
    ring
  rw [h9]
  nlinarith [mul_nonneg (mul_nonneg hT hQ0) h7, mul_nonneg hT h8]

end MolecularGround
