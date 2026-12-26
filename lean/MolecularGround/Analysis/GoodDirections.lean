module

public import MolecularGround.Analysis.SimpleRoots
public import MolecularGround.Analysis.TagExponent

/-!
# Every open set of configurations contains a good point

`tagForce β X i` is the force on tag `i` from a charge `β` at the origin and from the other tags.
The gradient of the phase of a group is a multiple of this force, up to a multiple of the position.
In every open set there is a configuration in which one tag has simple roots
(`exists_isGoodPoint`): the tag `i₀` that is closest to the origin is moved to the origin along a
line. All conditions are analytic along the line, and they hold near the origin.
-/

open Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {k : ℕ}

/-! ### A sufficient condition -/

section Condition

variable {v g : Fin k → R3} {i₀ : Fin k}

theorem norm_sq_eq_of_lineSq_eq_zero {v g : R3} {z : ℂ} (hz : z.im ≠ 0) (h : lineSq v g z = 0) :
    ‖g‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) * ‖v‖ ^ 2 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [lineSq, Fin.sum_univ_three, pow_two, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at h1 h2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  have h3 : z.re * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + (v 0 * g 0 + v 1 * g 1 + v 2 * g 2) = 0 :=
    (mul_eq_zero_iff_left (mul_ne_zero two_ne_zero hz)).1 (by linear_combination h2)
  linear_combination h1 - 2 * z.re * h3

/-- The conditions of a good point in terms of lengths. -/
theorem isGoodPoint_of_ne (h : LinearIndependent ℝ ![v i₀, g i₀])
    (h1 : ∀ i ≠ i₀, ‖g i‖ ^ 2 * ‖v i₀‖ ^ 2 ≠ ‖g i₀‖ ^ 2 * ‖v i‖ ^ 2)
    (h2 : ∀ i j, i ≠ j → ‖g i - g j‖ ^ 2 * ‖v i₀‖ ^ 2 ≠ ‖g i₀‖ ^ 2 * ‖v i - v j‖ ^ 2) :
    IsGoodPoint v g i₀ := by
  have h0 : ∀ z, lineSq (v i₀) (g i₀) z = 0 → z.im ≠ 0 := fun z hz hz0 => by
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by simpa using hz0)⟩
    have h3 : ∑ j, (x * v i₀ j + g i₀ j) ^ 2 = 0 := by
      have := congrArg Complex.re hz
      simpa [lineSq, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow] using this
    have h4 : x • v i₀ + (1 : ℝ) • g i₀ = 0 := by
      ext j
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 j (Finset.mem_univ j)
      simpa using this
    exact one_ne_zero (LinearIndependent.pair_iff.1 h _ _ h4).2
  have key : ∀ z, lineSq (v i₀) (g i₀) z = 0 → ∀ v' g' : R3, lineSq v' g' z = 0 →
      ‖g'‖ ^ 2 * ‖v i₀‖ ^ 2 = ‖g i₀‖ ^ 2 * ‖v'‖ ^ 2 := fun z hz v' g' h' => by
    rw [norm_sq_eq_of_lineSq_eq_zero (h0 z hz) hz, norm_sq_eq_of_lineSq_eq_zero (h0 z hz) h']
    ring
  exact ⟨h, fun z hz i hi h' => h1 i hi (key z hz _ _ h'),
    fun z hz i j hij h' => h2 i j hij.ne (key z hz _ _ h')⟩

/-- Multiples of the positions may be added to the gradients. -/
theorem IsGoodPoint.smul_add (h : IsGoodPoint v g i₀) {a c μ : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    IsGoodPoint (fun i => a • v i) (fun i => c • g i + μ • v i) i₀ := by
  have key : ∀ (v g : R3) (z : ℂ),
      lineSq (a • v) (c • g + μ • v) z = c ^ 2 * lineSq v g ((a * z + μ) / c) := fun v g z => by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    simp only [lineSq, Finset.mul_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
    ring
  have key' : ∀ (v g : R3) (z : ℂ), lineSq (a • v) (c • g + μ • v) z = 0 ↔
      lineSq v g ((a * z + μ) / c) = 0 := fun v g z => by
    rw [key, mul_eq_zero, or_iff_right (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hc))]
  refine ⟨LinearIndependent.pair_iff.2 fun s t hst => ?_, fun z hz i hi h' =>
    h.other _ ((key' _ _ z).1 hz) i hi ((key' _ _ z).1 h'), fun z hz i j hij h' =>
    h.pair _ ((key' _ _ z).1 hz) i j hij ((key' _ _ z).1 ?_)⟩
  · obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h.independent (s * a + t * μ) (t * c) (by
      rw [← hst]
      module)
    have ht : t = 0 := (mul_eq_zero.1 h2).resolve_right hc
    exact ⟨by simpa [ht, ha] using h1, ht⟩
  · rw [← h']
    congr 1 <;> module

end Condition

/-! ### The force on a tag -/

/-- The force of a unit charge at the origin on a unit charge at `x`. -/
def unitForce (x : R3) : R3 := (‖x‖ ^ 3)⁻¹ • x

theorem contDiffAt_unitForce {n : WithTop ℕ∞} {x : R3} (hx : x ≠ 0) :
    ContDiffAt ℝ n unitForce x :=
  (((contDiffAt_norm ℝ hx).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.2 hx))).smul contDiffAt_id

@[simp] theorem unitForce_zero : unitForce 0 = 0 := smul_zero _

theorem unitForce_neg (x : R3) : unitForce (-x) = -unitForce x := by
  rw [unitForce, unitForce, norm_neg, smul_neg]

theorem unitForce_smul {t : ℝ} (ht : 0 < t) (x : R3) :
    unitForce (t • x) = (t ^ 2)⁻¹ • unitForce x := by
  rw [unitForce, unitForce, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The force of a charge `β` at the origin and of the other tags on tag `i`. -/
def tagForce (β : ℝ) (X : Config k) (i : Fin k) : R3 :=
  β • unitForce (pos X i) - ∑ j, unitForce (pos X i - pos X j)

theorem tagForce_smul (β : ℝ) {t : ℝ} (ht : 0 < t) (X : Config k) (i : Fin k) :
    tagForce β (t • X) i = (t ^ 2)⁻¹ • tagForce β X i := by
  simp only [tagForce, pos_smul, ← smul_sub, unitForce_smul ht, ← Finset.smul_sum, smul_comm β]

/-- The configuration in which tag `i₀` has the position `x`. -/
def setTag (X : Config k) (i₀ : Fin k) (x : R3) : Config k :=
  WithLp.toLp 2 fun q => if q.1 = i₀ then x q.2 else X q

variable {X : Config k} {i₀ : Fin k}

theorem pos_setTag (X : Config k) (i₀ : Fin k) (x : R3) (j : Fin k) :
    pos (setTag X i₀ x) j = if j = i₀ then x else pos X j := by
  ext a
  by_cases h : j = i₀ <;> simp [pos, setTag, h]

theorem setTag_pos (X : Config k) (i₀ : Fin k) : setTag X i₀ (pos X i₀) = X := by
  ext q
  obtain ⟨j, a⟩ := q
  by_cases h : j = i₀ <;> simp [pos, setTag, h]

theorem continuous_setTag (X : Config k) (i₀ : Fin k) : Continuous (setTag X i₀) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q => ?_)
  split_ifs
  · fun_prop
  · fun_prop

theorem eventually_setTag {U : Set (Config k)} (hU : IsOpen U) (hX : X ∈ U) (i₀ : Fin k) :
    ∀ᶠ x in 𝓝 (pos X i₀), setTag X i₀ x ∈ U :=
  (continuous_setTag X i₀).continuousAt.eventually_mem
    (hU.mem_nhds (by rwa [setTag_pos]))

/-! ### Moving one tag to the origin -/

/-- A bounded force and an unbounded one, near the origin. -/
theorem eventually_force_ne {l : Filter ℝ} {G A B : ℝ → R3} {r : ℝ → ℝ} {w a b : R3} {c : ℝ}
    (hG : Tendsto (fun s => inner ℝ w (G s)) l (𝓝 c)) (hc : c ≠ 0) (hA : Tendsto A l (𝓝 a))
    (hB : Tendsto B l (𝓝 b)) (hb : b ≠ 0) (hr : Tendsto r l (𝓝 0)) (hr0 : ∀ s, 0 ≤ r s) {ε : ℝ}
    (hε : |ε| ≤ 1) :
    ∀ᶠ s in l, ‖ε • G s - A s‖ ^ 2 * r s ^ 2 - ‖G s‖ ^ 2 * ‖B s‖ ^ 2 ≠ 0 := by
  have h1 : Tendsto (fun s => |inner ℝ w (G s)| * (‖B s‖ - r s) - ‖w‖ * (‖A s‖ * r s)) l
      (𝓝 (|c| * (‖b‖ - 0) - ‖w‖ * (‖a‖ * 0))) :=
    (hG.abs.mul (hB.norm.sub hr)).sub ((hA.norm.mul hr).const_mul _)
  have hb' := norm_pos_iff.2 hb
  filter_upwards [h1.eventually_const_lt (u := 0)
      (by rw [mul_zero, mul_zero, sub_zero, sub_zero]; exact mul_pos (abs_pos.2 hc) hb'),
    (hB.norm.sub hr).eventually_const_lt (u := 0) (by simpa using hb)] with s h2 h3 h4
  rw [sub_eq_zero, ← mul_pow, ← mul_pow, sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (hr0 s))
    (by positivity)] at h4
  have h5 : ‖ε • G s - A s‖ ≤ ‖G s‖ + ‖A s‖ := (norm_sub_le _ _).trans (add_le_add_left (by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hε) _)
  have h6 : ‖G s‖ * (‖B s‖ - r s) ≤ ‖A s‖ * r s := by
    linarith [mul_le_mul_of_nonneg_right h5 (hr0 s)]
  have h7 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w (G s)) h3.le
  linarith [mul_le_mul_of_nonneg_left h6 (norm_nonneg w)]

/-- A function that is analytic on `(0, 1]` and has no zeros near `0` has no zeros near `1`, except
possibly `1`. -/
theorem eventually_ne_of_analytic {f : ℝ → ℝ} (hf : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ContDiffAt ℝ ω f s)
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≠ 0) : ∀ᶠ s in 𝓝[≠] (1 : ℝ), f s ≠ 0 := by
  by_contra h1
  have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun s hs => (hf s hs).analyticAt) isPreconnected_Ioc (z₀ := 1) (by simp)
    (fun h2 => h1 h2)
  obtain ⟨s, h3, h4⟩ := (h.and (Ioc_mem_nhdsGT one_pos)).exists
  exact h3 (h2 h4)

/-- The force on tag `i₀` in the origin from the other tags. -/
def innerForce (X : Config k) (i₀ : Fin k) : R3 :=
  ∑ j, if j = i₀ then 0 else unitForce (pos X j)

section Path

variable {β : ℝ} {Y : ℝ → Config k} {s₀ : ℝ}

theorem contDiffAt_tagForce {n : WithTop ℕ∞} (hY : ∀ i, ContDiffAt ℝ n (fun s => pos (Y s) i) s₀)
    {i : Fin k} (h0 : pos (Y s₀) i ≠ 0) (h : ∀ j ≠ i, pos (Y s₀) i ≠ pos (Y s₀) j) :
    ContDiffAt ℝ n (fun s => tagForce β (Y s) i) s₀ := by
  have h1 : ContDiffAt ℝ n (fun s => unitForce (pos (Y s) i)) s₀ :=
    ContDiffAt.comp (g := unitForce) s₀ (contDiffAt_unitForce h0) (hY i)
  refine (h1.const_smul β).sub (ContDiffAt.sum fun j _ => ?_)
  by_cases hj : j = i
  · simp [hj, contDiffAt_const]
  · exact ContDiffAt.comp (g := unitForce) s₀ (contDiffAt_unitForce (sub_ne_zero.2 (h j hj)))
      ((hY i).sub (hY j))

end Path

/-- **One tag moved to the origin along a line.** -/
theorem exists_isGoodPoint_of_inner {U : Set (Config k)} (hU : IsOpen U) (hX : X ∈ U)
    (hsep : IsSeparated X) (hmin : ∀ j ≠ i₀, ‖pos X i₀‖ < ‖pos X j‖) {w : R3}
    (hw : inner ℝ w (pos X i₀) = 0) (hF : inner ℝ w (innerForce X i₀) ≠ 0) (β : ℝ) :
    ∃ X ∈ U, IsGoodPoint (pos X) (tagForce β X) i₀ := by
  let Y : ℝ → Config k := fun s => setTag X i₀ (s • pos X i₀)
  let T : Fin k → ℝ → R3 := fun i s => tagForce β (Y s) i
  have hi : ∀ s, pos (Y s) i₀ = s • pos X i₀ := fun s => by simp [Y, pos_setTag]
  have hj : ∀ s, ∀ j ≠ i₀, pos (Y s) j = pos X j := fun s j hj => by simp [Y, pos_setTag, hj]
  have hY : ∀ (n : WithTop ℕ∞) s₀ i, ContDiffAt ℝ n (fun s => pos (Y s) i) s₀ := fun n s₀ i => by
    by_cases h : i = i₀
    · obtain rfl := h.symm
      simp only [hi]
      exact contDiffAt_id.smul contDiffAt_const
    · simp only [hj _ i h]
      exact contDiffAt_const
  have hne : ∀ s : ℝ, |s| ≤ 1 → ∀ j ≠ i₀, s • pos X i₀ ≠ pos X j := fun s hs j hj h => by
    refine (hmin j hj).not_ge ?_
    rw [← h, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  have hne' : ∀ s, |s| ≤ 1 → ∀ i j, i ≠ j → pos (Y s) i ≠ pos (Y s) j := fun s hs i j hij => by
    by_cases h : i = i₀
    · obtain rfl := h.symm
      rw [hi, hj s j hij.symm]
      exact hne s hs j hij.symm
    · by_cases h' : j = i₀
      · obtain rfl := h'.symm
        rw [hi, hj s i hij]
        exact (hne s hs i hij).symm
      · rw [hj s i h, hj s j h']
        exact hsep.2 hij
  have hT : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, ContDiffAt ℝ ω (T i) s := fun s hs i => by
    have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
    refine contDiffAt_tagForce (hY ω s) ?_ fun j hji => hne' s hs1 i j hji.symm
    by_cases h : i = i₀
    · obtain rfl := h.symm
      rw [hi]
      exact smul_ne_zero hs.1.ne' (hsep.1 i₀)
    · rw [hj s i h]
      exact hsep.1 i
  have hT0 : ∀ i ≠ i₀, Tendsto (T i) (𝓝[>] 0) (𝓝 (T i 0)) := fun i h =>
    ((contDiffAt_tagForce (n := 0) (hY 0 0) (by rw [hj 0 i h]; exact hsep.1 i) fun j hji =>
      hne' 0 (by simp) i j hji.symm).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hY0 : ∀ i, Tendsto (fun s => pos (Y s) i) (𝓝[>] 0) (𝓝 (pos (Y 0) i)) := fun i =>
    (hY 0 0 i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun s => ‖pos (Y s) i₀‖) (𝓝[>] 0) (𝓝 0) := by
    have := (hY0 i₀).norm
    rwa [hi, zero_smul, norm_zero] at this
  have hG : Tendsto (fun s => inner ℝ w (T i₀ s)) (𝓝[>] 0) (𝓝 (inner ℝ w (innerForce X i₀))) := by
    have h1 : ∀ s, inner ℝ w (T i₀ s) =
        inner ℝ w (∑ j, if j = i₀ then 0 else unitForce (pos X j - s • pos X i₀)) := fun s => by
      have h2 : inner ℝ w (unitForce (s • pos X i₀)) = 0 := by
        rw [unitForce, inner_smul_right, inner_smul_right, hw, mul_zero, mul_zero]
      simp only [T, tagForce, hi, inner_sub_right, inner_smul_right, h2, mul_zero, zero_sub]
      rw [← inner_neg_right, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      by_cases h : j = i₀
      · obtain rfl := h.symm
        simp [hi]
      · rw [ite_eq_right h, hj s j h, ← unitForce_neg, neg_sub]
    have h2 : ContinuousAt (fun s : ℝ =>
        ∑ j, if j = i₀ then 0 else unitForce (pos X j - s • pos X i₀)) 0 := by
      refine tendsto_finsetSum _ fun j _ => ?_
      by_cases h : j = i₀
      · simp only [ite_eq_left h]
        exact tendsto_const_nhds
      · simp only [ite_eq_right h]
        have h3 : ContinuousAt unitForce (pos X j - (0 : ℝ) • pos X i₀) :=
          (contDiffAt_unitForce (n := 0) (by simpa using hsep.1 j)).continuousAt
        exact h3.comp (f := fun s : ℝ => pos X j - s • pos X i₀) (by fun_prop)
    have h3 := (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simp only [h1]
    simp only [zero_smul, sub_zero] at h3
    exact tendsto_const_nhds.inner h3
  have hN : ∀ i ≠ i₀, ∀ᶠ s in 𝓝[≠] (1 : ℝ), ‖T i s‖ ^ 2 * ‖pos (Y s) i₀‖ ^ 2 -
      ‖T i₀ s‖ ^ 2 * ‖pos (Y s) i‖ ^ 2 ≠ 0 := fun i h => by
    refine eventually_ne_of_analytic (fun s hs => (((hT s hs i).norm_sq ℝ).mul
      ((hY ω s i₀).norm_sq ℝ)).sub (((hT s hs i₀).norm_sq ℝ).mul ((hY ω s i).norm_sq ℝ))) ?_
    simpa using eventually_force_ne hG hF (hT0 i h).neg (hY0 i) (by rw [hj 0 i h]; exact hsep.1 i)
      hr (fun s => norm_nonneg _) (ε := 0) (by simp)
  have hP : ∀ i j, i ≠ j → ∀ᶠ s in 𝓝[≠] (1 : ℝ), ‖T i s - T j s‖ ^ 2 * ‖pos (Y s) i₀‖ ^ 2 -
      ‖T i₀ s‖ ^ 2 * ‖pos (Y s) i - pos (Y s) j‖ ^ 2 ≠ 0 := fun i j hij => by
    refine eventually_ne_of_analytic (fun s hs => ((((hT s hs i).sub (hT s hs j)).norm_sq ℝ).mul
      ((hY ω s i₀).norm_sq ℝ)).sub (((hT s hs i₀).norm_sq ℝ).mul
        (((hY ω s i).sub (hY ω s j)).norm_sq ℝ))) ?_
    have hB := (hY0 i).sub (hY0 j)
    have hb : pos (Y 0) i - pos (Y 0) j ≠ 0 := sub_ne_zero.2 (hne' 0 (by simp) i j hij)
    by_cases h : i = i₀
    · obtain rfl := h.symm
      simpa using eventually_force_ne hG hF (hT0 j hij.symm) hB hb hr (fun s => norm_nonneg _)
        (ε := 1) (by simp)
    · by_cases h' : j = i₀
      · obtain rfl := h'.symm
        simpa [norm_sub_rev (T i _)] using eventually_force_ne hG hF (hT0 i hij) hB hb hr
          (fun s => norm_nonneg _) (ε := 1) (by simp)
      · simpa using eventually_force_ne hG hF ((hT0 j h').sub (hT0 i h)) hB hb hr
          (fun s => norm_nonneg _) (ε := 0) (by simp)
  have hI : ∀ᶠ s in 𝓝[≠] (1 : ℝ), inner ℝ w (T i₀ s) ≠ 0 :=
    eventually_ne_of_analytic (fun s hs => contDiffAt_const.inner ℝ (hT s hs i₀))
      (hG.eventually_ne hF)
  have hU1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), Y s ∈ U := by
    refine Tendsto.eventually (f := fun s : ℝ => s • pos X i₀) ?_ (eventually_setTag hU hX i₀)
    exact ((by fun_prop : Continuous fun s : ℝ => s • pos X i₀).tendsto' 1 _
      (one_smul _ _)).mono_left nhdsWithin_le_nhds
  have h0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < s := nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
  have hN' := eventually_all.2 fun i => eventually_imp_distrib_left.2 (hN i)
  have hP' := eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_imp_distrib_left.2 (hP i j)
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := (hI.and (hU1.and (h0.and (hN'.and hP')))).exists
  refine ⟨Y s, h2, isGoodPoint_of_ne ?_ (fun i hi => sub_ne_zero.1 (h4 i hi))
    fun i j hij => sub_ne_zero.1 (h5 i j hij)⟩
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h6 : b = 0 := by
    have := congrArg (inner ℝ w) hab
    rw [inner_add_right, hi, inner_smul_right, inner_smul_right, inner_smul_right, hw, mul_zero,
      mul_zero, zero_add, inner_zero_right] at this
    exact (mul_eq_zero.1 this).resolve_right h1
  rw [h6, zero_smul, add_zero, hi, smul_smul] at hab
  have h7 := (smul_eq_zero.1 hab).resolve_right (hsep.1 i₀)
  exact ⟨(mul_eq_zero.1 h7).resolve_right h3.ne', h6⟩

/-- **Every open set of configurations of two or more tags contains a good point.** -/
theorem exists_isGoodPoint {U : Set (Config k)} (hU : IsOpen U) (hne : U.Nonempty)
    (hsep : ∀ X ∈ U, IsSeparated X) (hk : 2 ≤ k) (β : ℝ) :
    ∃ X ∈ U, ∃ i₀, IsGoodPoint (pos X) (tagForce β X) i₀ := by
  have hscale : ∀ {W : Set (Config k)}, IsOpen W → ∀ X ∈ W, ∀ i,
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ setTag X i (t • pos X i) ∈ W := fun {W} hW X hX i => by
    have h1 : Tendsto (fun t : ℝ => t • pos X i) (𝓝[<] 1) (𝓝 (pos X i)) :=
      ((by fun_prop : Continuous fun t : ℝ => t • pos X i).tendsto' 1 _
        (one_smul _ _)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := ((h1.eventually (eventually_setTag hW hX i)).and
      (Ioo_mem_nhdsLT one_pos)).exists
    exact ⟨t, h3.1, h3.2, h2⟩
  -- one tag is closer to the origin than the others
  obtain ⟨X₁, hX₁⟩ := hne
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ‖pos X₁ i‖
  let W : Set (Config k) := U ∩ {X | ∀ j ≠ i₀, ‖pos X i₀‖ < ‖pos X j‖}
  have hW : IsOpen W := hU.inter (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (posL i₀).continuous.norm (posL j).continuous.norm)
  obtain ⟨X₂, hX₂⟩ : W.Nonempty := by
    obtain ⟨t, h0, h1, h2⟩ := hscale hU X₁ hX₁ i₀
    refine ⟨_, h2, fun j hj => ?_⟩
    simp only [pos_setTag, ite_eq_left, ite_eq_right hj, norm_smul, Real.norm_of_nonneg h0.le]
    have := norm_pos_iff.2 ((hsep X₁ hX₁).1 i₀)
    nlinarith [hi₀ j]
  -- the force of the others does not vanish
  obtain ⟨X₃, hX₃, hF⟩ : ∃ X ∈ W, innerForce X i₀ ≠ 0 := by
    by_contra! h
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i₀ := Fintype.exists_ne_of_one_lt_card
      (by rw [Fintype.card_fin]; omega) i₀
    obtain ⟨t, h0, h1, h2⟩ := hscale hW X₂ hX₂ j
    have h3 : innerForce (setTag X₂ j (t • pos X₂ j)) i₀ - innerForce X₂ i₀ =
        ((t ^ 2)⁻¹ - 1) • unitForce (pos X₂ j) := by
      rw [innerForce, innerForce, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single j (fun l _ hl => by simp [pos_setTag, hl]) (by simp),
        ite_eq_right hj, ite_eq_right hj, pos_setTag, ite_eq_left rfl, unitForce_smul h0, sub_smul,
        one_smul]
    rw [h _ h2, h _ hX₂, sub_zero] at h3
    have h4 := (hsep X₂ hX₂.1).1 j
    rcases smul_eq_zero.1 h3.symm with h5 | h5
    · have : 1 < (t ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).2 (by nlinarith)
      linarith
    · exact (smul_ne_zero (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.2 h4))) h4) h5
  -- the closest tag is not on the line of this force
  have hFx : ∀ x, innerForce (setTag X₃ i₀ x) i₀ = innerForce X₃ i₀ := fun x =>
    Finset.sum_congr rfl fun j _ => by by_cases h : j = i₀ <;> simp [h, pos_setTag]
  obtain ⟨x, hx, hxF⟩ : ∃ x, setTag X₃ i₀ x ∈ W ∧ innerForce X₃ i₀ ∉ Submodule.span ℝ {x} := by
    by_contra! h
    have h1 : Submodule.span ℝ {innerForce X₃ i₀} = ⊤ := by
      refine Submodule.eq_top_of_nonempty_interior' _ ⟨pos X₃ i₀, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [eventually_setTag hW hX₃ i₀] with x hx
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h x hx)
      have hc0 : c ≠ 0 := fun h0 => hF (by rw [← hc, h0, zero_smul])
      exact Submodule.mem_span_singleton.2 ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
    have h2 := finrank_span_singleton (K := ℝ) hF
    rw [h1, finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨w, hw, hwF⟩ : ∃ w, inner ℝ w x = 0 ∧ inner ℝ w (innerForce X₃ i₀) ≠ 0 := by
    by_contra! h
    refine hxF ?_
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {x})]
    exact fun w hw => h w (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw)
  have hxi : pos (setTag X₃ i₀ x) i₀ = x := by simp [pos_setTag]
  obtain ⟨X, hX, h⟩ := exists_isGoodPoint_of_inner hU hx.1 (hsep _ hx.1) hx.2 (w := w)
    (by rwa [hxi]) (by rwa [hFx]) β
  exact ⟨X, hX, i₀, h⟩

end MolecularGround
