module

public import Mathlib

/-!
# Finite rank variations in an inner product space

`γ f = ∑ᵢ nᵢ ⟪φᵢ, f⟫²` is the form of a density matrix with orthonormal vectors `φᵢ` and occupations
`0 ≤ nᵢ ≤ 2` of finite sum, and `q` is a symmetric form on a space `V` of vectors that contains the
`φᵢ`. Assume that no change of `γ` of finite rank with vectors in `V` that keeps the trace and the
bounds `0 ≤ γ ≤ 2` lowers the trace of `q`.

All conclusions come from one family of changes. Let `φ` be an occupied vector, and let `a ∈ V` be
orthogonal to the vectors of occupation two. The change

`t (|a⟩⟨φ| + |φ⟩⟨a|) + s (|a⟩⟨a| - ‖a‖² |φ⟩⟨φ|)`

keeps the trace if `t = 0` or `a ⊥ φ`, and it keeps the bounds if `s` and `t² / s` are small, since
the occupations below two stay away from two. With `s` proportional to `t²` this gives `q a φ = 0`
for `a ⊥ φ`. With `t = 0` it gives `q φ φ ‖a‖² ≤ q a a`.
A rotation of the vectors of occupation two, which does not change `γ`, makes `q` diagonal on them.
The equations and the lower bound follow (`IsFiniteRankMinimizer.equations`).
-/

open Filter Topology
open scoped InnerProductSpace

public section

namespace MolecularGround

/-- A quadratic form in two variables is nonnegative if its determinant is. -/
lemma add_two_mul_nonneg {p r b : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (h : b ^ 2 ≤ p * r) :
    0 ≤ p + 2 * b + r := by
  nlinarith [abs_le_of_sq_le_sq' (show (2 * b) ^ 2 ≤ (p + r) ^ 2 by nlinarith [sq_nonneg (p - r)])
    (add_nonneg hp hr)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The occupations below two stay away from two. -/
lemma exists_occupation_gap {n : ℕ → ℝ} (hs : Summable n) (h2 : ∀ i, n i ≤ 2) {F : Finset ℕ}
    (hF : ∀ i, i ∈ F ↔ n i = 2) : ∃ c, 0 ≤ c ∧ c < 2 ∧ ∀ i ∉ F, n i ≤ c := by
  have hfin : {i | ¬ n i < 1}.Finite :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
  rcases (hfin.toFinset \ F).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos.le, one_lt_two, fun i hi => ?_⟩
    by_contra hlt
    refine Finset.notMem_empty i (h ▸ Finset.mem_sdiff.2 ⟨hfin.mem_toFinset.2 ?_, hi⟩)
    exact fun h1 => hlt h1.le
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ n h
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hj hmax
    refine ⟨n j, by linarith, lt_of_le_of_ne (h2 j) fun h => hj.2 ((hF j).2 h), fun i hi => ?_⟩
    by_cases h1 : 1 ≤ n i
    · exact hmax i ⟨h1, hi⟩
    · linarith

/-- Bessel's inequality for the occupied vectors. -/
lemma sum_inner_sq_le {n : ℕ → ℝ} {e : ℕ → H}
    (he : ∀ i j, n i ≠ 0 → n j ≠ 0 → ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) {u : Finset ℕ}
    (hu : ∀ i ∈ u, n i ≠ 0) (f : H) : ∑ i ∈ u, ⟪e i, f⟫_ℝ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hv : Orthonormal ℝ fun i : u => e i := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    rw [he i j (hu i i.2) (hu j j.2)]
    simp only [Subtype.ext_iff]
  rw [← Finset.sum_coe_sort]
  simpa only [Real.norm_eq_abs, sq_abs] using hv.sum_inner_products_le f (s := Finset.univ)

/-- The form of the density matrix is below `2 ‖f‖²`, with a gap on the vectors that are orthogonal
to the vectors of occupation two. -/
lemma exists_form_gap {n : ℕ → ℝ} {e : ℕ → H} {F : Finset ℕ} (h0 : ∀ i, 0 ≤ n i)
    (h2 : ∀ i, n i ≤ 2) (hs : Summable n) (hF : ∀ i, i ∈ F ↔ n i = 2)
    (he : ∀ i j, n i ≠ 0 → n j ≠ 0 → ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) :
    ∃ δ > 0, ∀ f, Summable (fun i => n i * ⟪e i, f⟫_ℝ ^ 2) ∧
      ∑' i, n i * ⟪e i, f⟫_ℝ ^ 2 ≤
        2 * ‖f‖ ^ 2 - δ * (‖f‖ ^ 2 - ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2) := by
  obtain ⟨c, hc0, hc2, hc⟩ := exists_occupation_gap hs h2 hF
  refine ⟨2 - c, by linarith, fun f => ?_⟩
  have hnn : 0 ≤ fun i => n i * ⟪e i, f⟫_ℝ ^ 2 := fun i => mul_nonneg (h0 i) (sq_nonneg _)
  have key : ∀ u : Finset ℕ, ∑ i ∈ u, n i * ⟪e i, f⟫_ℝ ^ 2 ≤
      2 * ‖f‖ ^ 2 - (2 - c) * (‖f‖ ^ 2 - ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2) := by
    intro u
    let w := (u \ F).filter fun i => n i ≠ 0
    have h1 : ∑ i ∈ u, n i * ⟪e i, f⟫_ℝ ^ 2 ≤ ∑ i ∈ F ∪ w, n i * ⟪e i, f⟫_ℝ ^ 2 := by
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hnn i
      simp only [Finset.mem_filter, mul_ne_zero_iff] at hi
      by_cases hiF : i ∈ F <;> simp [w, hiF, hi.1, hi.2.1]
    have hdisj : Disjoint F w :=
      Finset.disjoint_left.2 fun i hi hw => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hw).1).2 hi
    have hocc : ∀ i ∈ F ∪ w, n i ≠ 0 := fun i hi =>
      (Finset.mem_union.1 hi).elim (fun h => by rw [(hF i).1 h]; norm_num)
        fun h => (Finset.mem_filter.1 h).2
    have h3 := sum_inner_sq_le he hocc f
    rw [Finset.sum_union hdisj] at h1 h3
    have h4 : ∑ i ∈ F, n i * ⟪e i, f⟫_ℝ ^ 2 = 2 * ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(hF i).1 hi]
    have h5 : ∑ i ∈ w, n i * ⟪e i, f⟫_ℝ ^ 2 ≤ c * ∑ i ∈ w, ⟪e i, f⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (hc i (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).2) (sq_nonneg _)
    nlinarith
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩

/-- Cauchy–Schwarz for a vector `a` that is orthogonal to the vectors in `F`. -/
lemma inner_sq_le_of_orthogonal {e : ℕ → H} {F : Finset ℕ}
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) {a : H}
    (ha : ∀ i ∈ F, ⟪e i, a⟫_ℝ = 0) (f : H) :
    ⟪a, f⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * (‖f‖ ^ 2 - ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2) := by
  let p := ∑ i ∈ F, ⟪e i, f⟫_ℝ • e i
  have h1 : ⟪a, p⟫_ℝ = 0 := by
    simp only [p, inner_sum, inner_smul_right]
    exact Finset.sum_eq_zero fun i hi => by
      rw [real_inner_comm (e i) a, ha i hi, mul_zero]
  have h2 : ⟪f, p⟫_ℝ = ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2 := by
    simp only [p, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm f, sq]
  have h3 : ⟪p, p⟫_ℝ = ∑ i ∈ F, ⟪e i, f⟫_ℝ ^ 2 := by
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hij => by
      rw [he j hj i hi, ite_eq_right hij, mul_zero], he i hi i hi, ite_eq_left rfl, mul_one,
      sq, RCLike.conj_to_real]
  have h4 := real_inner_mul_inner_self_le a (f - p)
  rw [inner_sub_right, h1, sub_zero, real_inner_sub_sub_self, h2, h3, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h4
  nlinarith

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Orthonormal vectors `φᵢ` with occupations `nᵢ`, seen in the space `H` through `J`, and a form
`q` whose trace no admissible change of finite rank lowers. `F` is the set of the vectors of
occupation two. -/
structure IsFiniteRankMinimizer (J : V →ₗ[ℝ] H) (φ : ℕ → V) (n : ℕ → ℝ) (F : Finset ℕ)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ n i
  le_two : ∀ i, n i ≤ 2
  summable : Summable n
  mem_iff : ∀ i, i ∈ F ↔ n i = 2
  orthonormal : ∀ i j, n i ≠ 0 → n j ≠ 0 → ⟪J (φ i), J (φ j)⟫_ℝ = if i = j then 1 else 0
  symm : ∀ a b, q a b = q b a
  minimal : ∀ (m : ℕ) (a b : Fin m → V), ∑ k, ⟪J (a k), J (b k)⟫_ℝ = 0 →
    (∀ f, ∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2 + 2 * ∑ k, ⟪J (a k), f⟫_ℝ * ⟪J (b k), f⟫_ℝ ∈
      Set.Icc 0 (2 * ‖f‖ ^ 2)) → 0 ≤ ∑ k, q (a k) (b k)

namespace IsFiniteRankMinimizer

variable {J : V →ₗ[ℝ] H} {φ : ℕ → V} {n : ℕ → ℝ} {F : Finset ℕ} {q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma ne_zero (h : IsFiniteRankMinimizer J φ n F q) {i : ℕ} (hi : i ∈ F) : n i ≠ 0 := by
  rw [(h.mem_iff i).1 hi]; norm_num

/-- The change `t (|a⟩⟨φᵢ| + |φᵢ⟩⟨a|) + s (|a⟩⟨a| - ‖a‖² |φᵢ⟩⟨φᵢ|)` is admissible if `s` and
`t² / s` are small. -/
lemma variation (h : IsFiniteRankMinimizer J φ n F q) {i : ℕ} (hi : n i ≠ 0) :
    ∃ m > 0, ∀ a, (∀ j ∈ F, ⟪J (φ j), J a⟫_ℝ = 0) → ∀ t s : ℝ, 0 ≤ s →
      t * ⟪J a, J (φ i)⟫_ℝ = 0 → t ^ 2 ≤ s * m → s * ‖J a‖ ^ 2 ≤ m →
      0 ≤ 2 * t * q a (φ i) + s * (q a a - ‖J a‖ ^ 2 * q (φ i) (φ i)) := by
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_form_gap h.nonneg h.le_two h.summable h.mem_iff h.orthonormal
  have hni : 0 < n i := (h.nonneg i).lt_of_ne' hi
  refine ⟨min δ (n i) / 2, by positivity, fun a ha t s hs ht hts hsa => ?_⟩
  have hm1 := min_le_left δ (n i)
  have hm2 := min_le_right δ (n i)
  have hm0 : 0 < min δ (n i) := lt_min hδ hni
  generalize min δ (n i) = m at *
  have hφ : ‖J (φ i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h.orthonormal i i hi hi, ite_eq_left rfl]
  have := h.minimal 2 ![a, φ i] ![t • φ i + (s / 2) • a, (-(s / 2 * ‖J a‖ ^ 2)) • φ i] ?_ ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul] at this
    linarith
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ht, hφ]
    ring
  · intro f
    obtain ⟨hsum, hle⟩ := hgap f
    have hge : n i * ⟪J (φ i), f⟫_ℝ ^ 2 ≤ _ := hsum.le_tsum i fun j _ =>
      mul_nonneg (h.nonneg j) (sq_nonneg _)
    have hR := sub_nonneg.2 (sum_inner_sq_le h.orthonormal (fun i => h.ne_zero) f)
    have hcs := inner_sq_le_of_orthogonal
      (fun i hi j hj => h.orthonormal i j (h.ne_zero hi) (h.ne_zero hj)) ha f
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    generalize ∑' i, n i * ⟪J (φ i), f⟫_ℝ ^ 2 = G at *
    generalize ‖f‖ ^ 2 - ∑ i ∈ F, ⟪J (φ i), f⟫_ℝ ^ 2 = R at *
    generalize ⟪J (φ i), f⟫_ℝ = y at *
    generalize ⟪J a, f⟫_ℝ = z at *
    have hA : 0 ≤ ‖J a‖ ^ 2 := sq_nonneg _
    generalize ‖J a‖ ^ 2 = A at *
    have hz : s * z ^ 2 ≤ m / 2 * R := by
      calc s * z ^ 2 ≤ s * (A * R) := by gcongr
        _ = s * A * R := by ring
        _ ≤ m / 2 * R := by gcongr
    have hδR : m * R ≤ δ * R := by gcongr
    have hmR : 0 ≤ m * R := by positivity
    constructor
    · have h1 := add_two_mul_nonneg (p := s * z ^ 2) (r := (n i - s * A) * y ^ 2) (b := t * y * z)
        (by positivity) (mul_nonneg (by linarith) (sq_nonneg _)) ?_
      · linarith
      · calc (t * y * z) ^ 2 = t ^ 2 * (y ^ 2 * z ^ 2) := by ring
          _ ≤ s * (m / 2) * (y ^ 2 * z ^ 2) := by gcongr
          _ ≤ s * (n i - s * A) * (y ^ 2 * z ^ 2) := by gcongr; linarith
          _ = _ := by ring
    · have h1 := add_two_mul_nonneg (p := s * A * y ^ 2) (r := δ * R - s * z ^ 2)
        (b := -(t * y * z)) (by positivity) (by linarith) ?_
      · linarith
      · calc (-(t * y * z)) ^ 2 = t ^ 2 * (y ^ 2 * z ^ 2) := by ring
          _ ≤ s * (m / 2) * (y ^ 2 * (A * R)) := by gcongr
          _ = s * A * y ^ 2 * (m / 2 * R) := by ring
          _ ≤ s * A * y ^ 2 * (δ * R - s * z ^ 2) := by gcongr; linarith

/-- `q a φᵢ = 0` for an occupied `φᵢ` and a vector `a` that is orthogonal to `φᵢ` and to the vectors
of occupation two. -/
lemma eq_zero_of_orthogonal (h : IsFiniteRankMinimizer J φ n F q) {i : ℕ} (hi : n i ≠ 0) {a : V}
    (ha : ∀ j ∈ F, ⟪J (φ j), J a⟫_ℝ = 0) (hai : ⟪J a, J (φ i)⟫_ℝ = 0) : q a (φ i) = 0 := by
  obtain ⟨m, hm, hvar⟩ := h.variation hi
  let X := q a a - ‖J a‖ ^ 2 * q (φ i) (φ i)
  have hmin : IsLocalMin (fun t : ℝ => 2 * t * q a (φ i) + t ^ 2 / m * X) 0 := by
    have hc : Tendsto (fun t : ℝ => t ^ 2 / m * ‖J a‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t ^ 2 / m * ‖J a‖ ^ 2 := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually (ge_mem_nhds hm)] with t ht
    have := hvar a ha t (t ^ 2 / m) (by positivity) (by rw [hai, mul_zero])
      (div_mul_cancel₀ _ hm.ne').ge ht
    simpa using this
  have hd : HasDerivAt (fun t : ℝ => 2 * t * q a (φ i) + t ^ 2 / m * X) (2 * q a (φ i)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (q a (φ i))).add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).div_const m).mul_const X)
    simpa [Pi.add_def] using h1
  linarith [hmin.hasDerivAt_eq_zero hd]

/-- `q φᵢ φᵢ ‖a‖² ≤ q a a` for an occupied `φᵢ` and a vector `a` that is orthogonal to the vectors
of occupation two. -/
lemma energy_mul_le (h : IsFiniteRankMinimizer J φ n F q) {i : ℕ} (hi : n i ≠ 0) {a : V}
    (ha : ∀ j ∈ F, ⟪J (φ j), J a⟫_ℝ = 0) : q (φ i) (φ i) * ‖J a‖ ^ 2 ≤ q a a := by
  obtain ⟨m, hm, hvar⟩ := h.variation hi
  have hA : 0 ≤ ‖J a‖ ^ 2 := sq_nonneg _
  have hs : 0 < m / (‖J a‖ ^ 2 + 1) := by positivity
  have := hvar a ha 0 _ hs.le (zero_mul _) (by rw [zero_pow two_ne_zero]; positivity) (by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith)
  rw [mul_zero, zero_mul, zero_add] at this
  linarith [nonneg_of_mul_nonneg_right this hs]

/-- **The equations and the lower bound.** If `q` is diagonal on the vectors of occupation two, all
occupied vectors satisfy an eigenvalue equation for `q`. The vectors with occupations between zero
and two have the largest eigenvalue `μ`, and `q` is at least `μ` on the vectors that are orthogonal
to those of occupation two. -/
theorem equations (h : IsFiniteRankMinimizer J φ n F q) (hne : ∃ i, n i ≠ 0)
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → q (φ i) (φ j) = 0) :
    ∃ μ, (∀ i, n i ≠ 0 → q (φ i) (φ i) ≤ μ ∧ (i ∉ F → q (φ i) (φ i) = μ)) ∧
      (∀ i, n i ≠ 0 → ∀ a, q a (φ i) = q (φ i) (φ i) * ⟪J a, J (φ i)⟫_ℝ) ∧
      ∀ a, μ * ‖J a‖ ^ 2 + ∑ i ∈ F, (q (φ i) (φ i) - μ) * ⟪J a, J (φ i)⟫_ℝ ^ 2 ≤ q a a := by
  have hle : ∀ i p, n i ≠ 0 → n p ≠ 0 → p ∉ F → q (φ i) (φ i) ≤ q (φ p) (φ p) := by
    intro i p hi hp hpF
    have := h.energy_mul_le hi (a := φ p) fun j hj => by
      rw [h.orthonormal j p (h.ne_zero hj) hp, ite_eq_right (ne_of_mem_of_not_mem hj hpF)]
    rwa [← real_inner_self_eq_norm_sq, h.orthonormal p p hp hp, ite_eq_left rfl, mul_one] at this
  obtain ⟨p, hp, hmax⟩ : ∃ p, n p ≠ 0 ∧ ∀ i, n i ≠ 0 →
      q (φ i) (φ i) ≤ q (φ p) (φ p) ∧ (i ∉ F → q (φ i) (φ i) = q (φ p) (φ p)) := by
    by_cases hP : ∃ p, n p ≠ 0 ∧ p ∉ F
    · obtain ⟨p, hp, hpF⟩ := hP
      exact ⟨p, hp, fun i hi => ⟨hle i p hi hp hpF, fun hiF =>
        (hle i p hi hp hpF).antisymm (hle p i hp hi hiF)⟩⟩
    · push Not at hP
      obtain ⟨p, hpF, hmax⟩ :=
        F.exists_max_image (fun i => q (φ i) (φ i)) (hne.imp fun i hi => hP i hi)
      exact ⟨p, h.ne_zero hpF, fun i hi => ⟨hmax i (hP i hi), fun hiF => absurd (hP i hi) hiF⟩⟩
  -- `r a` is the part of `a` that is orthogonal to the vectors of occupation two
  let c := fun (a : V) i => ⟪J a, J (φ i)⟫_ℝ
  let r := fun a => a - ∑ j ∈ F, c a j • φ j
  have hr : ∀ a, ∀ i, n i ≠ 0 → ⟪J (r a), J (φ i)⟫_ℝ = if i ∈ F then 0 else c a i := by
    intro a i hi
    simp only [r, map_sub, map_sum, map_smul, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_congr rfl fun j hj => by rw [h.orthonormal j i (h.ne_zero hj) hi]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs <;> simp [c]
  have hrF : ∀ a, ∀ j ∈ F, ⟪J (φ j), J (r a)⟫_ℝ = 0 := fun a j hj => by
    rw [real_inner_comm, hr a j (h.ne_zero hj), ite_eq_left hj]
  have hqF : ∀ a, ∀ j ∈ F, q (r a) (φ j) = 0 := fun a j hj =>
    h.eq_zero_of_orthogonal (h.ne_zero hj) (hrF a) (by rw [hr a j (h.ne_zero hj), ite_eq_left hj])
  have heq : ∀ i, n i ≠ 0 → ∀ a, q a (φ i) = q (φ i) (φ i) * c a i := by
    intro i hi a
    have h1 : q a (φ i) = q (r a) (φ i) + ∑ j ∈ F, c a j * q (φ j) (φ i) := by
      simp [r, LinearMap.sub_apply, LinearMap.sum_apply]
    by_cases hiF : i ∈ F
    · rw [h1, hqF a i hiF, zero_add, Finset.sum_eq_single_of_mem i hiF fun j hj hij => by
        rw [hd j hj i hiF hij, mul_zero], mul_comm]
    · have hφ : ∀ j ∈ F, ⟪J (φ j), J (φ i)⟫_ℝ = 0 := fun j hj => by
        rw [h.orthonormal j i (h.ne_zero hj) hi, ite_eq_right (ne_of_mem_of_not_mem hj hiF)]
      have h2 := h.eq_zero_of_orthogonal hi (a := r a - c a i • φ i)
        (fun j hj => by
          rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hrF a j hj, hφ j hj, mul_zero,
            sub_zero])
        (by rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, hr a i hi,
          h.orthonormal i i hi hi, ite_eq_right hiF, ite_eq_left rfl, mul_one, sub_self])
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        sub_eq_zero] at h2
      rw [h1, h2, Finset.sum_eq_zero fun j hj => by
        rw [h.symm, h.eq_zero_of_orthogonal (h.ne_zero hj) hφ
          (by rw [real_inner_comm, hφ j hj]), mul_zero], add_zero, mul_comm]
  refine ⟨q (φ p) (φ p), hmax, heq, fun a => ?_⟩
  have h1 : ‖J (r a)‖ ^ 2 = ‖J a‖ ^ 2 - ∑ j ∈ F, c a j ^ 2 := by
    have h : ⟪J (r a), J (r a)⟫_ℝ = ⟪J a, J (r a)⟫_ℝ - ∑ j ∈ F, c a j * ⟪J (φ j), J (r a)⟫_ℝ := by
      simp only [r, map_sub, map_sum, map_smul, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [← real_inner_self_eq_norm_sq, h, Finset.sum_eq_zero fun j hj => by
      rw [hrF a j hj, mul_zero]]
    simp [r, c, inner_sub_right, inner_sum, inner_smul_right, sq]
  have h2 : q (r a) (r a) = q a a - ∑ j ∈ F, q (φ j) (φ j) * c a j ^ 2 := by
    have h2 : q (r a) (r a) = q (r a) a - ∑ j ∈ F, c a j * q (r a) (φ j) := by
      simp only [r, map_sub, map_sum, map_smul, smul_eq_mul]
    have h3 : q (r a) a = q a a - ∑ j ∈ F, c a j * q (φ j) a := by
      simp only [r, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
    rw [h2, Finset.sum_eq_zero fun j hj => by rw [hqF a j hj, mul_zero], sub_zero, h3]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h.symm, heq j (h.ne_zero hj)]
    ring
  have h3 := h.energy_mul_le hp (hrF a)
  rw [h1, h2] at h3
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

end IsFiniteRankMinimizer

/-! ### Rotations of the vectors of occupation two -/

/-- The vectors `φᵢ` with `i ∈ F` replaced by the combinations `∑ⱼ Uᵢⱼ φⱼ`. -/
def rotate (F : Finset ℕ) (U : Matrix F F ℝ) (φ : ℕ → V) (i : ℕ) : V :=
  if h : i ∈ F then ∑ j : F, U ⟨i, h⟩ j • φ j else φ i

section rotate

variable {F : Finset ℕ} {U : Matrix F F ℝ} {φ : ℕ → V}

lemma rotate_mem (i : F) : rotate F U φ i = ∑ j : F, U i j • φ j := by
  simp only [rotate, i.2, dite_true]

lemma rotate_notMem {i : ℕ} (hi : i ∉ F) : rotate F U φ i = φ i := by
  simp only [rotate, hi, dite_false]

/-- The matrix of a bilinear form in the rotated vectors. -/
lemma of_bilin_rotate (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Matrix.of (fun i j : F => B (rotate F U φ i) (rotate F U φ j)) =
      U * Matrix.of (fun i j : F => B (φ i) (φ j)) * U.transpose := by
  ext i j
  simp only [Matrix.of_apply, rotate_mem, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- A rotation keeps the sum of the squares of a linear form. -/
lemma sum_sq_rotate (hU : U * U.transpose = 1) (L : V →ₗ[ℝ] ℝ) :
    ∑ i ∈ F, L (rotate F U φ i) ^ 2 = ∑ i ∈ F, L (φ i) ^ 2 := by
  let x := fun i : F => L (φ i)
  have h1 : ∀ i : F, L (rotate F U φ i) = U.mulVec x i := fun i => by
    simp [rotate_mem, x, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort F]
  calc ∑ i : F, L (rotate F U φ i) ^ 2 = U.mulVec x ⬝ᵥ U.mulVec x := by simp [h1, dotProduct, sq]
    _ = x ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, mul_eq_one_comm.1 hU, Matrix.vecMul_one]
    _ = _ := by simp [x, dotProduct, sq]

end rotate

namespace IsFiniteRankMinimizer

variable {J : V →ₗ[ℝ] H} {φ : ℕ → V} {n : ℕ → ℝ} {F : Finset ℕ} {q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

/-- A rotation of the vectors of occupation two does not change the density matrix. -/
lemma rotated (h : IsFiniteRankMinimizer J φ n F q) {U : Matrix F F ℝ} (hU : U * U.transpose = 1) :
    IsFiniteRankMinimizer J (rotate F U φ) n F q := by
  have hF : ∀ i ∈ F, ∀ j ∉ F, n j ≠ 0 → ⟪J (rotate F U φ i), J (φ j)⟫_ℝ = 0 := by
    intro i hi j hj hnj
    simp only [rotate_mem ⟨i, hi⟩, map_sum, map_smul, sum_inner, real_inner_smul_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [h.orthonormal k j (h.ne_zero k.2) hnj, ite_eq_right (ne_of_mem_of_not_mem k.2 hj),
        mul_zero]
  have ho : ∀ i j, n i ≠ 0 → n j ≠ 0 →
      ⟪J (rotate F U φ i), J (rotate F U φ j)⟫_ℝ =
        if i = j then 1 else 0 := by
    intro i j hi hj
    by_cases hiF : i ∈ F <;> by_cases hjF : j ∈ F
    · have h1 := of_bilin_rotate (U := U) (φ := φ) (((innerₗ H).compl₂ J).comp J)
      have h2 : Matrix.of (fun i j : F => ((innerₗ H).compl₂ J).comp J (φ i) (φ j)) = 1 := by
        ext i j
        refine (h.orthonormal i j (h.ne_zero i.2) (h.ne_zero j.2)).trans ?_
        simp only [Matrix.one_apply, Subtype.ext_iff]
      rw [h2, mul_one, hU] at h1
      simpa [Matrix.one_apply] using congr_fun₂ h1 ⟨i, hiF⟩ ⟨j, hjF⟩
    · rw [rotate_notMem hjF, hF i hiF j hjF hj, ite_eq_right (ne_of_mem_of_not_mem hiF hjF)]
    · rw [rotate_notMem hiF, real_inner_comm, hF j hjF i hiF hi,
        ite_eq_right (ne_of_mem_of_not_mem hjF hiF).symm]
    · rw [rotate_notMem hiF, rotate_notMem hjF, h.orthonormal i j hi hj]
  refine { h with orthonormal := ho, minimal := fun m a b hab hadm => h.minimal m a b hab ?_ }
  intro f
  obtain ⟨_, _, h1⟩ := exists_form_gap h.nonneg h.le_two h.summable h.mem_iff h.orthonormal
  obtain ⟨_, _, h2⟩ := exists_form_gap h.nonneg h.le_two h.summable h.mem_iff ho
  convert hadm f using 2
  rw [← (h1 f).1.sum_add_tsum_subtype_compl F, ← (h2 f).1.sum_add_tsum_subtype_compl F]
  congr 1
  · have h3 := sum_sq_rotate (φ := φ) hU ((innerₗ H f).comp J)
    simp only [LinearMap.comp_apply, innerₗ_apply_apply, real_inner_comm _ f] at h3
    have h4 : ∀ g : ℕ → ℝ, ∑ i ∈ F, n i * g i = 2 * ∑ i ∈ F, g i := fun g => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(h.mem_iff i).1 hi]
    rw [h4, h4, h3]
  · exact tsum_congr fun i => by rw [rotate_notMem i.2]

/-- Some rotation of the vectors of occupation two makes `q` diagonal on them. -/
lemma exists_diagonal (h : IsFiniteRankMinimizer J φ n F q) :
    ∃ U : Matrix F F ℝ, U * U.transpose = 1 ∧ ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      q (rotate F U φ i) (rotate F U φ j) = 0 := by
  let A : Matrix F F ℝ := Matrix.of fun i j => q (φ i) (φ j)
  have hA : A.IsHermitian := by
    ext i j
    simp [A, h.symm (φ i)]
  let W : Matrix F F ℝ := hA.eigenvectorUnitary
  have hW : W.transpose * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hd := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  refine ⟨W.transpose, by rwa [Matrix.transpose_transpose], fun i hi j hj hij => ?_⟩
  have h1 := of_bilin_rotate (U := W.transpose) (φ := φ) q
  rw [Matrix.transpose_transpose] at h1
  have h2 := congr_fun₂ (h1.trans hd) ⟨i, hi⟩ ⟨j, hj⟩
  rwa [Matrix.of_apply, Matrix.diagonal_apply_ne _ (by simpa using hij)] at h2

end IsFiniteRankMinimizer

end MolecularGround
