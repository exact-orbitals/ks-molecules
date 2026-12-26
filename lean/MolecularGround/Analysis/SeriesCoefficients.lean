module

public import MolecularGround.Analysis.Densities
public import MolecularGround.Analysis.Series

/-!
# The coefficients of a series

A polynomial in `l` with coefficients `(∫ a c) v` is a finite sum `∑ⱼ (∫ a gⱼ(l, ·)) zⱼ` with
linearly independent vectors `zⱼ` in the span of its values (`regularLog.exists_basis`). If a
family satisfies `Z(l + s, a) = Z(l, a_s)` with the dilated test function `a_s`, then the
coefficient of `e^{tl}` in its series has densities with
`gⱼ(l, X) = |X|ᵗ gⱼ(l + log |X|, X/|X|)` (`HasSeries.density_homogeneous`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {𝒞 : Set (EuclideanSpace ℝ ι)}
  {H : Type*} [AddCommGroup H] [Module ℂ H] {S : WeightScale H}

namespace regularLog

/-- The density of a scalar polynomial. -/
lemma exists_scalar_density {Φ : ℝ → OpenTest 𝒞 → ℂ} (h𝒞 : IsOpen 𝒞) (h : Φ ∈ regularLog 𝒞 ℂ) :
    ∃ (N : ℕ) (c : ℕ → EuclideanSpace ℝ ι → ℂ), (∀ p, ContDiffOn ℝ ∞ (c p) 𝒞) ∧
      (∀ p ≥ N, c p = 0) ∧
      ∀ l a, Φ l a = ∫ x, a x • ∑ p ∈ Finset.range N, (l ^ p : ℝ) • c p x := by
  refine induction (P := fun Φ => ∃ (N : ℕ) (c : ℕ → EuclideanSpace ℝ ι → ℂ),
    (∀ p, ContDiffOn ℝ ∞ (c p) 𝒞) ∧ (∀ p ≥ N, c p = 0) ∧
      ∀ l a, Φ l a = ∫ x, a x • ∑ p ∈ Finset.range N, (l ^ p : ℝ) • c p x)
    (fun p c v hc => ?_) ⟨0, 0, fun _ => contDiffOn_const, fun _ _ => rfl, fun l a => by simp⟩
    (fun Φ Ψ h1 h2 => ?_) h
  · refine ⟨p + 1, fun q x => if q = p then c x * v else 0, fun q => ?_, fun q hq => ?_,
      fun l a => ?_⟩
    · by_cases hq : q = p
      · simpa only [hq, ite_true] using hc.mul contDiffOn_const
      · simpa only [hq, ite_false] using contDiffOn_const
    · ext x
      have h1 : q ≠ p := by omega
      simp [h1]
    · rw [logTerm, smul_eq_mul, mul_assoc, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq])
        (fun hp => absurd (Finset.mem_range.2 (Nat.lt_succ_self p)) hp)]
      simp only [ite_true, Complex.real_smul]
      ring
  · obtain ⟨N, c, hc, hN, h1⟩ := h1
    obtain ⟨N', c', hc', hN', h2⟩ := h2
    refine ⟨max N N', c + c', fun p => (hc p).add (hc' p), fun p hp => ?_, fun l a => ?_⟩
    · rw [Pi.add_apply, hN p ((le_max_left _ _).trans hp), hN' p ((le_max_right _ _).trans hp),
        add_zero]
    · have h3 : ∀ (N N' : ℕ) (c : ℕ → EuclideanSpace ℝ ι → ℂ) x, N ≤ N' → (∀ p ≥ N, c p = 0) →
          ∑ p ∈ Finset.range N, (l ^ p : ℝ) • c p x = ∑ p ∈ Finset.range N', (l ^ p : ℝ) • c p x :=
        fun N N' c x hN hc => Finset.sum_subset (Finset.range_mono hN) fun p _ hp => by
          rw [hc p (by simpa using hp), Pi.zero_apply, smul_zero]
      have h4 : ∀ (N : ℕ) (c : ℕ → EuclideanSpace ℝ ι → ℂ), (∀ p, ContDiffOn ℝ ∞ (c p) 𝒞) →
          Integrable fun x => a x • ∑ p ∈ Finset.range N, (l ^ p : ℝ) • c p x := fun N c hc =>
        a.integrable_smul h𝒞 (continuousOn_finsetSum _ fun p _ =>
          (hc p).continuousOn.const_smul (l ^ p : ℝ))
      rw [Pi.add_apply, Pi.add_apply, h1, h2, ← integral_add (h4 _ _ hc) (h4 _ _ hc')]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [h3 N _ c x (le_max_left _ _) hN, h3 N' _ c' x (le_max_right _ _) hN', ← smul_add,
        ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, smul_add]

/-- The values lie in a space of finite dimension. -/
lemma exists_finiteDimensional {Φ : ℝ → OpenTest 𝒞 → H} (h : Φ ∈ regularLog 𝒞 H) :
    ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ ∀ l a, Φ l a ∈ W := by
  refine induction (P := fun Φ => ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ ∀ l a, Φ l a ∈ W)
    (fun p c v _ => ⟨Submodule.span ℂ {v}, inferInstance, fun l a =>
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩)
    ⟨⊥, inferInstance, fun _ _ => Submodule.zero_mem _⟩ (fun Φ Ψ h1 h2 => ?_) h
  obtain ⟨W, _, h1⟩ := h1
  obtain ⟨W', _, h2⟩ := h2
  exact ⟨W ⊔ W', inferInstance, fun l a => Submodule.add_mem _
    ((le_sup_left : W ≤ W ⊔ W') (h1 l a)) ((le_sup_right : W' ≤ W ⊔ W') (h2 l a))⟩

/-- **Coefficients with linearly independent vectors.** -/
theorem exists_basis [DecidableEq ι] {Φ : ℝ → OpenTest 𝒞 → H} (h𝒞 : IsOpen 𝒞)
    (h : Φ ∈ regularLog 𝒞 H) :
    ∃ (J N : ℕ) (z : Fin J → H) (c : Fin J → Fin (N + 1) → EuclideanSpace ℝ ι → ℂ),
      LinearIndependent ℂ z ∧ (∀ P : Submodule ℂ H, (∀ l a, Φ l a ∈ P) → ∀ j, z j ∈ P) ∧
      (∀ j p, ContDiffOn ℝ ∞ (c j p) 𝒞) ∧
      ∀ l a, Φ l a = ∑ j, (∫ x, a x • ∑ p : Fin (N + 1), (l ^ (p : ℕ) : ℝ) • c j p x) • z j := by
  obtain ⟨W, _, hW⟩ := exists_finiteDimensional h
  let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun p : ℝ × OpenTest 𝒞 => Φ p.1 p.2)
  have hV : ∀ l a, Φ l a ∈ V := fun l a => Submodule.subset_span ⟨(l, a), rfl⟩
  have hVW : V ≤ W := Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact hW _ _)
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVW
  let b := Module.finBasis ℂ V
  choose ξ hξ using fun j => LinearMap.exists_extend (b.coord j)
  choose N c hc hN hd using fun j => exists_scalar_density h𝒞 (map h (ξ j))
  let M := ∑ j, N j
  have hM : ∀ j, N j ≤ M + 1 := fun j =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Nat.le_succ _)
  refine ⟨_, M, fun j => (b j : H), fun j p => c j p,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun P hP j => ?_, fun j p => hc j p,
    fun l a => ?_⟩
  · exact (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact hP _ _) : V ≤ P) (b j).2
  · have h1 : Φ l a = ∑ j, b.coord j ⟨Φ l a, hV l a⟩ • (b j : H) := by
      have h2 := congrArg Subtype.val (b.sum_repr ⟨Φ l a, hV l a⟩)
      rw [Submodule.coe_sum] at h2
      exact h2.symm
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    have h2 : b.coord j ⟨Φ l a, hV l a⟩ = ξ j (Φ l a) := by
      rw [← hξ j]
      rfl
    rw [h2, hd]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Fin.sum_univ_eq_sum_range (fun p => (l ^ p : ℝ) • c j p x)]
    congr 1
    exact Finset.sum_subset (Finset.range_mono (hM j)) fun p _ hp => by
      rw [hN j p (by simpa using hp), Pi.zero_apply, smul_zero]

end regularLog

/-! ## Dilations -/

/-- A sum of terms `e^{tl} l^p` of lower order vanishes. -/
lemma eq_zero_of_exp_pow_sum_le (V : ℤ → ℕ → H) (s : Finset ℤ) (n : ℕ) {w σ C : ℝ} (hw : 0 < w)
    (hs : ∀ t ∈ s, σ < t) (h : ∀ l ≥ 0, S.norm w (∑ t ∈ s, ((Real.exp (t * l) : ℝ) : ℂ) •
      ∑ p ∈ Finset.range n, ((l ^ p : ℝ) : ℂ) • V t p) ≤ ENNReal.ofReal (C * Real.exp (σ * l))) :
    ∀ t ∈ s, ∀ p ∈ Finset.range n, V t p = 0 := by
  choose u hu hu' using fun p : ℤ × ℕ => S.finite (V p.1 p.2)
  let P := s ×ˢ Finset.range n
  obtain ⟨w', hw', hw'w, hw'u⟩ : ∃ w' > 0, w' ≤ w ∧ ∀ p ∈ P, w' ≤ u p := by
    rcases P.eq_empty_or_nonempty with hP | hP
    · exact ⟨w, hw, le_rfl, by simp [hP]⟩
    · obtain ⟨p, -, hp⟩ := P.exists_min_image u hP
      exact ⟨min w (u p), lt_min hw (hu p), min_le_left _ _,
        fun q hq => (min_le_right _ _).trans (hp q hq)⟩
  intro t ht p hp
  obtain ⟨_, _, h1⟩ := mem_of_expansion_aux S.isClosedFamily_bot (fun p : ℤ × ℕ => V p.1 p.2) P w'
    hw' (fun _ => 0) (fun _ _ => Submodule.zero_mem _) (σ := σ) (C := C)
    (fun p hp => ⟨(S.mono _ (hw'u p hp)).trans_lt (hu' p), hs _ (Finset.mem_product.1 hp).1⟩)
    (fun l hl => by
      rw [zero_sub]
      refine (S.neg_le _ _).trans ((S.mono _ hw'w).trans (le_of_eq_of_le ?_ (h l hl)))
      rw [Finset.sum_product]
      refine congrArg (S.norm w) (Finset.sum_congr rfl fun t _ => ?_)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [smul_smul, Complex.ofReal_mul]) (t, p)
      (Finset.mem_product.2 ⟨ht, hp⟩)
  exact (Submodule.mem_bot ℂ).1 h1

/-- A polynomial in `l + s` is a polynomial in `l`. -/
lemma exists_pow_add_sum (V : ℕ → H) (n : ℕ) (s : ℝ) : ∃ U : ℕ → H, ∀ l : ℝ,
    ∑ p ∈ Finset.range n, (((l + s) ^ p : ℝ) : ℂ) • V p =
      ∑ p ∈ Finset.range n, ((l ^ p : ℝ) : ℂ) • U p := by
  refine ⟨fun q => ∑ p ∈ Finset.range n, ((s ^ (p - q) * (p.choose q : ℝ) : ℝ) : ℂ) • V p,
    fun l => ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [add_pow, Complex.ofReal_sum]
  refine (Finset.sum_congr rfl fun q _ => ?_).trans (Finset.sum_subset
    (f := fun q => ((l ^ q : ℝ) : ℂ) * ((s ^ (p - q) * (p.choose q : ℝ) : ℝ) : ℂ))
    (Finset.range_mono (by rw [Finset.mem_range] at hp; omega)) fun q _ hq => ?_)
  · push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hq)]
    simp

variable [DecidableEq ι]

namespace HasSeries

variable {Z : ℝ → OpenTest 𝒞 → H} {Φ : ℤ → ℝ → OpenTest 𝒞 → H}

/-- **The series for a translation in `l`.** -/
theorem shift_eq (h : HasSeries S Z Φ) {s : ℝ} (hs : 0 ≤ s) {a b : OpenTest 𝒞}
    (hZ : ∀ l ≥ 0, Z (l + s) a = Z l b) (t : ℤ) (l : ℝ) :
    ((Real.exp (t * s) : ℝ) : ℂ) • Φ t (l + s) a = Φ t l b := by
  obtain ⟨N, hN⟩ := h.bound
  by_cases htN : t ≤ N
  swap
  · rw [hN t (not_le.1 htN)]
    simp
  choose n V hV0 hV using fun t => regularLog.exists_coefficients (h.mem t)
  let I := Finset.Ioc (t - 1) N
  let M := ∑ t ∈ I, n t
  have hM : ∀ t ∈ I, ∀ l a, Φ t l a = ∑ p ∈ Finset.range M, ((l ^ p : ℝ) : ℂ) • V t p a := by
    intro t ht l a
    rw [hV]
    exact Finset.sum_subset (Finset.range_mono
      (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) ht)) fun p _ hp => by
        rw [hV0 t p (by simpa using hp), Pi.zero_apply, smul_zero]
  choose U hU using fun t => exists_pow_add_sum (fun p => V t p a) M s
  let W : ℤ → ℕ → H := fun t p => ((Real.exp (t * s) : ℝ) : ℂ) • U t p - V t p b
  have hW : ∀ t ∈ I, ∀ l, ((Real.exp (t * s) : ℝ) : ℂ) • Φ t (l + s) a - Φ t l b =
      ∑ p ∈ Finset.range M, ((l ^ p : ℝ) : ℂ) • W t p := by
    intro t ht l
    rw [hM t ht, hM t ht, hU, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_sub, smul_comm]
  obtain ⟨k, w, C, hw, hC, h1⟩ := h.order N (t - 1) hN (tsupport a ∪ tsupport b)
    (a.isCompact.union b.isCompact) (Set.union_subset a.2.2 b.2.2) (1 / 2) one_half_pos
  obtain ⟨A, hA⟩ := a.exists_derivBound k
  obtain ⟨B, hB⟩ := b.exists_derivBound k
  have hA0 := hA.nonneg
  have hB0 := hB.nonneg
  set σ : ℝ := ((t - 1 : ℤ) : ℝ) + 1 / 2 with hσ
  have h2 := eq_zero_of_exp_pow_sum_le (S := S) W I M hw (σ := σ)
    (C := C * A * Real.exp (σ * s) + C * B) (fun t' ht' => by
      have h3 : t ≤ t' := by have := (Finset.mem_Ioc.1 ht').1; omega
      have h4 : (t : ℝ) ≤ t' := by exact_mod_cast h3
      rw [hσ]
      push_cast
      linarith) fun l hl => ?_
  · have h3 : t ∈ I := Finset.mem_Ioc.2 ⟨by omega, htN⟩
    have h4 := hW t h3 l
    rw [Finset.sum_eq_zero fun p hp => by rw [h2 t h3 p hp, smul_zero]] at h4
    exact sub_eq_zero.1 h4
  · have h3 := h1 a A (fun x hx => a.eq_zero x fun h => hx (Or.inl h)) hA (l + s) (by linarith)
    have h4 := h1 b B (fun x hx => b.eq_zero x fun h => hx (Or.inr h)) hB l hl
    have h5 : ∑ t ∈ I, ((Real.exp (t * l) : ℝ) : ℂ) •
        ∑ p ∈ Finset.range M, ((l ^ p : ℝ) : ℂ) • W t p
        = -(Z (l + s) a - ∑ t ∈ I, ((Real.exp (t * (l + s)) : ℝ) : ℂ) • Φ t (l + s) a) +
          (Z l b - ∑ t ∈ I, ((Real.exp (t * l) : ℝ) : ℂ) • Φ t l b) := by
      rw [hZ l hl, neg_sub, sub_add_sub_cancel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← hW t ht, smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, mul_add]
    rw [h5]
    refine (S.add_le _ _ _).trans ((add_le_add ((S.neg_le _ _).trans h3) h4).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [mul_add, Real.exp_add]
    ring

/-- **The densities of a series that goes along with dilations.** -/
theorem density_homogeneous (h : HasSeries S Z Φ) (h𝒞 : IsOpenCone 𝒞)
    (hZ : ∀ l s a, Z (l + s) a = Z l (OpenTest.dilate h𝒞 s a)) {t : ℤ} {J : ℕ} {z : Fin J → H}
    (hz : LinearIndependent ℂ z) {g : Fin J → ℝ → EuclideanSpace ℝ ι → ℂ}
    (hg : ∀ j l, ContDiffOn ℝ ∞ (g j l) 𝒞)
    (hΦ : ∀ l a, Φ t l a = ∑ j, (∫ x, a x • g j l x) • z j) (j : Fin J) (l : ℝ)
    {X : EuclideanSpace ℝ ι} (hX : X ∈ 𝒞) :
    g j l X = (‖X‖ ^ t : ℝ) • g j (l + Real.log ‖X‖) (‖X‖⁻¹ • X) := by
  have key : ∀ s ≥ 0, ∀ l, ∀ x ∈ 𝒞, Real.exp (t * s) • g j (l + s) x = g j l (Real.exp s • x) := by
    intro s hs l x hx
    have h1 : ∀ j, ContDiffOn ℝ ∞ (fun x => g j l (Real.exp s • x)) 𝒞 := fun j =>
      (hg j l).comp (contDiff_const_smul _).contDiffOn fun x hx => h𝒞.exp_smul_mem s hx
    have h2 : ∀ (a : OpenTest 𝒞) (j : Fin J), ∫ x, (OpenTest.dilate h𝒞 s a) x • g j l x =
        ∫ x, a x • g j l (Real.exp s • x) := by
      intro a j
      have h3 := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ ι))
        (fun x => a x • g j l (Real.exp s • x)) (Real.exp (-s))
      simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h3
      simp only [OpenTest.dilate_apply, mul_smul]
      rw [integral_smul, h3, smul_smul, finrank_euclideanSpace, ← Real.exp_nat_mul, ← Real.exp_neg,
        abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      rw [show -(Fintype.card ι * s) + -(Fintype.card ι * -s) = 0 by ring, Real.exp_zero, one_smul]
    have h3 : ∀ a : OpenTest 𝒞, Real.exp (t * s) • ∫ x, a x • g j (l + s) x =
        ∫ x, a x • g j l (Real.exp s • x) := by
      intro a
      have h4 := h.shift_eq hs (fun l _ => hZ l s a) t l
      rw [hΦ, hΦ, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h4
      simp only [smul_smul, ← sub_smul] at h4
      have h5 := Fintype.linearIndependent_iff.1 hz _ h4 j
      rw [h2] at h5
      rw [← sub_eq_zero.1 h5, Complex.real_smul]
    have h4 : IsDensity (𝒞 := 𝒞) (fun a => ∫ x, a x • g j (l + s) x) (g j (l + s)) :=
      ⟨hg j _, fun _ => rfl⟩
    have h5 : IsDensity (𝒞 := 𝒞) (fun a => ∫ x, a x • g j l (Real.exp s • x))
      (fun x => g j l (Real.exp s • x)) := ⟨h1 j, fun _ => rfl⟩
    have h6 := ((h4.const_mul (Real.exp (t * s) : ℂ)).sub h𝒞.isOpen h5).eq_zero h𝒞.isOpen
      (fun a => by
        rw [← h3 a, Complex.real_smul, sub_self]) x hx
    rw [Complex.real_smul]
    exact sub_eq_zero.1 h6
  have hr : 0 < ‖X‖ := norm_pos_iff.2 (h𝒞.ne_zero X hX)
  have hdir : ‖X‖⁻¹ • X ∈ 𝒞 := h𝒞.smul_mem _ (inv_pos.2 hr) X hX
  have hpow : Real.exp (t * Real.log ‖X‖) = ‖X‖ ^ t := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hr, Real.rpow_intCast]
  rcases le_total 0 (Real.log ‖X‖) with h0 | h0
  · have h1 := key _ h0 l _ hdir
    rw [Real.exp_log hr, smul_inv_smul₀ hr.ne', hpow] at h1
    exact h1.symm
  · have h1 := key (-Real.log ‖X‖) (by linarith) (l + Real.log ‖X‖) X hX
    rw [Real.exp_neg, Real.exp_log hr, add_neg_cancel_right] at h1
    rw [← h1, smul_smul, mul_neg, Real.exp_neg, hpow, mul_inv_cancel₀ (zpow_pos hr t).ne', one_smul]

end HasSeries

end MolecularGround
