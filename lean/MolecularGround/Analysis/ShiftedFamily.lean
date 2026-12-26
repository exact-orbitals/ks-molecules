module

public import MolecularGround.Analysis.ThresholdLimits
public import MolecularGround.Analysis.LeadingBalance

/-!
# Families of solutions with a large shift

Let `(h + c) u_c = F` near the nucleus for all large `c`, where `F` does not depend on `c` and the
functions `u_c` have no moments of an order below `N`. If the moments of `F` are as small as those
of a function with a zero of the order `N`, then those of `u_c` have the size that belongs to `N`,
with a factor that decreases with `c` (`IsShiftedFamily.isSmall`). So the homogeneous parts of the
order `N` tend to zero for large `c` (`IsShiftedFamily.exists_limit`).
-/

open MeasureTheory Filter Topology Set Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

variable {𝓕 : Frame} {r Z α K c₁ : ℝ} {V : R3 → ℝ} {v : ℕ → ℕ → ℕ → ℂ} {N : ℕ → ℕ} {F : R3 → ℂ}
  {U : ℝ → R3 → ℂ}

/-- `(h + c) u_c = F` near the nucleus for `c ≥ c₁`, with the bounds of a function with a zero of
the order `N`. -/
structure IsShiftedFamily (𝓕 : Frame) (r Z : ℝ) (V : R3 → ℝ) (N : ℕ → ℕ) (F : R3 → ℂ)
    (α K c₁ : ℝ) (U : ℝ → R3 → ℂ) : Prop where
  quarter_le : 1 / 4 ≤ α
  one_le : 1 ≤ K
  pos : 0 < c₁
  integrableOn : IntegrableOn F (Metric.closedBall 0 r) volume
  decay : ∀ i j k q, moment 𝓕 r F i j k (q + 1) =O[atTop] fun κ : ℝ =>
    κ ^ (-(naturalSize N i k q - 1 + α))
  memLp : ∀ c ≥ c₁, MemLp (U c) 2 volume
  norm_le : ∀ c ≥ c₁, 1 ≤ √(2 * c) → l2Norm (U c) ≤ √(2 * c) * (K * √(2 * c) ^ (-α))
  solves : ∀ c ≥ c₁, SolvesNear Z V r (U c) fun y => F y + (-c : ℂ) * U c y
  vanishes : ∀ c ≥ c₁, VanishesBelow 𝓕 r N (U c)

namespace IsShiftedFamily

variable (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
  (h : IsShiftedFamily 𝓕 r Z V N F α K c₁ U)
include hV h

omit hV in
lemma integrableOn_source {c : ℝ} (hc : c₁ ≤ c) :
    IntegrableOn (fun y => F y + (-c : ℂ) * U c y) (Metric.closedBall 0 r) volume :=
  h.integrableOn.add (integrableOn_ball ((h.memLp c hc).const_mul _))

lemma isSmall_source (i j k q : ℕ) {θ : ℝ} (hθ : -(1 / 4) ≤ θ) :
    IsSmall (fun p : {c // c₁ ≤ c} => √(2 * p.1)) (fun p => K * √(2 * p.1) ^ (-α)) θ
      (naturalSize N i k q - 1) fun p κ =>
        moment 𝓕 r (fun y => F y + (-p.1 : ℂ) * U p.1 y) i j k (q + 1) κ +
          √(2 * p.1) ^ 2 / 2 * moment 𝓕 r (U p.1) i j k (q + 1) κ := by
  refine (IsSmall.of_decay (f := moment 𝓕 r F i j k (q + 1)) h.one_le
    (by linarith [h.quarter_le]) (h.decay i j k q)).congr
      (κ₀ := 0) fun p _ κ _ => ?_
  rw [moment_succ_add_mul hV.pos h.integrableOn (integrableOn_ball (h.memLp p.1 p.2)),
    ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [h.pos, p.2])]
  push_cast
  ring

include hN

/-- **The size of the moments of the family.** -/
theorem isSmall (i j k q : ℕ) :
    IsSmall (fun p : {c // c₁ ≤ c} => √(2 * p.1)) (fun p => K * √(2 * p.1) ^ (-α))
      (momentTier N j k q) (naturalSize N i k q) fun p => moment 𝓕 r (U p.1) i j k q := by
  have hK := h.one_le
  exact isSmall_natural (P := {c // c₁ ≤ c}) (κc := fun p => √(2 * p.1))
    (A := fun p => K * √(2 * p.1) ^ (-α)) (u := fun p => U p.1)
    (F := fun p y => F y + (-p.1 : ℂ) * U p.1 y) hV hN (fun p => h.solves p.1 p.2)
    (fun p => Real.sqrt_pos.2 (by linarith [h.pos, p.2])) (fun p => h.memLp p.1 p.2)
    (fun p => h.integrableOn_source p.2) (fun p => by positivity)
    (fun p hp => h.norm_le p.1 p.2 hp)
    (fun i j k q => h.isSmall_source hV i j k q (neg_quarter_le_momentTier j k q))
    (fun i j k hX => ⟨0, fun p _ => h.vanishes p.1 p.2 i j k hX⟩) i j k q

/-- **The homogeneous parts of the family are small for large `c`.** -/
theorem exists_limit {i j k : ℕ} (hX : 2 * j + k = N k) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₂, ∀ c ≥ c₂, ∃ T : ℂ, Tendsto (fun κ : ℝ =>
      κ ^ (2 * ((i : ℝ) + j + k + 1)) • moment 𝓕 r (U c) i j k 0 κ) atTop (𝓝 T) ∧ ‖T‖ ≤ ε := by
  have hK := h.one_le
  have hA0 : ∀ p : {c // c₁ ≤ c}, 0 ≤ K * √(2 * p.1) ^ (-α) := fun p => by positivity
  obtain ⟨κ₁, C, h1, hC, hT⟩ := exists_threshold_limit (𝓕 := 𝓕) (L := 2 + i + N k) (i := i)
    (j := j) (k := k) (P := {c // c₁ ≤ c}) (κc := fun p => √(2 * p.1))
    (A := fun p => K * √(2 * p.1) ^ (-α)) (u := fun p => U p.1)
    (F := fun p y => F y + (-p.1 : ℂ) * U p.1 y) hV hN (fun p => h.solves p.1 p.2)
    (fun p => Real.sqrt_pos.2 (by linarith [h.pos, p.2])) (fun p => h.memLp p.1 p.2)
    (fun p => h.integrableOn_source p.2) hA0 (fun p hp => h.norm_le p.1 p.2 hp)
    (fun i' j' k' q => (h.isSmall hV hN i' j' k' q).mono hA0
      (momentSize_le_naturalSize i' j' k' q)
        (by linarith [momentSize_le_naturalSize (N := N) (L := 2 + i + N k) i' j' k' q]))
    (h.isSmall_source hV i j k 0 le_rfl) hX le_rfl
  have h2 : Tendsto (fun c : ℝ => C * (K * √(2 * c) ^ (-α))) atTop (𝓝 0) := by
    have h3 := (tendsto_rpow_neg_atTop (show 0 < α by linarith [h.quarter_le])).comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_two (α := ℝ))))
    simpa using (h3.const_mul K).const_mul C
  obtain ⟨c₂, hc₂⟩ := eventually_atTop.1 (((h2.eventually (gt_mem_nhds hε)).and
    ((Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop
      (zero_lt_two (α := ℝ)))).eventually_ge_atTop κ₁)).and (eventually_ge_atTop c₁))
  refine ⟨c₂, fun c hc => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hc₂ c hc
  obtain ⟨T, hT1, hT2⟩ := hT ⟨c, h5⟩ h4
  exact ⟨T, hT1, hT2.trans h3.le⟩

/-- The other terms in the equation of a moment. -/
lemma isSmall_rest (m k : ℕ) :
    IsSmall (fun p : {c // c₁ ≤ c} => √(2 * p.1)) (fun p => K * √(2 * p.1) ^ (-α)) (1 / 4)
      (naturalSize N m k 1) fun p κ => moment 𝓕 r (fun y => V y * U p.1 y) m 0 k 1 κ +
        cutoffError 𝓕 r (U p.1) m 0 k 0 κ := by
  have hK := h.one_le
  have hA0 : ∀ p : {c // c₁ ≤ c}, 0 ≤ K * √(2 * p.1) ^ (-α) := fun p => by positivity
  refine IsSmall.add ?_ (isSmall_cutoffError hV.pos (fun p => h.memLp p.1 p.2) hA0
    (fun p hp => h.norm_le p.1 p.2 hp) m 0 k 0 (by norm_num) _)
  rw [← momentSize_eq_naturalSize (N := N) (L := 2 + m + N k) (i := m) (j := 0) le_rfl]
  exact isSmall_potential hV hN (fun p => h.memLp p.1 p.2) hA0
    (fun p hp => h.norm_le p.1 p.2 hp) (fun i j k' q => (h.isSmall hV hN i j k' q).mono hA0
      (momentSize_le_naturalSize i j k' q)
      (by linarith [momentSize_le_naturalSize (N := N) (L := 2 + m + N k) i j k' q])) m 0 k 1

end IsShiftedFamily

/-- **The leading coefficient of the source is zero** for the monomials `ξ^m` and `ξ^m t` of an
order below `N`. -/
theorem IsShiftedFamily.eq_zero_of_tendsto (hV : HasMonomialExpansion 𝓕 r V v) (hN : IsWeight N)
    (h : IsShiftedFamily 𝓕 r Z V N F 1 K c₁ U) (m : ℕ) {k : ℕ} (hk : k < 2) (hkN : k < N k)
    {μ : ℂ} (hμ : Tendsto (fun κ : ℝ => (κ : ℂ) ^ (2 + 2 * m + k + 1 + N k) *
      moment 𝓕 r F m 0 k 1 κ) atTop (𝓝 μ)) : μ = 0 := by
  obtain ⟨B, hB⟩ := hV.bounded
  have h1 := Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_two (α := ℝ)))
  refine eq_zero_of_balance (P := {c // c₁ ≤ c}) (κc := fun p => √(2 * p.1)) (γ := m + k + 1)
    (Z := Z) (K := K) (y := fun p => moment 𝓕 r (U p.1) m 0 k 0)
    (y' := fun p κ => -moment 𝓕 r (U p.1) m 0 k 1 κ)
    (R := fun p κ => moment 𝓕 r (fun y => V y * U p.1 y) m 0 k 1 κ +
      cutoffError 𝓕 r (U p.1) m 0 k 0 κ) (fun M => ?_) (Nat.succ_pos _) (by omega) h.one_le hμ
    (fun p κ _ => hasDerivAt_moment hV.pos (h.memLp p.1 p.2) m 0 k 0 κ) (fun p κ hκ => ?_) ?_
    fun p => ?_
  · obtain ⟨c, h2, h3⟩ := ((h1.eventually_ge_atTop M).and (eventually_ge_atTop c₁)).exists
    exact ⟨⟨c, h3⟩, h2⟩
  · have hc0 : 0 < 2 * p.1 := by linarith [h.pos, p.2]
    have hκ0 : 0 < κ := (Real.sqrt_pos.2 hc0).trans_le hκ
    have h2 := (h.solves p.1 p.2).moment_equation (𝓕 := 𝓕) (κc := √(2 * p.1)) hV.pos hV.measurable
      hB (h.memLp p.1 p.2) (h.integrableOn_source p.2) m 0 k 0 κ hκ0
    have h3 : (k * (k - 1) : ℂ) = 0 := by interval_cases k <;> simp
    have h4 : (√(2 * p.1) : ℂ) ^ 2 = 2 * p.1 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc0.le]; push_cast; rfl
    rw [momentSource, moment_succ_add_mul hV.pos h.integrableOn
      (integrableOn_ball (h.memLp p.1 p.2)), h3] at h2
    simp only [Complex.real_smul]
    push_cast at h2 ⊢
    linear_combination h2 + moment 𝓕 r (U p.1) m 0 k 1 κ / 2 * h4
  · convert h.isSmall_rest hV hN m k using 1
    simp only [naturalSize]; push_cast; ring
  · refine (h.vanishes p.1 p.2 m 0 k (by omega)).congr fun κ => ?_
    rw [← Real.rpow_natCast]
    congr 2
    push_cast
    ring

end MolecularGround
