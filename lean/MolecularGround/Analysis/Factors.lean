module

public import MolecularGround.Analysis.Limits
public import MolecularGround.Analysis.TraceBound

/-!
# Factors of density matrices

A density matrix `γ` has the form `γ(x, y) = ⟪U x, U y⟫` with a function `U` on `ℝ³` with values in
a Hilbert space. Then `|U|²` is the density and `½ ∫ |∇U|²` is the kinetic energy, and `γ ≤ 2` says
that `‖∫ κ U‖² ≤ 2 ∫ κ²` for every `κ` in `L²` (`IsFactor`). In this form density matrices with
different densities have convex combinations (`IsFactor.combine`). Every density matrix has a factor
with values in `L²(ℝ³)` whose operator is the root of `γ`, which is symmetric
(`DensityMatrix.exists_factor`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

section Sobolev

variable {ι F F' : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {f : EuclideanSpace ℝ ι → F}
  {g : ι → EuclideanSpace ℝ ι → F}

/-- A bounded linear map of a function in `H¹`. -/
lemma HasH1Gradient.clm [CompleteSpace F] [CompleteSpace F'] (h : HasH1Gradient f g)
    (L : F →L[ℝ] F') : HasH1Gradient (fun x => L (f x)) fun i x => L (g i x) := by
  refine ⟨L.comp_memLp' h.memLp, fun i => L.comp_memLp' (h.memLp_gradient i), fun η hη i => ?_⟩
  simp only [← map_smul]
  rw [L.integral_comp_comm (L2Limit.integrable_smul (hη.partialDeriv i).memLp h.memLp),
    L.integral_comp_comm (L2Limit.integrable_smul hη.memLp (h.memLp_gradient i)), h.weak η hη i,
    map_neg]

/-- A bounded linear map of a function in `H²`. -/
lemma HasH2Laplacian.clm [CompleteSpace F] [CompleteSpace F'] {l : EuclideanSpace ℝ ι → F}
    (h : HasH2Laplacian f g l) (L : F →L[ℝ] F') :
    HasH2Laplacian (fun x => L (f x)) (fun i x => L (g i x)) fun x => L (l x) := by
  refine ⟨h.hasH1Gradient.clm L, L.comp_memLp' h.memLp_laplacian, fun η hη => ?_⟩
  simp only [← map_smul]
  rw [L.integral_comp_comm (L2Limit.integrable_smul hη.laplacian.memLp h.hasH1Gradient.memLp),
    L.integral_comp_comm (L2Limit.integrable_smul hη.memLp h.memLp_laplacian), h.weak η hη]

lemma HasH1Gradient.sum {κ : Type*} {f : κ → EuclideanSpace ℝ ι → F}
    {g : κ → ι → EuclideanSpace ℝ ι → F} (s : Finset κ) (h : ∀ k ∈ s, HasH1Gradient (f k) (g k)) :
    HasH1Gradient (fun x => ∑ k ∈ s, f k x) fun i x => ∑ k ∈ s, g k i x := by
  refine ⟨memLp_finsetSum _ fun k hk => (h k hk).memLp,
    fun i => memLp_finsetSum _ fun k hk => (h k hk).memLp_gradient i, fun η hη i => ?_⟩
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ fun k hk =>
      L2Limit.integrable_smul (hη.partialDeriv i).memLp (h k hk).memLp,
    integral_finsetSum _ fun k hk => L2Limit.integrable_smul hη.memLp ((h k hk).memLp_gradient i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k hk => (h k hk).weak η hη i

end Sobolev

/-- `U` is a factor of a density matrix `γ ≤ 2` with the density `σ` and a kinetic energy of at most
`T`. The trace is not part of the definition. -/
structure IsFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U : R3 → H)
    (G : Fin 3 → R3 → H) (σ : R3 → ℝ) (T : ℝ) : Prop where
  gradient : HasH1Gradient U G
  density : ∀ᵐ x, ‖U x‖ ^ 2 = σ x
  kinetic : 1 / 2 * ∑ a, ∫ x, ‖G a x‖ ^ 2 ≤ T
  cap : ∀ κ : R3 → ℝ, MemLp κ 2 volume → ‖∫ x, κ x • U x‖ ^ 2 ≤ 2 * ∫ x, κ x ^ 2

section Combine

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Convex combinations.** -/
lemma IsFactor.combine {U : R3 → H} {G : Fin 3 → R3 → H} {σ : R3 → ℝ} {T : ℝ} {U' : R3 → H'}
    {G' : Fin 3 → R3 → H'} {σ' : R3 → ℝ} {T' : ℝ} (h : IsFactor U G σ T) (h' : IsFactor U' G' σ' T')
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsFactor (fun x => WithLp.toLp 2 (√s • U x, √t • U' x))
      (fun a x => WithLp.toLp 2 (√s • G a x, √t • G' a x)) (fun x => s * σ x + t * σ' x)
      (s * T + t * T') := by
  let J : H →L[ℝ] WithLp 2 (H × H') :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ H H'
  let J' : H' →L[ℝ] WithLp 2 (H × H') :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ H H'
  have e1 : ∀ (a : H) (b : H'), J (√s • a) + J' (√t • b) = WithLp.toLp 2 (√s • a, √t • b) :=
    fun a b => by
      rw [← WithLp.ofLp_injective 2 |>.eq_iff]
      simp [J, J']
  have e2 : ∀ (a : H) (b : H'),
      ‖(WithLp.toLp 2 (√s • a, √t • b) : WithLp 2 (H × H'))‖ ^ 2 = s * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 :=
    fun a b => by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖√s • a‖ ^ 2 + ‖√t • b‖ ^ 2 = _
      rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs, Real.sq_sqrt hs, Real.sq_sqrt ht]
  have h1 := ((h.gradient.const_smul √s).clm J).add ((h'.gradient.const_smul √t).clm J')
  simp only [e1] at h1
  refine ⟨h1, ?_, ?_, fun κ hκ => ?_⟩
  · filter_upwards [h.density, h'.density] with x hx hx'
    rw [e2, hx, hx']
  · simp only [e2]
    have h2 : ∀ a, ∫ x, (s * ‖G a x‖ ^ 2 + t * ‖G' a x‖ ^ 2) =
        s * (∫ x, ‖G a x‖ ^ 2) + t * ∫ x, ‖G' a x‖ ^ 2 := fun a => by
      rw [integral_add (((h.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero).const_mul s)
        (((h'.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero).const_mul t),
        integral_const_mul, integral_const_mul]
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left h.kinetic hs, mul_le_mul_of_nonneg_left h'.kinetic ht]
  · have h2 : ∫ x, κ x • (WithLp.toLp 2 (√s • U x, √t • U' x) : WithLp 2 (H × H')) =
        WithLp.toLp 2 (√s • ∫ x, κ x • U x, √t • ∫ x, κ x • U' x) := by
      have i1 := L2Limit.integrable_smul hκ h.gradient.memLp
      have i2 := L2Limit.integrable_smul hκ h'.gradient.memLp
      have i3 : Integrable fun x => √s • J (κ x • U x) := (J.integrable_comp i1).smul √s
      have i4 : Integrable fun x => √t • J' (κ x • U' x) := (J'.integrable_comp i2).smul √t
      rw [← e1, map_smul, map_smul, ← J.integral_comp_comm i1, ← J'.integral_comp_comm i2,
        ← integral_smul, ← integral_smul, ← integral_add i3 i4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [← e1, map_smul]
      module
    rw [h2, e2]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.cap κ hκ) hs)
      (mul_le_mul_of_nonneg_left (h'.cap κ hκ) ht)).trans_eq ?_
    rw [← add_mul, hst, one_mul]

end Combine

section Series

variable {α H : Type*} [MeasureSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm of a sum of vectors that are orthonormal or zero. -/
lemma sq_norm_sum_of_orthonormal {v : ℕ → H} {P : ℕ → Prop} [DecidablePred P]
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0) {c : ℕ → ℝ}
    (hc : ∀ i, ¬P i → c i = 0) (s : Finset ℕ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => (h hi).elim]
  · rw [real_inner_smul_left, real_inner_smul_right, hv]
    by_cases hP : P i
    · simp [hP, sq]
    · simp [hc i hP]
  · rw [real_inner_smul_left, real_inner_smul_right, hv, ite_eq_right fun h => hj h.1.symm]
    ring

/-- **Orthogonal series.** -/
lemma exists_orthogonal_series {ι : Type*} [Fintype ι] [CompleteSpace H] {v : ℕ → H} {P : ℕ → Prop}
    [DecidablePred P] (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0)
    {a : ℕ → EuclideanSpace ℝ ι → ℝ} (ha : ∀ i, MemLp (a i) 2 volume)
    (hP : ∀ i, ¬P i → a i = 0) (hs : Summable fun i => ∫ x, a i x ^ 2) :
    ∃ U : EuclideanSpace ℝ ι → H,
      L2Limit Set.univ (fun K x => ∑ i ∈ Finset.range K, a i x • v i) U ∧
      (∀ᵐ x, HasSum (fun i => a i x ^ 2) (‖U x‖ ^ 2) ∧ ∀ i, ⟪v i, U x⟫_ℝ = a i x) ∧
      HasSum (fun i => ∫ x, a i x ^ 2) (∫ x, ‖U x‖ ^ 2) := by
  have h0 : ∀ s : Finset ℕ, ∀ x, ‖∑ i ∈ s, a i x • v i‖ ^ 2 = ∑ i ∈ s, a i x ^ 2 := fun s x =>
    sq_norm_sum_of_orthonormal hv (fun i hi => by rw [hP i hi]; rfl) s
  have hi : ∀ i, Integrable fun x => a i x ^ 2 := fun i => (ha i).integrable_sq
  let b : ℕ → ℝ := fun K => ∑' k, ∫ x, a (k + K) x ^ 2
  have hb0 : ∀ K, 0 ≤ b K := fun K => tsum_nonneg fun k => integral_nonneg fun x => sq_nonneg _
  have h1 : ∀ j k, j ≤ k → ∫ x, ‖(∑ i ∈ Finset.range j, a i x • v i) -
      ∑ i ∈ Finset.range k, a i x • v i‖ ^ 2 ≤ b j := fun j k hjk => by
    have e1 : ∀ x, ‖(∑ i ∈ Finset.range j, a i x • v i) -
        ∑ i ∈ Finset.range k, a i x • v i‖ ^ 2 = ∑ i ∈ Finset.Ico j k, a i x ^ 2 := fun x => by
      rw [norm_sub_rev, ← Finset.sum_Ico_eq_sub _ hjk, h0]
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => hi i, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm j]
    exact ((summable_nat_add_iff j).2 hs).sum_le_tsum _ fun i _ =>
      integral_nonneg fun x => sq_nonneg _
  obtain ⟨U, hU⟩ := exists_l2Limit (F := H)
    (u := fun K x => ∑ i ∈ Finset.range K, a i x • v i)
    (fun K => memLp_finsetSum _ fun i _ =>
      ((ContinuousLinearMap.toSpanSingleton ℝ (v i)).comp_memLp' (ha i) :))
    (tendsto_sum_nat_add fun i => ∫ x, a i x ^ 2) fun j k => by
    rcases le_total j k with hjk | hjk
    · exact (h1 j k hjk).trans (le_add_of_nonneg_right (hb0 k))
    · simp only [norm_sub_rev (∑ i ∈ Finset.range j, _)]
      exact (h1 k j hjk).trans (le_add_of_nonneg_left (hb0 j))
  refine ⟨U, hU, ?_, ?_⟩
  swap
  · rw [hasSum_iff_tendsto_nat_of_nonneg fun i => integral_nonneg fun x => sq_nonneg _]
    refine hU.tendsto_integral_sq.congr fun K => ?_
    simp only [h0]
    exact integral_finsetSum _ fun i _ => hi i
  obtain ⟨φ, hφ, h2⟩ := hU.exists_subseq
  filter_upwards [h2] with x hx
  refine ⟨?_, fun i => tendsto_nhds_unique (tendsto_const_nhds.inner hx)
    (tendsto_const_nhds.congr' ?_)⟩
  swap
  · filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop i] with k hk
    rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hk) fun j _ hj => ?_]
    · rw [real_inner_smul_right, hv]
      by_cases hi : P i
      · simp [hi]
      · simp [hP i hi]
    · rw [real_inner_smul_right, hv, ite_eq_right fun h => hj h.1.symm, mul_zero]
  have h3 := hx.norm.pow 2
  simp only [h0] at h3
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => sq_nonneg _]
  exact (tendsto_iff_tendsto_subseq_of_monotone (fun j k hjk =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun i _ _ => sq_nonneg _)
      hφ.tendsto_atTop).2 h3

end Series

/-- **The root of a density matrix as a factor.** The values are in `L²(ℝ³)`, and the operator with
the kernel `U x y` is symmetric. The coordinates of `U` for the vectors `v i` are the orbitals times
the roots of their occupations. -/
theorem DensityMatrix.exists_factor_of_gradient {N : ℕ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ}
    {T : ℝ} {g : ℕ → Fin 3 → R3 → ℝ} (hσ : γ.HasDensity σ)
    (hg : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i))
    (hT : HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T) :
    ∃ (v : ℕ → Lp ℝ 2 (volume : Measure R3)) (U : R3 → Lp ℝ 2 (volume : Measure R3))
      (G : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)), IsFactor U G σ T ∧
        (∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ γ.occupation i ≠ 0 then 1 else 0) ∧
        (∀ᵐ x, ∀ i, ⟪v i, U x⟫_ℝ = √(γ.occupation i) * γ.orbital i x ∧
          ∀ a, ⟪v i, G a x⟫_ℝ = √(γ.occupation i) * g i a x) ∧
        (∀ κ : R3 → ℝ, MemLp κ 2 volume → HasSum
          (fun i => γ.occupation i * (∫ x, κ x * γ.orbital i x) ^ 2) (‖∫ x, κ x • U x‖ ^ 2)) ∧
        ∀ p q : Lp ℝ 2 (volume : Measure R3), ⟪∫ x, p x • U x, q⟫_ℝ = ⟪∫ x, q x • U x, p⟫_ℝ := by
  classical
  let v : ℕ → Lp ℝ 2 (volume : Measure R3) := fun i =>
    if h : γ.occupation i ≠ 0 then (γ.memLp i h).toLp (γ.orbital i) else 0
  have hv1 : ∀ i, γ.occupation i ≠ 0 → v i =ᵐ[volume] γ.orbital i := fun i hi => by
    simp only [v, dite_eq_left hi]
    exact (γ.memLp i hi).coeFn_toLp
  have hv0 : ∀ i, ¬γ.occupation i ≠ 0 → v i = 0 := fun i hi => dite_eq_right hi
  have hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ γ.occupation i ≠ 0 then 1 else 0 := fun i j => by
    by_cases hi : γ.occupation i ≠ 0
    · by_cases hj : γ.occupation j ≠ 0
      · rw [inner_eq_integral_of_ae (hv1 i hi) (hv1 j hj), γ.orthonormal i j hi hj]
        simp [hi]
      · rw [hv0 j hj, inner_zero_right, ite_eq_right]
        rintro ⟨rfl, -⟩
        exact hj hi
    · rw [hv0 i hi, inner_zero_left, ite_eq_right fun h => hi h.2]
  have hn := γ.occupation_nonneg
  let a : ℕ → R3 → ℝ := fun i x => √(γ.occupation i) * γ.orbital i x
  let b : Fin 3 → ℕ → R3 → ℝ := fun c i x => √(γ.occupation i) * g i c x
  have ha0 : ∀ i, ¬γ.occupation i ≠ 0 → a i = 0 := fun i hi => by
    funext x
    simp [a, not_not.1 hi]
  have hb0 : ∀ c i, ¬γ.occupation i ≠ 0 → b c i = 0 := fun c i hi => by
    funext x
    simp [b, not_not.1 hi]
  have hab : ∀ i, HasH1Gradient (a i) fun c => b c i := fun i => by
    by_cases hi : γ.occupation i ≠ 0
    · exact (hg i hi).const_smul √(γ.occupation i)
    · simp only [ha0 i hi, hb0 _ i hi]
      exact ⟨MemLp.zero', fun _ => MemLp.zero', fun η _ i => by simp⟩
  have ha2 : ∀ i, ∫ x, a i x ^ 2 = γ.occupation i := fun i => by
    by_cases hi : γ.occupation i ≠ 0
    · have h1 := γ.orthonormal i i hi hi
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, ite_true] at h1
      simp only [a, mul_pow, Real.sq_sqrt (hn i), integral_const_mul, h1, mul_one]
    · simp [ha0 i hi, not_not.1 hi]
  have hb2 : ∀ c i, ∫ x, b c i x ^ 2 = γ.occupation i * ∫ x, g i c x ^ 2 := fun c i => by
    simp only [b, mul_pow, Real.sq_sqrt (hn i), integral_const_mul]
  have hb3 : ∀ i, γ.occupation i * (1 / 2 * ∫ x, ∑ c, ‖g i c x‖ ^ 2) =
      1 / 2 * ∑ c, ∫ x, b c i x ^ 2 := fun i => by
    simp only [hb2, Real.norm_eq_abs, sq_abs]
    by_cases hi : γ.occupation i ≠ 0
    · rw [integral_finsetSum _ fun c _ => ((hg i hi).memLp_gradient c).integrable_sq,
        ← Finset.mul_sum]
      ring
    · simp [not_not.1 hi]
  simp only [hb3] at hT
  have hb4 : ∀ c i, 0 ≤ ∫ x, b c i x ^ 2 := fun c i => integral_nonneg fun x => sq_nonneg _
  obtain ⟨U, hU, hU1, -⟩ := exists_orthogonal_series hv (fun i => (hab i).memLp) ha0 (by
    simp only [ha2]
    exact γ.trace.summable)
  choose G hG hG1 hG2 using fun c => exists_orthogonal_series hv
    (fun i => (hab i).memLp_gradient c) (hb0 c) (by
      refine Summable.of_nonneg_of_le (hb4 c) (fun i => ?_) (hT.summable.mul_left 2)
      have h1 := Finset.single_le_sum (fun c _ => hb4 c i) (Finset.mem_univ c)
      linarith)
  -- integrals against a function in `L²`
  let c : Lp ℝ 2 (volume : Measure R3) → ℕ → ℝ := fun p i => √(γ.occupation i) * ⟪v i, p⟫_ℝ
  have hc0 : ∀ p i, ¬γ.occupation i ≠ 0 → c p i = 0 := fun p i hi => by simp [c, not_not.1 hi]
  have hint : ∀ (p : Lp ℝ 2 (volume : Measure R3)) i, ∫ x, p x * a i x = c p i := fun p i => by
    by_cases hi : γ.occupation i ≠ 0
    · simp only [c, L2.inner_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hv1 i hi] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
      ring
    · simp [ha0 i hi, hc0 p i hi]
  have hlim : ∀ p : Lp ℝ 2 (volume : Measure R3),
      Tendsto (fun K => ∑ i ∈ Finset.range K, c p i • v i) atTop (𝓝 (∫ x, p x • U x)) := fun p => by
    refine (hU.tendsto_integral_smul (Lp.memLp p)).congr fun K => ?_
    have h1 : ∀ i, Integrable fun x => (p x * a i x) • v i := fun i =>
      ((Lp.memLp p).integrable_mul (hab i).memLp).smul_const _
    simp only [Finset.smul_sum, smul_smul]
    rw [integral_finsetSum _ fun i _ => h1 i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul_const, hint]
  -- the same for a function instead of its class
  have hclass : ∀ {κ : R3 → ℝ} (hκ : MemLp κ 2 volume),
      ∫ x, κ x • U x = ∫ x, hκ.toLp κ x • U x := fun hκ =>
    integral_congr_ae (hκ.coeFn_toLp.mono fun x hx => by simp only [hx])
  refine ⟨v, U, G, ⟨?_, ?_, ?_, fun κ hκ => ?_⟩, hv, ?_, fun κ hκ => ?_, fun p q => ?_⟩
  · refine HasH1Gradient.of_limit (fun K => HasH1Gradient.sum _ fun i _ =>
      (hab i).clm (ContinuousLinearMap.toSpanSingleton ℝ (v i))) hU hG
  · filter_upwards [hU1, hσ] with x hx hx'
    refine hx.1.unique (hx'.congr_fun fun i => ?_)
    simp only [a, mul_pow, Real.sq_sqrt (hn i), Real.norm_eq_abs, sq_abs]
  · exact ((hasSum_sum fun c _ => hG2 c).mul_left (1 / 2)).unique hT |>.le
  · set p := hκ.toLp κ
    have hp : p =ᵐ[volume] κ := hκ.coeFn_toLp
    have e1 : ∫ x, κ x • U x = ∫ x, p x • U x := hclass hκ
    have e2 : ∫ x, κ x ^ 2 = ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hp.mono fun x hx => by
        simp only [hx, RCLike.inner_apply, conj_trivial, sq])
    rw [e1, e2]
    refine le_of_tendsto ((hlim p).norm.pow 2) (.of_forall fun K => ?_)
    have h1 := sq_norm_sum_of_orthonormal hv (hc0 p) (Finset.range K)
    have h2 := sq_norm_sum_of_orthonormal hv (c := fun i => √(γ.occupation i) * c p i)
      (fun i hi => by simp [hc0 p i hi]) (Finset.range K)
    have h3 : ∑ i ∈ Finset.range K, (√(γ.occupation i) * c p i) ^ 2 ≤
        2 * ∑ i ∈ Finset.range K, c p i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hn i)]
      exact mul_le_mul_of_nonneg_right (γ.occupation_le_two i) (sq_nonneg _)
    have h4 : ∑ i ∈ Finset.range K, c p i ^ 2 =
        ⟪∑ i ∈ Finset.range K, (√(γ.occupation i) * c p i) • v i, p⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      simp only [c]
      ring
    have h5 := h4.trans_le (real_inner_le_norm _ _)
    rw [h1] at *
    rw [← h2] at h3
    set A := ∑ i ∈ Finset.range K, c p i ^ 2
    set B := ‖∑ i ∈ Finset.range K, (√(γ.occupation i) * c p i) • v i‖
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hA.eq_or_lt with hA0 | hA0
    · rw [← hA0]
      positivity
    · have h6 : A ^ 2 ≤ B ^ 2 * ‖p‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hA h5 2
      nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖p‖)]
  · filter_upwards [hU1, ae_all_iff.2 hG1] with x hx hx' i
    exact ⟨hx.2 i, fun a => (hx' a).2 i⟩
  · set p := hκ.toLp κ
    rw [hclass hκ, hasSum_iff_tendsto_nat_of_nonneg fun i => mul_nonneg (hn i) (sq_nonneg _)]
    refine ((hlim p).norm.pow 2).congr fun K => ?_
    rw [sq_norm_sum_of_orthonormal hv (hc0 p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∫ x, p x * a i x = √(γ.occupation i) * ∫ x, κ x * γ.orbital i x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hκ.coeFn_toLp.mono fun x hx => ?_)
      simp only [p, hx, a]
      ring
    rw [← hint, h1, mul_pow, Real.sq_sqrt (hn i)]
  · have h1 : ∀ p q : Lp ℝ 2 (volume : Measure R3), Tendsto
        (fun K => ∑ i ∈ Finset.range K, √(γ.occupation i) * (⟪v i, p⟫_ℝ * ⟪v i, q⟫_ℝ)) atTop
        (𝓝 ⟪∫ x, p x • U x, q⟫_ℝ) := fun p q => by
      refine ((hlim p).inner tendsto_const_nhds).congr fun K => ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      simp only [c]
      ring
    refine tendsto_nhds_unique (h1 p q) ((h1 q p).congr fun K => ?_)
    simp only [mul_comm ⟪v _, q⟫_ℝ]

/-- A density matrix has a factor. -/
theorem DensityMatrix.exists_factor {N : ℕ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ} {T : ℝ}
    (hσ : γ.HasDensity σ) (hT : γ.HasKineticEnergy T) :
    ∃ (U : R3 → Lp ℝ 2 (volume : Measure R3)) (G : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)),
      IsFactor U G σ T ∧
        ∀ p q : Lp ℝ 2 (volume : Measure R3), ⟪∫ x, p x • U x, q⟫_ℝ = ⟪∫ x, q x • U x, p⟫_ℝ := by
  obtain ⟨g, hg, hT⟩ := hT
  obtain ⟨-, U, G, h, -, -, -, h'⟩ := γ.exists_factor_of_gradient hσ hg hT
  exact ⟨U, G, h, h'⟩

end MolecularGround
