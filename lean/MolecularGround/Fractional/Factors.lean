module

public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.FormChange
public import MolecularGround.Analysis.SobolevSpace
public import MolecularGround.Fractional.SupportingFunctional

/-!
# Factors and finite kinetic energy at real trace

The Hilbert-space factorization and norm identities use summability of the
occupations. Their trace parameter need not be a natural number.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- A density matrix from an orthonormal family in `L²` and its occupations. -/
lemma exists_densityMatrix_of_orthonormal {N : ℝ} {κ : Type*} [Countable κ]
    {u : κ → Lp ℝ 2 (volume : Measure R3)} (hu : Orthonormal ℝ u) {ν : κ → ℝ} (h0 : ∀ l, 0 ≤ ν l)
    (h2 : ∀ l, ν l ≤ 2) (hN : HasSum ν N) :
    ∃ (γ : DensityMatrix ℝ N) (e : κ → ℕ), Function.Injective e ∧
      (∀ l, γ.occupation (e l) = ν l ∧ γ.orbital (e l) = u l) ∧
      ∀ i ∉ Set.range e, γ.occupation i = 0 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat κ
  let occ : ℕ → ℝ := Function.extend e ν 0
  let orb : ℕ → R3 → ℝ := Function.extend e (fun l => ⇑(u l)) 0
  have hocc : ∀ l, occ (e l) = ν l := fun l => he.extend_apply _ _ _
  have horb : ∀ l, orb (e l) = u l := fun l => he.extend_apply _ _ _
  have hocc0 : ∀ i ∉ Set.range e, occ i = 0 := fun i hi =>
    Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hi ⟨l, hl⟩
  have hr : ∀ i, occ i ≠ 0 → i ∈ Set.range e := fun i hi => by_contra fun h => hi (hocc0 i h)
  refine ⟨⟨orb, occ, fun i hi => ?_, fun i j hi hj => ?_, fun i => ?_, fun i => ?_, ?_⟩, e, he,
    fun l => ⟨hocc l, horb l⟩, hocc0⟩
  · obtain ⟨l, rfl⟩ := hr i hi
    rw [horb]
    exact Lp.memLp _
  · obtain ⟨l, rfl⟩ := hr i hi
    obtain ⟨l', rfl⟩ := hr j hj
    rw [horb, horb, ← L2.inner_def, orthonormal_iff_ite.1 hu]
    simp only [he.eq_iff]
  · by_cases h : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      exact (h0 l).trans_eq (hocc l).symm
    · exact (hocc0 i h).ge
  · by_cases h : i ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      exact (hocc l).trans_le (h2 l)
    · exact (hocc0 i h).trans_le zero_le_two
  · rw [← he.hasSum_iff hocc0]
    exact hN.congr_fun hocc

/-- **Density matrices from vectors in a form domain.** Let `J : V → L²` be the injective embedding
of a Hilbert space, for example of the domain of a closed form that is bounded below, with the norm
of the form. Let `T = ∑ᵢ |pᵢ⟩⟨pᵢ| + ∑ₖ (|αₖ⟩⟨βₖ| + |βₖ⟩⟨αₖ|)` on `V`. If `J T J*` has the trace `N`
and the bounds `0` and `2`, then it is a density matrix with occupied orbitals `J (e i)`, and
`T = ∑ᵢ nᵢ |eᵢ⟩⟨eᵢ|`. -/
theorem exists_densityMatrix_of_vectors {N : ℝ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : V →L[ℝ] Lp ℝ 2 (volume : Measure R3)) (hJ : Function.Injective J) {ι : Type*} [Countable ι]
    {p : ι → V} (hp : Summable fun i => ‖p i‖ ^ 2) {m : ℕ} {α β : Fin m → V}
    (hN : ∑' i, ‖J (p i)‖ ^ 2 + 2 * ∑ k, ⟪J (α k), J (β k)⟫_ℝ = N)
    (hc : ∀ f, ∑' i, ⟪J (p i), f⟫_ℝ ^ 2 + 2 * ∑ k, ⟪J (α k), f⟫_ℝ * ⟪J (β k), f⟫_ℝ ∈
      Set.Icc 0 (2 * ‖f‖ ^ 2)) :
    ∃ (γ : DensityMatrix ℝ N) (e : ℕ → V),
      (∀ i, γ.occupation i ≠ 0 → J (e i) =ᵐ[volume] γ.orbital i) ∧
      (∀ y, HasSum (fun i => ⟪√(γ.occupation i) • e i, y⟫_ℝ ^ 2)
        (∑' i, ⟪p i, y⟫_ℝ ^ 2 + 2 * ∑ k, ⟪α k, y⟫_ℝ * ⟪β k, y⟫_ℝ)) ∧
      ∀ σ : R3 → ℝ, (∀ᵐ x, HasSum (fun i => J (p i) x ^ 2) (σ x)) →
        γ.HasDensity fun x => σ x + 2 * ∑ k, J (α k) x * J (β k) x := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure R3)) := inferInstance
  obtain ⟨κ, u, ν, w, hν, hw, hwy⟩ := exists_eigenvectors_in_range J hJ (α := α) (β := β)
    hp fun f => (hc f).1
  have : Countable κ := u.orthonormal.countable
  have hν0 : ∀ l, 0 ≤ ν l := fun l => hν l ▸ (hc _).1
  have hν2 : ∀ l, ν l ≤ 2 := fun l => by
    simpa only [← hν, u.orthonormal.1, one_pow, mul_one] using (hc (u l)).2
  have hx : ∀ y, HasSum (fun l => ⟪√(ν l) • w l, y⟫_ℝ ^ 2)
      (∑' i, ⟪p i, y⟫_ℝ ^ 2 + 2 * ∑ k, ⟪α k, y⟫_ℝ * ⟪β k, y⟫_ℝ) := fun y =>
    (hwy y).congr_fun fun l => by
      rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (hν0 l)]
  have hJw : ∀ l, J (√(ν l) • w l) = √(ν l) • u l := fun l => by
    by_cases hl : ν l = 0
    · simp [hl]
    · rw [map_smul, hw l hl]
  have hN' : HasSum ν N := by
    have h1 := hasSum_norm_sq_map hp hx J
    rw [hN] at h1
    refine h1.congr_fun fun l => ?_
    rw [hJw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hν0 l),
      u.orthonormal.1, one_pow, mul_one]
  obtain ⟨γ, j, hj, hγ, hγ0⟩ := exists_densityMatrix_of_orthonormal u.orthonormal hν0 hν2 hN'
  have hjw : ∀ l, Function.extend j w 0 (j l) = w l := fun l => hj.extend_apply _ _ _
  refine ⟨γ, Function.extend j w 0, fun i hi => ?_, fun y => ?_, fun σ hσ => ?_⟩
  · obtain ⟨l, rfl⟩ : i ∈ Set.range j := by_contra fun h => hi (hγ0 i h)
    rw [hjw, hw l ((hγ l).1 ▸ hi), (hγ l).2]
  · rw [← hj.hasSum_iff fun i hi => by simp [hγ0 i hi]]
    exact (hx y).congr_fun fun l => by simp only [Function.comp_apply, hjw, (hγ l).1]
  · -- both densities have the same integral over every set
    have hsq : ∀ f : Lp ℝ 2 (volume : Measure R3), Integrable fun x => f x ^ 2 := fun f =>
      (Lp.memLp f).integrable_sq
    have hset : ∀ (E : Set R3) (f : Lp ℝ 2 (volume : Measure R3)),
        ‖LpToLpRestrictCLM R3 ℝ ℝ volume 2 E f‖ ^ 2 = ∫ x in E, f x ^ 2 := fun E f => by
      rw [← real_inner_self_eq_norm_sq, inner_restrict]
      simp only [← sq]
    have hnorm : ∀ f : Lp ℝ 2 (volume : Measure R3), ∫ x, ‖f x ^ 2‖ = ‖f‖ ^ 2 := fun f => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Real.inner_apply, Real.norm_eq_abs, abs_pow, sq_abs, ← sq]
    obtain ⟨σ₁, i1, s1, hE1⟩ := exists_integrable_hasSum (h := fun i x => J (p i) x ^ 2)
      (fun i => hsq _) (by simpa only [hnorm] using summable_norm_sq_map hp J)
    obtain ⟨σ₂, i2, s2, hE2⟩ := exists_integrable_hasSum
      (h := fun l x => J (√(ν l) • w l) x ^ 2) (fun l => hsq _) (by
        simpa only [hnorm] using (hasSum_norm_sq_map hp hx J).summable)
    have i3 : ∀ k, Integrable fun x => J (α k) x * J (β k) x := fun k =>
      (Lp.memLp (J (α k))).integrable_mul (Lp.memLp (J (β k)))
    have i4 := (integrable_finsetSum Finset.univ fun k _ => i3 k).const_mul 2
    have h1 : σ₂ =ᵐ[volume] fun x => σ₁ x + 2 * ∑ k, J (α k) x * J (β k) x := by
      refine i2.ae_eq_of_forall_setIntegral_eq _ _ (i1.add i4) fun E _ _ => ?_
      have h2 := hasSum_norm_sq_map hp hx (LpToLpRestrictCLM R3 ℝ ℝ volume 2 E ∘L J)
      simp only [ContinuousLinearMap.comp_apply, hset, inner_restrict, (hE1 E).tsum_eq] at h2
      rw [(hE2 E).unique h2, integral_add i1.integrableOn i4.integrableOn, integral_const_mul,
        integral_finsetSum _ fun k _ => (i3 k).integrableOn]
    filter_upwards [h1, s1, s2, hσ, ae_all_iff.2 fun l => Lp.coeFn_smul (√(ν l)) (u l)]
      with x h1 h2 h3 h4 h5
    rw [← hj.hasSum_iff fun i hi => by rw [hγ0 i hi, zero_mul], ← h2.unique h4, ← h1]
    refine h3.congr_fun fun l => ?_
    simp only [Function.comp_apply, (hγ l).1, (hγ l).2, Real.norm_eq_abs, sq_abs]
    rw [hJw, h5, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (hν0 l)]

/-- **The kinetic energy as a norm.** The functions in `H¹(ℝ³)` form a Hilbert space `V` with an
injective map `J` into `L²`. If the occupied orbitals of a density matrix of `N` electrons are
`J (e i)`, then its kinetic energy is `T` if and only if `∑ᵢ nᵢ ‖eᵢ‖² = N + 2 T`. -/
lemma exists_kineticSpace :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (J : V →L[ℝ] Lp ℝ 2 (volume : Measure R3)), Function.Injective J ∧
      (∀ f g, HasH1Gradient f g → ∃ y, J y =ᵐ[volume] f) ∧
      (∀ {y y' f f' g g'}, HasH1Gradient f g → HasH1Gradient f' g' → J y =ᵐ[volume] f →
        J y' =ᵐ[volume] f' → ⟪y, y'⟫_ℝ = (∫ x, f x * f' x) + ∫ x, ∑ i, g i x * g' i x) ∧
      ∀ {N : ℝ} (γ : DensityMatrix ℝ N) (e : ℕ → V) (T : ℝ),
        (∀ i, γ.occupation i ≠ 0 → J (e i) =ᵐ[volume] γ.orbital i) →
        (γ.HasKineticEnergy T ↔ HasSum (fun i => γ.occupation i * ‖e i‖ ^ 2) (N + 2 * T)) := by
  obtain ⟨V, _, _, _, J, hJ, hV, hJV, hin⟩ := exists_sobolevSpace ℝ
  simp only [Real.inner_apply] at hin
  refine ⟨V, _, _, ‹_›, J, hJ, hJV, hin, fun {N} γ e T he => ?_⟩
  have key : ∀ g : ℕ → Fin 3 → R3 → ℝ,
      (∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i)) → ∀ i,
      γ.occupation i * ‖e i‖ ^ 2 = γ.occupation i +
        2 * (γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) := fun g hg i => by
    rcases eq_or_ne (γ.occupation i) 0 with h0 | h0
    · simp [h0]
    · have h2 := γ.orthonormal i i h0 h0
      simp only [Real.inner_apply, ite_true] at h2
      rw [← real_inner_self_eq_norm_sq, hin (hg i h0) (hg i h0) (he i h0) (he i h0), h2]
      simp only [Real.norm_eq_abs, sq_abs, ← pow_two]
      ring
  refine ⟨fun ⟨g, hg, hT⟩ => ?_, fun hS => ?_⟩
  · simp only [key g hg]
    exact γ.trace.add (hT.mul_left 2)
  · choose g hg using fun i => hV (e i)
    have hg1 : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i) := fun i hi =>
      (hg i).congr_ae (he i hi).symm
    refine ⟨g, hg1, ?_⟩
    simp only [key g hg1] at hS
    refine (hasSum_mul_left_iff two_ne_zero).1 ?_
    simpa only [add_sub_cancel_left] using hS.sub γ.trace

/-- **Orbitals.** A factor gives a density matrix with the same density. -/
theorem exists_densityMatrix_of_factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {U : R3 → H}
    {G : Fin 3 → R3 → H} {σ : R3 → ℝ} {T : ℝ} (h : MolecularGround.IsFactor U G σ T) {N : ℝ}
    (hN : ∫ x, σ x = N) :
    ∃ (γ : DensityMatrix ℝ N) (T' : ℝ), γ.HasDensity σ ∧ γ.HasKineticEnergy T' ∧ T' ≤ T := by
  obtain ⟨V, _, _, _, J, hJ, hJV, hin, hkin⟩ := exists_kineticSpace
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable κ := b.orthonormal.countable
  have hU := h.gradient.memLp
  -- the components of `U`
  have hb : ∀ y : H, HasSum (fun i => ⟪b i, y⟫_ℝ ^ 2) (‖y‖ ^ 2) := fun y => by
    simpa only [real_inner_comm y, ← sq, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner y y
  have hg : ∀ i, HasH1Gradient (fun x => ⟪b i, U x⟫_ℝ) fun a x => ⟪b i, G a x⟫_ℝ := fun i =>
    h.gradient.clm (innerSL ℝ (b i))
  choose p hp using fun i => hJV _ _ (hg i)
  have hs : ∀ {W : R3 → H}, MemLp W 2 volume →
      HasSum (fun i => ∫ x, ⟪b i, W x⟫_ℝ ^ 2) (∫ x, ‖W x‖ ^ 2) := fun {W} hW => by
    have i1 : ∀ i, Integrable fun x => ⟪b i, W x⟫_ℝ ^ 2 := fun i =>
      (hW.const_inner (b i)).integrable_sq
    have h5 := hasSum_integral_of_summable_integral_norm i1 (by
      refine summable_of_sum_le (fun i => integral_nonneg fun x => norm_nonneg _)
        (c := ∫ x, ‖W x‖ ^ 2) fun s => ?_
      rw [← integral_finsetSum _ fun i _ => (i1 i).norm]
      refine integral_mono (integrable_finsetSum _ fun i _ => (i1 i).norm)
        (hW.integrable_norm_pow two_ne_zero) fun x => ?_
      simp only [Real.norm_eq_abs, abs_sq]
      exact sum_le_hasSum s (fun i _ => sq_nonneg _) (hb (W x)))
    simpa only [(hb _).tsum_eq] using h5
  have hUN : ∫ x, ‖U x‖ ^ 2 = N := (integral_congr_ae h.density).trans hN
  have hno : ∀ i, ‖J (p i)‖ ^ 2 = ∫ x, ⟪b i, U x⟫_ℝ ^ 2 := fun i => by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae (hp i) (hp i)]
    simp only [Real.inner_apply, ← sq]
  have h1 : HasSum (fun i => ‖p i‖ ^ 2) (N + 2 * (1 / 2 * ∑ a, ∫ x, ‖G a x‖ ^ 2)) := by
    have h5 := (hs hU).add
      (hasSum_sum fun a (_ : a ∈ Finset.univ) => hs (h.gradient.memLp_gradient a))
    rw [hUN] at h5
    convert h5 using 1
    · ext i
      rw [← real_inner_self_eq_norm_sq, hin (hg i) (hg i) (hp i) (hp i),
        integral_finsetSum _ fun a _ => by
          simpa only [← sq] using ((hg i).memLp_gradient a).integrable_sq]
      simp only [← sq]
    · ring
  have h2 : ∀ i (f : Lp ℝ 2 (volume : Measure R3)),
      ⟪J (p i), f⟫_ℝ = ⟪b i, ∫ x, f x • U x⟫_ℝ := fun i f => by
    rw [inner_eq_integral_of_ae (hp i) .rfl,
      ← integral_inner (L2Limit.integrable_smul (Lp.memLp f) hU)]
    simp only [Real.inner_apply, real_inner_smul_right, mul_comm]
  obtain ⟨γ, e, he, h3, h4⟩ := exists_densityMatrix_of_vectors (N := N) J hJ h1.summable
    (α := Fin.elim0) (β := Fin.elim0) (by simpa [hno, (hs hU).tsum_eq] using hUN) fun f => by
      have h5 := h.cap f (Lp.memLp f)
      rw [← real_inner_self_eq_norm_sq f, inner_eq_integral_of_ae (𝕜 := ℝ) .rfl .rfl]
      simp only [h2, (hb _).tsum_eq, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
        Real.inner_apply, ← sq]
      exact ⟨sq_nonneg _, h5⟩
  refine ⟨γ, _, ?_, (hkin γ e _ he).2 ?_, h.kinetic⟩
  · have h5 := h4 σ (by
      filter_upwards [h.density, ae_all_iff.2 hp] with x h6 h7
      simpa only [h7, h6] using hb (U x))
    simpa using h5
  · have h5 := hasSum_norm_sq_map h1.summable h3 (.id ℝ V)
    simpa [h1.tsum_eq, norm_smul, mul_pow, Real.sq_sqrt (γ.occupation_nonneg _)] using h5

/-- **The root of a density matrix as a factor.** The values are in `L²(ℝ³)`, and the operator with
the kernel `U x y` is symmetric. The coordinates of `U` for the vectors `v i` are the orbitals times
the roots of their occupations. -/
theorem DensityMatrix.exists_factor_of_gradient {N : ℝ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ}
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
theorem DensityMatrix.exists_factor {N : ℝ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ} {T : ℝ}
    (hσ : γ.HasDensity σ) (hT : γ.HasKineticEnergy T) :
    ∃ (U : R3 → Lp ℝ 2 (volume : Measure R3)) (G : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)),
      IsFactor U G σ T ∧
        ∀ p q : Lp ℝ 2 (volume : Measure R3), ⟪∫ x, p x • U x, q⟫_ℝ = ⟪∫ x, q x • U x, p⟫_ℝ := by
  obtain ⟨g, hg, hT⟩ := hT
  obtain ⟨-, U, G, h, -, -, -, h'⟩ := γ.exists_factor_of_gradient hσ hg hT
  exact ⟨U, G, h, h'⟩


/-- Convex mixtures of finite kinetic trials can vary the trace. -/
theorem canMixKineticTrials : CanMixKineticTrials := by
  intro N M T U ρ σ γ η hd hk hd' hk' a b ha hb hab
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure R3)) := inferInstance
  have : TopologicalSpace.SeparableSpace
      (WithLp 2 (Lp ℝ 2 (volume : Measure R3) × Lp ℝ 2 (volume : Measure R3))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  obtain ⟨U₁, G₁, h, _⟩ := γ.exists_factor hd hk
  obtain ⟨U₂, G₂, h', _⟩ := η.exists_factor hd' hk'
  have hmass : ∫ x, (a * ρ x + b * σ x) = a * N + b * M := by
    have hρi : Integrable ρ := by
      exact (h.gradient.memLp.integrable_norm_pow two_ne_zero).congr h.density
    have hσi : Integrable σ := by
      exact (h'.gradient.memLp.integrable_norm_pow two_ne_zero).congr h'.density
    rw [integral_add (hρi.const_mul _) (hσi.const_mul _), integral_const_mul,
      integral_const_mul, γ.integral_density hd, η.integral_density hd']
  exact exists_densityMatrix_of_factor (h.combine h' ha hb hab) hmass

end MolecularGround.Fractional
