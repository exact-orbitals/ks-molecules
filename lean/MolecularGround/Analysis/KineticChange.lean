module

public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.FormChange
public import MolecularGround.Analysis.SobolevSpace

/-!
# Density matrices with finite kinetic energy

For a density matrix of `N` electrons with kinetic energy `T` the sum of the squares of the norms of
the orbitals in `H¹`, with the occupations as weights, is `N + 2 T` (`exists_kineticSpace`). So the
theorems about density matrices from vectors in a form domain also give the kinetic energy. This
is used for changes of finite rank (`DensityMatrix.exists_densityMatrix_add`), and for the orbitals
of a factor `U`, where the vectors are the components of `U` in an orthonormal basis
(`IsFactor.exists_densityMatrix`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- **The kinetic energy as a norm.** The functions in `H¹(ℝ³)` form a Hilbert space `V` with an
injective map `J` into `L²`. If the occupied orbitals of a density matrix of `N` electrons are
`J (e i)`, then its kinetic energy is `T` if and only if `∑ᵢ nᵢ ‖eᵢ‖² = N + 2 T`. -/
lemma exists_kineticSpace :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (J : V →L[ℝ] Lp ℝ 2 (volume : Measure R3)), Function.Injective J ∧
      (∀ f g, HasH1Gradient f g → ∃ y, J y =ᵐ[volume] f) ∧
      (∀ {y y' f f' g g'}, HasH1Gradient f g → HasH1Gradient f' g' → J y =ᵐ[volume] f →
        J y' =ᵐ[volume] f' → ⟪y, y'⟫_ℝ = (∫ x, f x * f' x) + ∫ x, ∑ i, g i x * g' i x) ∧
      ∀ {N : ℕ} (γ : DensityMatrix ℝ N) (e : ℕ → V) (T : ℝ),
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

/-- **Changes of finite rank.** If a density matrix changes by `∑ₖ (|aₖ⟩⟨bₖ| + |bₖ⟩⟨aₖ|)` and keeps
the trace and the bounds `0` and `2`, then the result is a density matrix with the expected density
and kinetic energy. -/
theorem DensityMatrix.exists_densityMatrix_add {N : ℕ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ} {T : ℝ}
    (hσ : γ.HasDensity σ) (hT : γ.HasKineticEnergy T)
    {m : ℕ} {a b : Fin m → R3 → ℝ} {ga gb : Fin m → Fin 3 → R3 → ℝ}
    (ha : ∀ k, HasH1Gradient (a k) (ga k)) (hb : ∀ k, HasH1Gradient (b k) (gb k))
    (htr : ∑ k, ∫ x, a k x * b k x = 0)
    (hcap : ∀ f : R3 → ℝ, MemLp f 2 volume →
      ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
        2 * ∑ k, (∫ x, a k x * f x) * ∫ x, b k x * f x ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) :
    ∃ γ' : DensityMatrix ℝ N, γ'.HasDensity (fun x => σ x + 2 * ∑ k, a k x * b k x) ∧
      γ'.HasKineticEnergy (T + ∑ k, ∫ x, ∑ i, ga k i x * gb k i x) := by
  obtain ⟨V, _, _, _, J, hJ, hJV, hin, hkin⟩ := exists_kineticSpace
  have h1 : ∀ i, ∃ y : V, γ.occupation i ≠ 0 → J y =ᵐ[volume] γ.orbital i := fun i => by
    by_cases h : γ.occupation i = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨g, hg, -⟩ := id hT
      exact (hJV _ _ (hg i h)).imp fun y hy _ => hy
  choose e he using h1
  choose α hα using fun k => hJV _ _ (ha k)
  choose β hβ using fun k => hJV _ _ (hb k)
  have hL : ∀ {f f' : Lp ℝ 2 (volume : Measure R3)} {k k' : R3 → ℝ}, f =ᵐ[volume] k →
      f' =ᵐ[volume] k' → ⟪f, f'⟫_ℝ = ∫ x, k x * k' x := fun h h' => by
    simpa only [Real.inner_apply] using inner_eq_integral_of_ae (𝕜 := ℝ) h h'
  obtain ⟨γ', e', he', hS', hd⟩ := γ.exists_densityMatrix_add_form J hJ he ((hkin γ e T he).1 hT)
    (α := α) (β := β) (by simpa only [hL (hα _) (hβ _)] using htr) fun f => by
      rw [← real_inner_self_eq_norm_sq, hL .rfl .rfl]
      have h1 : ∀ i, γ.occupation i * ⟪J (e i), f⟫_ℝ ^ 2 =
          γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 := fun i => by
        by_cases hi : γ.occupation i = 0
        · simp [hi]
        · rw [hL (he i hi) .rfl]
      simpa only [h1, hL (hα _) .rfl, hL (hβ _) .rfl, ← sq] using hcap f (Lp.memLp f)
  refine ⟨γ', ?_, (hkin γ' e' _ he').2 ?_⟩
  · filter_upwards [hd σ hσ, ae_all_iff.2 hα, ae_all_iff.2 hβ] with x h1 h2 h3
    simpa only [h2, h3] using h1
  · simpa only [fun k => hin (ha k) (hb k) (hα k) (hβ k), Finset.sum_add_distrib, htr, zero_add,
      mul_add, add_assoc] using hS'

/-- **Orbitals.** A factor gives a density matrix with the same density. -/
theorem IsFactor.exists_densityMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {U : R3 → H}
    {G : Fin 3 → R3 → H} {σ : R3 → ℝ} {T : ℝ} (h : IsFactor U G σ T) {N : ℕ}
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

end MolecularGround
