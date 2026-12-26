module

public import MolecularGround.Analysis.L2Limit
public import MolecularGround.Statements.Potential

/-!
# Density matrices from vectors in a form domain

Let `J : V → L²` be an injective embedding of a Hilbert space, for example of `H¹`, or of the domain
of a closed form that is bounded below, and let
`T = ∑ᵢ |pᵢ⟩⟨pᵢ| + ∑ₖ (|αₖ⟩⟨βₖ| + |βₖ⟩⟨αₖ|)` with vectors in `V`, where the second sum is finite. If
`J T J*` is not negative, its eigenvectors are in the range of `J`, because `J T J* u = ν u` gives
`u = J (ν⁻¹ T J* u)` (`exists_eigenvectors_in_range`). The trace of `M T M*` does not depend on the
vectors that are used to write `T` (`hasSum_norm_sq_map`). With `J` and with the restriction to a
set in the place of `M`, this gives the number of electrons and the density
(`exists_densityMatrix_of_vectors`).

A density matrix `γ` with orbitals in the range of `J` is `J T J*` with `T = ∑ᵢ nᵢ |eᵢ⟩⟨eᵢ|`, and
`∑ᵢ nᵢ ‖eᵢ‖²` is the trace of `T`. So a change of finite rank with vectors in the range of `J` gives
a density matrix of the same kind (`DensityMatrix.exists_densityMatrix_add_form`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

/-- Tonelli's theorem for series. -/
lemma hasSum_of_hasSum_swap {κ ω : Type*} {f : κ → ω → ℝ} (h0 : ∀ l j, 0 ≤ f l j) {a : κ → ℝ}
    {b : ω → ℝ} {S : ℝ} (ha : ∀ l, HasSum (f l) (a l)) (hb : ∀ j, HasSum (fun l => f l j) (b j))
    (hS : HasSum b S) : HasSum a S := by
  have h1 : Summable fun p : ω × κ => f p.2 p.1 :=
    (summable_prod_of_nonneg fun p => h0 _ _).2
      ⟨fun j => (hb j).summable, by simpa only [(hb _).tsum_eq] using hS.summable⟩
  have h2 : HasSum (fun p : ω × κ => f p.2 p.1) S := by
    rw [hS.unique (h1.hasSum.prod_fiberwise hb)]
    exact h1.hasSum
  exact ((Equiv.prodComm κ ω).hasSum_iff.2 h2).prod_fiberwise ha

section Eigenvectors

open Module Module.End

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compact symmetric operator has an orthonormal basis of eigenvectors. -/
lemma exists_eigenvector_basis {T : H →L[ℝ] H} (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (κ : Type u) (b : HilbertBasis κ ℝ H) (n : κ → ℝ), ∀ i, T (b i) = n i • b i := by
  classical
  let V (μ : ℝ) := eigenspace (T : Module.End ℝ H) μ
  have hc : ∀ μ, IsClosed (V μ : Set H) := fun μ => T.isClosed_eigenspace μ
  have : ∀ μ, CompleteSpace (V μ) := fun μ => (hc μ).isComplete.completeSpace_coe
  choose w b hb using fun μ => exists_hilbertBasis ℝ (V μ)
  let v : (Σ μ, w μ) → H := fun i => (b i.1 i.2 : H)
  have ho : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal
  let S := Submodule.span ℝ (Set.range v)
  have hV : ∀ μ, V μ ≤ S.topologicalClosure := fun μ y hy => by
    have h1 := ((b μ).hasSum_repr ⟨y, hy⟩).map (V μ).subtypeL (V μ).subtypeL.continuous
    refine S.isClosed_topologicalClosure.mem_of_tendsto h1 (.of_forall fun s =>
      Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩))
  have hz : Sᗮ = ⊥ := by
    refine bot_unique (le_trans ?_ (T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs).le)
    rw [← Submodule.orthogonal_closure S]
    exact Submodule.orthogonal_le (iSup_le hV)
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot ho hz, fun i => i.1, fun i => ?_⟩
  have h1 := mem_eigenspace_iff.1 (b i.1 i.2).2
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact h1

omit [CompleteSpace H] in
lemma _root_.Orthonormal.countable [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    (fun i j hij => ?_) (fun i => Metric.isOpen_ball) fun i => ⟨v i, by simp⟩
  refine Metric.ball_disjoint_ball ?_
  have h1 : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hv.1, hv.1, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

end Eigenvectors

section HilbertSpace

universe v

variable {V : Type*} {L : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] {m : ℕ} {ι : Type*} {p : ι → V}
  {α β : Fin m → V}

omit [CompleteSpace V] [CompleteSpace L] in
lemma summable_norm_sq_map (hp : Summable fun i => ‖p i‖ ^ 2) (M : V →L[ℝ] L) :
    Summable fun i => ‖M (p i)‖ ^ 2 :=
  (hp.mul_left (‖M‖ ^ 2)).of_nonneg_of_le (fun i => sq_nonneg _) fun i => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2

/-- **The trace.** If `∑ₗ |xₗ⟩⟨xₗ| = ∑ᵢ |pᵢ⟩⟨pᵢ| + ∑ₖ (|αₖ⟩⟨βₖ| + |βₖ⟩⟨αₖ|)`, then the traces are
equal, also after a linear map `M`. -/
lemma hasSum_norm_sq_map (hp : Summable fun i => ‖p i‖ ^ 2) {κ : Type*} {x : κ → V}
    (hx : ∀ y, HasSum (fun l => ⟪x l, y⟫_ℝ ^ 2)
      (∑' i, ⟪p i, y⟫_ℝ ^ 2 + 2 * ∑ k, ⟪α k, y⟫_ℝ * ⟪β k, y⟫_ℝ)) (M : V →L[ℝ] L) :
    HasSum (fun l => ‖M (x l)‖ ^ 2)
      (∑' i, ‖M (p i)‖ ^ 2 + 2 * ∑ k, ⟪M (α k), M (β k)⟫_ℝ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ L
  have h1 : ∀ z : L, HasSum (fun j => ⟪z, b j⟫_ℝ ^ 2) (‖z‖ ^ 2) := fun z => by
    simpa only [real_inner_comm z, ← sq, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner z z
  have h2 := summable_norm_sq_map hp M
  refine hasSum_of_hasSum_swap (f := fun l j => ⟪M (x l), b j⟫_ℝ ^ 2)
    (b := fun j => ∑' i, ⟪M (p i), b j⟫_ℝ ^ 2 + 2 * ∑ k, ⟪M (α k), b j⟫_ℝ * ⟪M (β k), b j⟫_ℝ)
    (fun l j => sq_nonneg _) (fun l => h1 _) (fun j => ?_)
    (HasSum.add ?_ ((hasSum_sum fun k _ => ?_).mul_left 2))
  · simpa only [ContinuousLinearMap.adjoint_inner_right] using hx (M.adjoint (b j))
  · refine hasSum_of_hasSum_swap (f := fun j i => ⟪M (p i), b j⟫_ℝ ^ 2) (fun j i => sq_nonneg _)
      (fun j => (h2.of_nonneg_of_le (fun i => sq_nonneg _) fun i => ?_).hasSum) (fun i => h1 _)
      h2.hasSum
    exact le_hasSum (h1 (M (p i))) j fun _ _ => sq_nonneg _
  · simpa only [real_inner_comm (M (β k))] using b.hasSum_inner_mul_inner (M (α k)) (M (β k))

/-- **Eigenvectors in the form domain.** Let `J` be an injective map from `V` to `L`, and let
`T = ∑ᵢ |pᵢ⟩⟨pᵢ| + ∑ₖ (|αₖ⟩⟨βₖ| + |βₖ⟩⟨αₖ|)` on `V`. If `J T J*` is not negative, its eigenvectors
`uₗ` with eigenvalues `νₗ ≠ 0` are `J wₗ` with `T = ∑ₗ νₗ |wₗ⟩⟨wₗ|`. -/
lemma exists_eigenvectors_in_range (J : V →L[ℝ] L) (hJ : Function.Injective J)
    (hp : Summable fun i => ‖p i‖ ^ 2)
    (h0 : ∀ f, 0 ≤ ∑' i, ⟪J (p i), f⟫_ℝ ^ 2 + 2 * ∑ k, ⟪J (α k), f⟫_ℝ * ⟪J (β k), f⟫_ℝ) :
    ∃ (κ : Type v) (u : HilbertBasis κ ℝ L) (ν : κ → ℝ) (w : κ → V),
      (∀ l, ν l = ∑' i, ⟪J (p i), u l⟫_ℝ ^ 2 + 2 * ∑ k, ⟪J (α k), u l⟫_ℝ * ⟪J (β k), u l⟫_ℝ) ∧
      (∀ l, ν l ≠ 0 → J (w l) = u l) ∧
      ∀ y, HasSum (fun l => ν l * ⟪w l, y⟫_ℝ ^ 2)
        (∑' i, ⟪p i, y⟫_ℝ ^ 2 + 2 * ∑ k, ⟪α k, y⟫_ℝ * ⟪β k, y⟫_ℝ) := by
  let R : V → V → V →L[ℝ] V := fun x y => InnerProductSpace.rankOne ℝ x y
  have hR : ∀ x y z, R x y z = ⟪y, z⟫_ℝ • x := fun x y z => rfl
  have hs : Summable fun i => R (p i) (p i) := .of_norm (by
    simpa only [R, InnerProductSpace.norm_rankOne, ← sq] using hp)
  let T : V →L[ℝ] V := ∑' i, R (p i) (p i) + ∑ k, (R (α k) (β k) + R (β k) (α k))
  have hT : ∀ y z, HasSum (fun i => ⟪p i, y⟫_ℝ * ⟪p i, z⟫_ℝ)
      (⟪T y, z⟫_ℝ - ∑ k, (⟪β k, y⟫_ℝ * ⟪α k, z⟫_ℝ + ⟪α k, y⟫_ℝ * ⟪β k, z⟫_ℝ)) := fun y z => by
    have h1 := hs.hasSum.mapL ((innerSL ℝ z).comp (ContinuousLinearMap.apply ℝ V y))
    convert h1 using 1
    · ext i
      simp [hR, real_inner_comm z]
    · simp [T, hR, inner_add_right, inner_sum, real_inner_smul_right, real_inner_comm z]
  have hTy : ∀ y, ⟪T y, y⟫_ℝ =
      ∑' i, ⟪p i, y⟫_ℝ ^ 2 + 2 * ∑ k, ⟪α k, y⟫_ℝ * ⟪β k, y⟫_ℝ := fun y => by
    have h1 := (hT y y).tsum_eq
    simp only [← sq] at h1
    rw [h1, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, sub_zero]
    intro k _
    ring
  have hTs : ∀ y z, ⟪T y, z⟫_ℝ = ⟪T z, y⟫_ℝ := fun y z => by
    have h1 := (hT y z).unique ((hT z y).congr_fun fun i => mul_comm _ _)
    have h2 : ∑ k, (⟪β k, y⟫_ℝ * ⟪α k, z⟫_ℝ + ⟪α k, y⟫_ℝ * ⟪β k, z⟫_ℝ) =
        ∑ k, (⟪β k, z⟫_ℝ * ⟪α k, y⟫_ℝ + ⟪α k, z⟫_ℝ * ⟪β k, y⟫_ℝ) :=
      Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hTc : IsCompactOperator T := by
    let C := compactOperator (RingHom.id ℝ) V V
    have hRC : ∀ x y, R x y ∈ C := fun x y => (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℝ x)).comp_clm (innerSL ℝ y)
    have h1 : IsClosed (C : Set (V →L[ℝ] V)) := isClosed_setOfPred_isCompactOperator
    exact C.add_mem (h1.mem_of_tendsto hs.hasSum (.of_forall fun s =>
      C.sum_mem fun i _ => hRC _ _)) (C.sum_mem fun k _ => C.add_mem (hRC _ _) (hRC _ _))
  let J' := J.adjoint
  have hJ' : ∀ y f, ⟪y, J' f⟫_ℝ = ⟪J y, f⟫_ℝ := fun y f => J.adjoint_inner_right y f
  have hK : ∀ f f', ⟪J (T (J' f)), f'⟫_ℝ = ⟪T (J' f), J' f'⟫_ℝ := fun f f' => (hJ' _ _).symm
  obtain ⟨κ, u, ν, hu⟩ := exists_eigenvector_basis (T := J ∘L T ∘L J')
    ((hTc.comp_clm J').clm_comp J) fun f f' =>
      (hK f f').trans ((hTs _ _).trans ((hK f' f).symm.trans (real_inner_comm _ _)))
  replace hu : ∀ l, J (T (J' (u l))) = ν l • u l := hu
  have hν : ∀ l, ν l = ⟪T (J' (u l)), J' (u l)⟫_ℝ := fun l => by
    rw [← hK, hu, real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1]
    simp
  have hP : ∀ f, 0 ≤ ⟪T (J' f), J' f⟫_ℝ := fun f => by
    simpa only [hTy, hJ'] using h0 f
  let w : κ → V := fun l => (ν l)⁻¹ • T (J' (u l))
  have hw : ∀ l, ν l ≠ 0 → J (w l) = u l := fun l hl => by
    simp only [w, map_smul, hu, smul_smul, inv_mul_cancel₀ hl, one_smul]
  refine ⟨κ, u, ν, w, fun l => by simpa only [hTy, hJ'] using hν l, hw, fun y => ?_⟩
  rw [← hTy]
  -- the identity on the range of the adjoint
  have h1 : ∀ f, HasSum (fun l => ν l * ⟪w l, J' f⟫_ℝ ^ 2) ⟪T (J' f), J' f⟫_ℝ := fun f => by
    rw [← hK]
    refine (u.hasSum_inner_mul_inner (J (T (J' f))) f).congr_fun fun l => ?_
    have h2 : ⟪J (T (J' f)), u l⟫_ℝ = ν l * ⟪u l, f⟫_ℝ := by
      rw [hK, hTs, ← hK, hu, real_inner_smul_left]
    rw [h2, hJ']
    by_cases hl : ν l = 0
    · simp [hl]
    · rw [hw l hl]
      ring
  have hν0 : ∀ l, 0 ≤ ν l := fun l => hν l ▸ hP _
  have hD : DenseRange J' := by
    have h2 := J.orthogonal_ker
    rw [LinearMap.ker_eq_bot.2 hJ, Submodule.bot_orthogonal_eq_top] at h2
    intro z
    have h3 : z ∈ (J'.range).topologicalClosure := h2 ▸ Submodule.mem_top
    exact h3
  have h2 : ∀ (s : Finset κ) z, ∑ l ∈ s, ν l * ⟪w l, z⟫_ℝ ^ 2 ≤ ⟪T z, z⟫_ℝ := fun s z =>
    hD.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun f =>
      sum_le_hasSum s (fun l _ => mul_nonneg (hν0 l) (sq_nonneg _)) (h1 f)
  refine hasSum_of_isLUB_of_nonneg _ (fun l => mul_nonneg (hν0 l) (sq_nonneg _))
    ⟨by rintro _ ⟨s, rfl⟩; exact h2 s y, fun c hc => ?_⟩
  have h3 : ∀ z, ⟪T y, y⟫_ℝ ≤ c + 2 * ⟪T (y - z), y - z⟫_ℝ := fun z =>
    hD.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun f => by
      have h4 := ((((h1 f).const_sub ⟪T (J' f), J' f⟫_ℝ).const_mul 2).const_add c).add_const
        (2 * ⟪T (y - J' f), y - J' f⟫_ℝ)
      rw [sub_self, mul_zero, add_zero] at h4
      refine ge_of_tendsto' h4 fun s => ?_
      have h5 := h2 s ((2 : ℝ) • J' f - y)
      have h6 := hc ⟨s, rfl⟩
      have h7 : 0 ≤ ∑ l ∈ s, ν l * ⟪w l, y - J' f⟫_ℝ ^ 2 :=
        Finset.sum_nonneg fun l _ => mul_nonneg (hν0 l) (sq_nonneg _)
      have h8 : ∑ l ∈ s, ν l * ⟪w l, (2 : ℝ) • J' f - y⟫_ℝ ^ 2 + ∑ l ∈ s, ν l * ⟪w l, y⟫_ℝ ^ 2 =
          2 * ∑ l ∈ s, ν l * ⟪w l, J' f⟫_ℝ ^ 2 + 2 * ∑ l ∈ s, ν l * ⟪w l, y - J' f⟫_ℝ ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, inner_sub_right,
          real_inner_smul_right]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right] at h5 h6 h7 h8 ⊢
      linarith
  simpa using h3 y

end HilbertSpace

/-- A series of functions with a finite sum of the integrals converges almost everywhere, and it can
be integrated over every set term by term. -/
lemma exists_integrable_hasSum {ι : Type*} [Countable ι] {h : ι → R3 → ℝ}
    (hi : ∀ l, Integrable (h l)) (hs : Summable fun l => ∫ x, ‖h l x‖) :
    ∃ F, Integrable F ∧ (∀ᵐ x, HasSum (fun l => h l x) (F x)) ∧
      ∀ E, HasSum (fun l => ∫ x in E, h l x) (∫ x in E, F x) := by
  let f : ι → Lp ℝ 1 (volume : Measure R3) := fun l => (hi l).toL1 (h l)
  have h1 : ∑' l, ‖f l‖ₑ ≠ ⊤ := tsum_eNorm_ne_top_iff_summable_norm.2 (by
    simpa only [f, L1.norm_of_fun_eq_integral_norm] using hs)
  have h2 : ∀ᵐ x, HasSum (fun l => h l x) ((∑' l, f l : Lp ℝ 1 (volume : Measure R3)) x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum h1, ae_all_iff.2 fun l => (hi l).coeFn_toL1] with x hx hx'
    simpa only [f, hx'] using hx
  refine ⟨_, L1.integrable_coeFn _, h2, fun E => ?_⟩
  have h3 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict E)
    (fun l => (hi l).restrict) (hs.of_nonneg_of_le (fun l => integral_nonneg fun _ => norm_nonneg _)
      fun l => setIntegral_le_integral (hi l).norm (ae_of_all _ fun _ => norm_nonneg _))
  rwa [integral_congr_ae (ae_restrict_of_ae (h2.mono fun x hx => hx.tsum_eq))] at h3

/-- The inner product of two restrictions. -/
lemma inner_restrict (E : Set R3) (f f' : Lp ℝ 2 (volume : Measure R3)) :
    ⟪LpToLpRestrictCLM R3 ℝ ℝ volume 2 E f, LpToLpRestrictCLM R3 ℝ ℝ volume 2 E f'⟫_ℝ =
      ∫ x in E, f x * f' x := by
  rw [inner_eq_integral_of_ae (LpToLpRestrictCLM_coeFn ℝ E f) (LpToLpRestrictCLM_coeFn ℝ E f')]
  simp only [Real.inner_apply]

/-- A density matrix from an orthonormal family in `L²` and its occupations. -/
lemma exists_densityMatrix_of_orthonormal {N : ℕ} {κ : Type*} [Countable κ]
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
theorem exists_densityMatrix_of_vectors {N : ℕ} {V : Type*}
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

/-- **Changes of finite rank in a form domain.** If a density matrix with occupied orbitals
`J (e i)` changes by `∑ₖ (|Jαₖ⟩⟨Jβₖ| + |Jβₖ⟩⟨Jαₖ|)`, and the change keeps the trace and the bounds
`0` and `2`, then the result is a density matrix with occupied orbitals in the range of `J`.
Its density and the sum of the squares of the norms in `V` change as expected. -/
theorem DensityMatrix.exists_densityMatrix_add_form {N : ℕ} (γ : DensityMatrix ℝ N) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : V →L[ℝ] Lp ℝ 2 (volume : Measure R3)) (hJ : Function.Injective J) {e : ℕ → V}
    (he : ∀ i, γ.occupation i ≠ 0 → J (e i) =ᵐ[volume] γ.orbital i) {S : ℝ}
    (hS : HasSum (fun i => γ.occupation i * ‖e i‖ ^ 2) S) {m : ℕ} {α β : Fin m → V}
    (htr : ∑ k, ⟪J (α k), J (β k)⟫_ℝ = 0)
    (hcap : ∀ f, ∑' i, γ.occupation i * ⟪J (e i), f⟫_ℝ ^ 2 +
      2 * ∑ k, ⟪J (α k), f⟫_ℝ * ⟪J (β k), f⟫_ℝ ∈ Set.Icc 0 (2 * ‖f‖ ^ 2)) :
    ∃ (γ' : DensityMatrix ℝ N) (e' : ℕ → V),
      (∀ i, γ'.occupation i ≠ 0 → J (e' i) =ᵐ[volume] γ'.orbital i) ∧
      HasSum (fun i => γ'.occupation i * ‖e' i‖ ^ 2) (S + 2 * ∑ k, ⟪α k, β k⟫_ℝ) ∧
      ∀ σ, γ.HasDensity σ → γ'.HasDensity fun x => σ x + 2 * ∑ k, J (α k) x * J (β k) x := by
  have hn := fun i => Real.sq_sqrt (γ.occupation_nonneg i)
  let p : ℕ → V := fun i => √(γ.occupation i) • e i
  have hp2 : ∀ i, ‖p i‖ ^ 2 = γ.occupation i * ‖e i‖ ^ 2 := fun i => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn]
  have hps : Summable fun i => ‖p i‖ ^ 2 := by simpa only [hp2] using hS.summable
  have hN : ∑' i, ‖J (p i)‖ ^ 2 = N := by
    rw [← γ.trace.tsum_eq]
    refine tsum_congr fun i => ?_
    by_cases hi : γ.occupation i = 0
    · simp [p, hi]
    · have h2 := γ.orthonormal i i hi hi
      rw [ite_eq_left rfl] at h2
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn,
        ← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae (he i hi) (he i hi), h2, mul_one]
  obtain ⟨γ', e', h1, h2, h3⟩ := exists_densityMatrix_of_vectors (N := N) J hJ hps
    (α := α) (β := β) (by rw [hN, htr, mul_zero, add_zero]) fun f => by
      simpa only [p, map_smul, real_inner_smul_left, mul_pow, hn] using hcap f
  refine ⟨γ', e', h1, ?_, fun σ hσ => ?_⟩
  · have h4 := hasSum_norm_sq_map hps h2 (.id ℝ V)
    simpa only [ContinuousLinearMap.id_apply, hp2, hS.tsum_eq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (γ'.occupation_nonneg _)] using h4
  · refine h3 σ ?_
    filter_upwards [hσ, ae_all_iff.2 fun i => Lp.coeFn_smul (√(γ.occupation i)) (J (e i)),
      ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with x h4 h5 h6
    refine h4.congr_fun fun i => ?_
    rw [map_smul, h5, Pi.smul_apply, smul_eq_mul, mul_pow, hn]
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · rw [h6 i hi, Real.norm_eq_abs, sq_abs]

end MolecularGround
