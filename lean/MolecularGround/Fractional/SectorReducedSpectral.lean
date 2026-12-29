module

public import MolecularGround.Fractional.SectorReducedTrace
public import MolecularGround.Fractional.SectorPauliBound

/-!
# Natural orbitals of a finite-mean Fock ensemble

A positive operator with finite diagonal sum is a norm-convergent sum of
rank-one operators built from its square root. Its compact spectral
resolution therefore supplies a density matrix with the prescribed trace.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ComplexOrder ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace ReducedProbe

variable {ι : Type}

lemma basis_countable (b : HilbertBasis ι ℂ SpatialL2) : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology SpatialL2 := inferInstance
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
    (fun i j hij => ?_) (fun i => Metric.isOpen_ball) fun i => ⟨b i, by simp⟩
  refine Metric.ball_disjoint_ball ?_
  have h1 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1, b.orthonormal.1, b.orthonormal.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
lemma compact_of_trace (b : HilbertBasis ι ℂ H) (hp : A.IsPositive)
    (ht : Summable (fun i => (inner ℂ (b i) (A (b i))).re)) : IsCompactOperator A := by
  let S := CFC.sqrt A
  have hS : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSymmetric
  have hSS : ∀ x, S (S x) = A x := fun x =>
    DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hp)) x
  have hd (i) : (inner ℂ (b i) (A (b i))).re = ‖S (b i)‖ ^ 2 := by
    rw [← hSS, ← hS]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  let R (i) := InnerProductSpace.rankOne ℂ (S (b i)) (S (b i))
  have hs : Summable R := .of_norm (by
    simpa only [hd, R, InnerProductSpace.norm_rankOne, ← sq] using ht)
  have he : (∑' i, R i) = A := by
    apply ContinuousLinearMap.ext
    intro x
    refine ((ContinuousLinearMap.apply ℂ H x).hasSum hs.hasSum).unique ?_
    rw [← hSS]
    refine (S.hasSum (b.hasSum_repr (S x))).congr_fun fun i => ?_
    change inner ℂ (S (b i)) x • S (b i) = _
    rw [hS, map_smul, b.repr_apply_apply]
  let C := compactOperator (RingHom.id ℂ) H H
  have hC : IsClosed (C : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  rw [← he]
  exact hC.mem_of_tendsto hs.hasSum (.of_forall fun s =>
    C.sum_mem fun i _ => (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (S (b i)))).comp_clm (innerSL ℂ (S (b i))))


open Module Module.End

lemma exists_eigenvector_basis (hT : IsCompactOperator A) (hs : A.IsSymmetric) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ H) (n : κ → ℂ), ∀ i, A (b i) = n i • b i := by
  classical
  let V (μ : ℂ) := eigenspace (A : Module.End ℂ H) μ
  have hc : ∀ μ, IsClosed (V μ : Set H) := fun μ => A.isClosed_eigenspace μ
  have : ∀ μ, CompleteSpace (V μ) := fun μ => (hc μ).isComplete.completeSpace_coe
  choose w b hb using fun μ => exists_hilbertBasis ℂ (V μ)
  let v : (Σ μ, w μ) → H := fun i => (b i.1 i.2 : H)
  have ho : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal
  let S := Submodule.span ℂ (Set.range v)
  have hV : ∀ μ, V μ ≤ S.topologicalClosure := fun μ y hy => by
    have h1 := ((b μ).hasSum_repr ⟨y, hy⟩).map (V μ).subtypeL (V μ).subtypeL.continuous
    refine S.isClosed_topologicalClosure.mem_of_tendsto h1 (.of_forall fun s =>
      Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩))
  have hz : Sᗮ = ⊥ := by
    refine bot_unique (le_trans ?_ (A.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs).le)
    rw [← Submodule.orthogonal_closure S]
    exact Submodule.orthogonal_le (iSup_le hV)
  refine ⟨Σ μ, w μ, HilbertBasis.mkOfOrthogonalEqBot ho hz, fun i => i.1, fun i => ?_⟩
  have h1 := mem_eigenspace_iff.1 (b i.1 i.2).2
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact h1

end

/-- A density matrix from an orthonormal family in `L²` and its occupations. -/
lemma exists_densityMatrix_of_orthonormal {N : ℝ} {κ : Type*} [Countable κ]
    {u : κ → SpatialL2} (hu : Orthonormal ℂ u) {ν : κ → ℝ} (h0 : ∀ l, 0 ≤ ν l)
    (h2 : ∀ l, ν l ≤ 2) (hN : HasSum ν N) :
    ∃ (γ : DensityMatrix ℂ N) (e : κ → ℕ), Function.Injective e ∧
      (∀ l, γ.occupation (e l) = ν l ∧ γ.orbital (e l) = u l) ∧
      ∀ i ∉ Set.range e, γ.occupation i = 0 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat κ
  let occ : ℕ → ℝ := Function.extend e ν 0
  let orb : ℕ → R3 → ℂ := Function.extend e (fun l => ⇑(u l)) 0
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

end ReducedProbe

namespace FockEnsemble

variable {Γ : FockEnsemble} {N : ℝ}

theorem reducedOperator_compact (hΓ : Γ.HasMean N) : IsCompactOperator Γ.reducedOperator := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ SpatialL2
  have : Countable ι := ReducedProbe.basis_countable b
  exact ReducedProbe.compact_of_trace b (Γ.reducedOperator_positive hΓ)
    (Γ.reducedOperator_trace b hΓ).summable

theorem exists_natural_orbitals (hΓ : Γ.HasMean N) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ SpatialL2) (ν : ι → ℝ),
      (∀ i, Γ.reducedOperator (b i) = (ν i : ℂ) • b i) ∧
      (∀ i, 0 ≤ ν i) ∧ (∀ i, ν i ≤ 2) ∧ HasSum ν N := by
  classical
  have hp := Γ.reducedOperator_positive hΓ
  obtain ⟨ι, b, μ, hm⟩ := ReducedProbe.exists_eigenvector_basis
    (Γ.reducedOperator_compact hΓ) hp.isSymmetric
  have : Countable ι := ReducedProbe.basis_countable b
  let ν (i) := (inner ℂ (b i) (Γ.reducedOperator (b i))).re
  refine ⟨ι, b, ν, fun i => ?_, fun i => hp.re_inner_nonneg_right _, fun i => ?_,
    Γ.reducedOperator_trace b hΓ⟩
  · have h := Γ.reducedOperator_probe hΓ (Lp.memLp (b i))
    rw [Lp.toLp_coeFn] at h
    have he : inner ℂ (b i) (Γ.reducedOperator (b i)) = μ i := by
      rw [hm, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, ite_eq_left rfl, mul_one]
    unfold ν
    rw [h, Complex.ofReal_re, ← h, he, hm]
  · simpa only [ν, b.orthonormal.1, one_pow, mul_one] using Γ.reducedOperator_pauli hΓ (b i)

/-- The basis includes the nullspace. Unused indices have zero occupation. -/
def IsNaturalMatrix (Γ : FockEnsemble) (Y : DensityMatrix ℂ N) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ SpatialL2) (e : ι → ℕ), Function.Injective e ∧
    (∀ i, Y.orbital (e i) = b i) ∧
    (∀ i, Γ.reducedOperator (b i) = (Y.occupation (e i) : ℂ) • b i) ∧
    ∀ j ∉ Set.range e, Y.occupation j = 0

theorem exists_natural_matrix (hΓ : Γ.HasMean N) :
    ∃ Y : DensityMatrix ℂ N, Γ.IsNaturalMatrix Y := by
  obtain ⟨ι, b, ν, he, h0, h2, ht⟩ := Γ.exists_natural_orbitals hΓ
  have : Countable ι := ReducedProbe.basis_countable b
  obtain ⟨Y, e, hi, hY, hz⟩ := ReducedProbe.exists_densityMatrix_of_orthonormal
    b.orthonormal h0 h2 ht
  exact ⟨Y, ι, b, e, hi, fun i => (hY i).2, fun i => by rw [(hY i).1, he], hz⟩

end FockEnsemble
end MolecularGround.Fractional
