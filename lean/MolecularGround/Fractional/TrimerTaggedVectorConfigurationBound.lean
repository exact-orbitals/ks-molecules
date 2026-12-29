module

public import MolecularGround.Fractional.TrimerTaggedConfigurationBound
public import MolecularGround.Analysis.RealTestForms

/-! The configuration-to-tagged graph bound retaining all spin components. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Configuration Laplacian in just the three marked spatial coordinates. -/
def taggedVectorLaplacian {n : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin (n + 1)) (v : Config (n + 1) → EuclideanSpace ℂ ι) (x : Config (n + 1)) :
    EuclideanSpace ℂ ι :=
  ∑ i : Fin 3, partialDeriv (j, i) (partialDeriv (j, i) v) x

private theorem eval_partialDeriv {n : ℕ} {ι : Type*} [Fintype ι]
    {v : Config (n + 1) → EuclideanSpace ℂ ι} {x : Config (n + 1)}
    (hv : DifferentiableAt ℝ v x) (a : ι) (i : Fin (n + 1) × Fin 3) :
    partialDeriv i (fun y => v y a) x = partialDeriv i v x a := by
  let L := (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ
  unfold partialDeriv
  change fderiv ℝ (L ∘ v) x _ = _
  rw [(L.hasFDerivAt.comp x hv.hasFDerivAt).fderiv]
  rfl

/-- The finite spin sum preserves the same scalar graph-bound constant. -/
theorem exists_tagged_vector_configuration_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {ι : Type*} [Fintype ι] (j : Fin (n + 1))
      {v : Config (n + 1) → EuclideanSpace ℂ ι}, IsTest v → ∀ x : R3,
      (∫ z, ‖v (putAt j x z)‖ ^ 2) ≤
        C * ((∫ z, ‖v z‖ ^ 2) + ∫ z, ‖taggedVectorLaplacian j v z‖ ^ 2) := by
  obtain ⟨C, hC, hScalar⟩ := exists_tagged_configuration_bound
  refine ⟨C, hC, fun {n ι} _ j {v} hv x => ?_⟩
  have hTest (a : ι) : IsTest (fun z => v z a) := by
    let L := (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ
    exact ⟨L.contDiff.comp hv.smooth, hv.compact.comp_left L.map_zero⟩
  have hEval (a : ι) : taggedLaplacian j (fun z => v z a) =
      fun z => taggedVectorLaplacian j v z a := by
    funext z
    dsimp only [taggedLaplacian, taggedVectorLaplacian]
    let L := EuclideanSpace.proj (𝕜 := ℂ) a
    change _ = L (∑ i : Fin 3, partialDeriv (j, i) (partialDeriv (j, i) v) z)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := funext fun y => eval_partialDeriv (hv.smooth.differentiable (by simp) y) a (j, i)
    rw [h1, eval_partialDeriv (((hv.partialDeriv (j, i)).smooth).differentiable (by simp) z)]
    rfl
  have hl (a : ι) : IsTest (fun z => taggedVectorLaplacian j v z a) := by
    rw [← hEval a]
    have ht (i : Fin 3) := ((hTest a).partialDeriv (j, i)).partialDeriv (j, i)
    change IsTest (fun z => ∑ i : Fin 3, partialDeriv (j, i)
      (partialDeriv (j, i) (fun z => v z a)) z)
    simp_rw [Fin.sum_univ_three]
    exact ⟨((ht 0).smooth.add (ht 1).smooth).add (ht 2).smooth,
      ((ht 0).compact.add (ht 1).compact).add (ht 2).compact⟩
  have hSlice (a : ι) : Integrable (fun z => ‖v (putAt j x z) a‖ ^ 2) := by
    let e := oneLeaves j
    have ht : IsTest (fun z => v (putAt j x z) a) := by
      refine ⟨(e.partialDeriv_join (hTest a).smooth (oneAt x)).1, ?_⟩
      refine HasCompactSupport.intro ((hTest a).compact.isCompact.image e.continuous_staying)
        fun z hz => ?_
      by_contra hn
      exact hz ⟨putAt j x z, subset_tsupport _ hn, e.staying_join _ _⟩
    exact ht.memLp.integrable_norm_pow two_ne_zero
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun a _ => hSlice a,
    integral_finsetSum _ fun a _ => (hTest a).memLp.integrable_norm_pow two_ne_zero,
    integral_finsetSum _ fun a _ => (hl a).memLp.integrable_norm_pow two_ne_zero,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := hScalar j (hTest a) x
  rwa [hEval a] at h

/-- The full configuration graph norm controls the tagged partial Laplacian. -/
theorem taggedVectorLaplacian_sq_le {n : ℕ} {ι : Type*} [Fintype ι] (j : Fin (n + 1))
    {v : Config (n + 1) → EuclideanSpace ℂ ι} (hv : IsTest v) :
    (∫ z, ‖taggedVectorLaplacian j v z‖ ^ 2) ≤ 3 * ∫ z, ‖Δ v z‖ ^ 2 := by
  have h := integral_sq_norm_sum_le
    (fun i : Fin 3 => ((hv.partialDeriv (j, i)).partialDeriv (j, i)).memLp)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← hv.sum_integral_sq_second, Fintype.sum_prod_type]
  have hA (k : Fin (n + 1)) :
      0 ≤ ∑ i : Fin 3, ∑ q : Fin (n + 1) × Fin 3,
        ∫ z, ‖partialDeriv q (partialDeriv (k, i) v) z‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
  refine le_trans ?_ (Finset.single_le_sum (a := j) (fun k _ => hA k) (by simp))
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum
    (f := fun q : Fin (n + 1) × Fin 3 => ∫ z, ‖partialDeriv q (partialDeriv (j, i) v) z‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (j, i))

end MolecularGround.Fractional.ReciprocalCrossing
