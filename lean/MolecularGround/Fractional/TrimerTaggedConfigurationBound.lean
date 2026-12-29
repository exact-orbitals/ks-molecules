module

public import MolecularGround.Analysis.H2Continuity
public import MolecularGround.Analysis.StateSlices
public import MolecularGround.Analysis.RealComponents
public import MolecularGround.Analysis.OnePoint

/-! Direct graph-norm estimate from configurations to tagged fibers. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The part of the configuration Laplacian in the three coordinates of one tag. -/
def taggedLaplacian {n : ℕ} (j : Fin (n + 1)) (v : Config (n + 1) → ℂ)
    (x : Config (n + 1)) : ℂ :=
  ∑ i : Fin 3, partialDeriv (j, i) (partialDeriv (j, i) v) x

private theorem swapped_slice_test {n : ℕ} (j : Fin (n + 1))
    {v : Config (n + 1) → ℂ} (hv : IsTest v) (z : Config n) :
    IsTest (fun X : Config 1 => v ((oneLeaves j).swap.join z X)) := by
  let e := (oneLeaves j).swap
  refine ⟨(e.partialDeriv_join hv.smooth z).1, ?_⟩
  refine HasCompactSupport.intro (hv.compact.isCompact.image e.continuous_staying) fun X hX => ?_
  by_contra hn
  exact hX ⟨e.join z X, subset_tsupport v hn, e.staying_join z X⟩

private theorem swapped_slice_laplacian {n : ℕ} (j : Fin (n + 1))
    {v : Config (n + 1) → ℂ} (hv : ContDiff ℝ ∞ v) (z : Config n) (X : Config 1) :
    Δ (fun Y : Config 1 => v ((oneLeaves j).swap.join z Y)) X =
      taggedLaplacian j v ((oneLeaves j).swap.join z X) := by
  let e := (oneLeaves j).swap
  obtain ⟨hs, hd⟩ := e.partialDeriv_join hv z
  rw [laplacian_eq_sum_partialDeriv hs, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, taggedLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (hd (0, i))]
  have h := (e.partialDeriv_join (contDiff_partialDeriv hv (e (.inr 0), i)) z).2 (0, i) X
  rw [h]
  have hj : e (.inr 0) = j := oneLeaves_inl j 0
  rw [hj]

private theorem isTest_taggedLaplacian {n : ℕ} (j : Fin (n + 1))
    {v : Config (n + 1) → ℂ} (hv : IsTest v) : IsTest (taggedLaplacian j v) := by
  have ht (i : Fin 3) := (hv.partialDeriv (j, i)).partialDeriv (j, i)
  change IsTest (fun x => ∑ i : Fin 3, partialDeriv (j, i) (partialDeriv (j, i) v) x)
  simp_rw [Fin.sum_univ_three]
  exact ⟨((ht 0).smooth.add (ht 1).smooth).add (ht 2).smooth,
    ((ht 0).compact.add (ht 1).compact).add (ht 2).compact⟩

/-- An (L^2) spectator fiber at any fixed tag is bounded by the global
configuration graph norm in the tag variables. The constant is independent
of the number of spectator coordinates, and the estimate applies to differences. -/
theorem exists_tagged_configuration_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (j : Fin (n + 1))
      {v : Config (n + 1) → ℂ}, IsTest v → ∀ x : R3,
      (∫ z, ‖v (putAt j x z)‖ ^ 2) ≤
        C * ((∫ z, ‖v z‖ ^ 2) + ∫ z, ‖taggedLaplacian j v z‖ ^ 2) := by
  obtain ⟨K, hK, hKBound⟩ := exists_evaluation_bound (ι := Fin 1 × Fin 3) 1 (by norm_num)
  refine ⟨2 * K ^ 2, by positivity, fun {n} j {v} hv x => ?_⟩
  let e := (oneLeaves j).swap
  let X := oneAt x
  let l := taggedLaplacian j v
  have hl := isTest_taggedLaplacian j hv
  have hA := e.integral_join (hv.memLp.integrable_norm_pow two_ne_zero)
  have hB := e.integral_join (hl.memLp.integrable_norm_pow two_ne_zero)
  have hTag : IsTest (fun z : Config n => v (putAt j x z)) := by
    let e' := oneLeaves j
    refine ⟨(e'.partialDeriv_join hv.smooth X).1, ?_⟩
    refine HasCompactSupport.intro (hv.compact.isCompact.image e'.continuous_staying) fun z hz => ?_
    by_contra hn
    exact hz ⟨e'.join X z, subset_tsupport v hn, e'.staying_join X z⟩
  have hI (z : Config n) :
      ‖v (putAt j x z)‖ ^ 2 ≤
        (2 * K ^ 2) * ((∫ X, ‖v (e.join z X)‖ ^ 2) + ∫ X, ‖l (e.join z X)‖ ^ 2) := by
    let f := fun X : Config 1 => v (e.join z X)
    have hF : IsTest f := swapped_slice_test j hv z
    have hEval := hKBound f hF X
    change ‖f X‖ ≤ K * ((eLpNorm f 2 volume).toReal + (eLpNorm (Δ f) 2 volume).toReal) at hEval
    have hA' := toReal_eLpNorm_sq hF.memLp
    have hB' := toReal_eLpNorm_sq hF.laplacian.memLp
    have hL : Δ f = fun Y => l (e.join z Y) := funext (swapped_slice_laplacian j hv.smooth z)
    have hPoint : f X = v (putAt j x z) := by
      change v (e.join z X) = v ((oneLeaves j).join X z)
      rw [Division.swap_join]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hEval 2
    rw [hL] at hB' hs
    rw [hPoint] at hs
    change (eLpNorm f 2 volume).toReal ^ 2 = ∫ Y, ‖v (e.join z Y)‖ ^ 2 at hA'
    have hSq := mul_nonneg (sq_nonneg K) (sq_nonneg
      ((eLpNorm f 2 volume).toReal - (eLpNorm (fun Y => l (e.join z Y)) 2 volume).toReal))
    nlinarith only [hs, hSq, congrArg (fun t : ℝ => 2 * K ^ 2 * t) hA',
      congrArg (fun t : ℝ => 2 * K ^ 2 * t) hB']
  have hInt := (hA.2.1.add hB.2.1).const_mul (2 * K ^ 2)
  have h := integral_mono (hTag.memLp.integrable_norm_pow two_ne_zero) hInt hI
  refine h.trans_eq ?_
  rw [integral_const_mul, Pi.add_def, integral_add hA.2.1 hB.2.1, hA.2.2, hB.2.2]

end MolecularGround.Fractional.ReciprocalCrossing
