module

public import MolecularGround.Fractional.TrimerTaggedFubini
public import MolecularGround.Analysis.RealTestForms

/-! Configuration H² gives Bochner H² in the tagged coordinate. The
Laplacian is the sum of precisely the three tagged diagonal Hessian entries. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem oneConfig_eq_oneAt_tagged (x : R3) : oneConfig x = oneAt x := by
  ext q
  have h := congrArg (fun y : R3 => y q.2) (pos_oneConfig x q.1)
  exact h

private theorem putAt_form (j : Fin (n+1)) (z : Config n) (x : R3) :
    putAt j x z = (oneLeaves j).swap.join z 0 + (oneLeaves j).swap.shiftStaying (oneConfig x) := by
  rw [oneConfig_eq_oneAt_tagged]
  change (oneLeaves j).join (oneAt x) z =
    (oneLeaves j).swap.join z 0 + (oneLeaves j).swap.join 0 (oneAt x)
  rw [← Division.swap_join]
  simpa only [add_zero, zero_add] using (oneLeaves j).swap.join_add z 0 0 (oneAt x)

omit [CompleteSpace H] in
private theorem partialDeriv_putAt {v : Config (n+1) → H} (hv : ContDiff ℝ ∞ v)
    (j : Fin (n+1)) (z : Config n) (i : Fin 3) (x : R3) :
    partialDeriv i (fun x => v (putAt j x z)) x = partialDeriv (j, i) v (putAt j x z) := by
  let e := (oneLeaves j).swap
  let L := e.shiftStaying.comp oneConfig.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : HasFDerivAt (fun x => putAt j x z) L x := by
    simp only [putAt_form]
    exact L.hasFDerivAt.const_add _
  have hd := (hv.differentiable (by simp) (putAt j x z)).hasFDerivAt.comp x hF
  rw [partialDeriv, partialDeriv]
  change fderiv ℝ (v ∘ fun t => putAt j t z) x _ = _
  rw [hd.fderiv]
  change fderiv ℝ v _ (e.shiftStaying (oneConfig (EuclideanSpace.single i 1))) = _
  rw [EuclideanSpace.piLpCongrLeft_single, e.shiftStaying_single]
  rfl

omit [CompleteSpace H] in
private theorem isTest_putAt_left (j : Fin (n+1)) {v : Config (n+1) → H} (hv : IsTest v)
    (z : Config n) : IsTest (fun x => v (putAt j x z)) := by
  let e := (oneLeaves j).swap
  let L := e.shiftStaying.comp oneConfig.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨hv.smooth.comp (show ContDiff ℝ ∞ (fun x => putAt j x z) by
    simp only [putAt_form]; exact contDiff_const.add L.contDiff), ?_⟩
  refine HasCompactSupport.intro
    ((hv.compact.isCompact.image e.continuous_staying).image oneConfig.symm.continuous) fun x hx => ?_
  by_contra hn
  have hz : e.staying (putAt j x z) = oneConfig x := by
    rw [oneConfig_eq_oneAt_tagged]
    change e.staying ((oneLeaves j).join (oneAt x) z) = _
    rw [← Division.swap_join, e.staying_join]
  exact hx ⟨oneConfig x, ⟨putAt j x z, subset_tsupport _ hn, hz⟩, oneConfig.symm_apply_apply x⟩

omit [CompleteSpace H] in
private theorem taggedLap_putAt (j : Fin (n+1)) {v : Config (n+1) → H} (hv : IsTest v)
    (z : Config n) (x : R3) :
    Δ (fun x => v (putAt j x z)) x =
      ∑ i : Fin 3, partialDeriv (j,i) (partialDeriv (j,i) v) (putAt j x z) := by
  rw [laplacian_eq_sum_partialDeriv (isTest_putAt_left j hv z).smooth]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [funext (partialDeriv_putAt hv.smooth j z i),
    partialDeriv_putAt (contDiff_partialDeriv hv.smooth (j,i)) j z i]

private theorem configurationTaggedFiber_hasH2_test (j : Fin (n+1))
    {v : Config (n+1) → H} (hv : IsTest v) :
    HasH2Laplacian (configurationTaggedFiber j v)
      (fun i => configurationTaggedFiber j (partialDeriv (j,i) v))
      (configurationTaggedFiber j
        (fun y => ∑ i : Fin 3, partialDeriv (j,i) (partialDeriv (j,i) v) y)) := by
  let b := fun y => ∑ i : Fin 3, partialDeriv (j,i) (partialDeriv (j,i) v) y
  have hb : MemLp b 2 volume := memLp_finsetSum _ fun i _ =>
    ((hv.partialDeriv (j,i)).partialDeriv (j,i)).memLp
  have hg (i : Fin 3) := (hv.partialDeriv (j,i)).memLp
  refine ⟨⟨configurationTaggedFiber_memLp j hv.memLp, fun i => configurationTaggedFiber_memLp j (hg i),
    fun η hη i => ?_⟩, configurationTaggedFiber_memLp j hb, fun η hη => ?_⟩
  · apply ext_inner_left ℝ
    intro w
    simp only [← neg_smul, ← integral_neg]
    have hN : MemLp (fun x => -η x) 2 volume := hη.memLp.neg
    rw [configurationTaggedFiber_integral_inner j hv.memLp (hη.partialDeriv i).memLp,
      configurationTaggedFiber_integral_inner j (hg i) hN]
    apply integral_congr_ae (.of_forall fun z => ?_)
    have h := (isTest_putAt_left j hv z).hasH1Gradient.weak η hη i
    rw [funext (partialDeriv_putAt hv.smooth j z i)] at h
    simp only [neg_smul, integral_neg, h]
  · apply ext_inner_left ℝ
    intro w
    rw [configurationTaggedFiber_integral_inner j hv.memLp hη.laplacian.memLp,
      configurationTaggedFiber_integral_inner j hb hη.memLp]
    apply integral_congr_ae (.of_forall fun z => ?_)
    have h := (isTest_putAt_left j hv z).hasH2Laplacian_of_compact.weak η hη
    simp_rw [taggedLap_putAt j hv z] at h
    rw [h]


/-- Restrict the configuration Hessian to the tagged coordinates. The same
Hessian controls the spectator derivatives and sums to the configuration
weak Laplacian. -/
theorem configurationTaggedFiber_hasH2 (j : Fin (n+1))
    {f l : Config (n+1) → H} {g : Fin (n+1) × Fin 3 → Config (n+1) → H}
    (hf : HasH2Laplacian f g l) :
    ∃ M : (Fin (n+1) × Fin 3) → (Fin (n+1) × Fin 3) → Config (n+1) → H,
      (∀ i, HasH1Gradient (g i) (M i)) ∧
      (l =ᵐ[volume] fun y => ∑ i, M i i y) ∧
      HasH2Laplacian (configurationTaggedFiber j f)
        (fun i => configurationTaggedFiber j (g (j,i)))
        (configurationTaggedFiber j (fun y => ∑ i : Fin 3, M (j,i) (j,i) y)) := by
  obtain ⟨u, M, hu, hl⟩ := hf.exists_testLimit
  refine ⟨M, hu.hasH1Gradient_gradient, hl, HasH2Laplacian.of_limit
    (fun k => configurationTaggedFiber_hasH2_test j (hu.isTest k))
    (configurationTaggedFiber_l2Limit j hu.limit)
    (fun i => configurationTaggedFiber_l2Limit j (hu.gradient (j,i))) ?_⟩
  exact configurationTaggedFiber_l2Limit j (L2Limit.sum (s := Finset.univ)
    fun i _ => hu.second (j,i) (j,i))

end MolecularGround.Fractional.ReciprocalCrossing
