module

public import MolecularGround.Fractional.TrimerCarrierShell

/-! Strict comparison for the actual Cartesian gauge operator in a shell. -/

open Filter Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem laplacian_eq_line_second {f : R3 → ℝ} {x : R3}
    (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = ∑ i : Fin 3, deriv (deriv (fun t : ℝ => f (x + t • EuclideanSpace.single i 1))) 0 := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hF : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v : R3 := EuclideanSpace.single i 1
  let L := fun t : ℝ => x + t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using ((hasDerivAt_id t).smul_const v).const_add x
  have hT : Tendsto L (𝓝 0) (𝓝 x) := by
    have hc := (hL 0).continuousAt.tendsto
    simpa [L] using hc
  have hD : deriv (fun t => f (L t)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (L t) v :=
    (hT.eventually hF).mono fun t ht => (ht.hasFDerivAt.comp_hasDerivAt t (hL t)).deriv
  have hfdL : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (L 0) := by
    simpa [L] using hfd.hasFDerivAt
  have hp := hfdL.comp_hasDerivAt 0 (hL 0)
  change HasDerivAt (fun t => fderiv ℝ f (L t)) (fderiv ℝ (fderiv ℝ f) x v) 0 at hp
  have hp' : HasDerivAt (fun t => fderiv ℝ f (L t) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 :=
    by simpa using hp.clm_apply (hasDerivAt_const 0 v)
  simp only [EuclideanSpace.basisFun_apply]
  change iteratedFDeriv ℝ 2 f x ![v, v] = deriv (deriv (fun t => f (L t))) 0
  rw [hD.deriv_eq, hp'.deriv, iteratedFDeriv_two_apply]
  rfl

/-- The actual operator is nonpositive at a local maximum of the
difference tested by the reflection barrier. -/
theorem gaugeDrift_nonpos_at_localMax {w f : R3 → ℝ} {x : R3}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    gaugeDrift w f x ≤ 0 := by
  unfold gaugeDrift
  have h₀ (i : Fin 3) : partialDeriv i f x = 0 := by rw [partialDeriv, hm.fderiv_eq_zero]; rfl
  simp only [h₀, smul_zero, Finset.sum_const_zero, add_zero]
  rw [laplacian_eq_line_second hf]
  refine Finset.sum_nonpos fun i _ => ?_
  have hc : Continuous (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) := by fun_prop
  have hT : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ)) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hc.continuousAt.tendsto (x := (0 : ℝ))
  have hmL : IsLocalMax (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) 0 :=
    (hT.eventually (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hm)).mono fun t ht => by simpa using ht
  exact secondDeriv_nonpos_at_localMax hmL (hf.continuousAt.comp_of_eq hc.continuousAt (by simp))

/-- Compact comparison with the scaled common gauge operator in the
centered Cartesian coordinates. -/
theorem scaledGauge_compare {w f : R3 → ℝ} {D : ℝ} {K : Set R3}
    (hK : IsCompact K) (hC : ContinuousOn f K)
    (hSmooth : ∀ x ∈ interior K, ContDiffAt ℝ 2 f x)
    (hBoundary : ∀ x ∈ K, x ∉ interior K → f x ≤ 0)
    (hStrict : ∀ x ∈ interior K, 0 < (‖x‖ ^ 2 / D ^ 2) * gaugeDrift w f x) :
    ∀ x ∈ K, f x ≤ 0 := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hC
  by_contra! hPositive
  have hyPos := hPositive.trans_le (hmax hx)
  have hyInt : y ∈ interior K := by
    by_contra hn
    exact (not_lt_of_ge (hBoundary y hy hn)) hyPos
  have hN : K ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hyInt
  have hG := gaugeDrift_nonpos_at_localMax (w := w) (hSmooth y hyInt) (hmax.isLocalMax hN)
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hG)) (hStrict y hyInt)

end MolecularGround.Fractional.ReciprocalCrossing
