module

public import MolecularGround.Fractional.TrimerTaggedGaugeProjection
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Exact direct sum for the fractional physical tagged vector and its
form and projected derivative bounds. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- Put the probability weights into the amplitudes of the orthogonal
tagged sectors. -/
def taggedMixture (s t : ℝ) (u : H) (u' : H') : WithLp 2 (H × H') :=
  WithLp.toLp 2 (√s • u, √t • u')

omit [CompleteSpace H] [CompleteSpace H'] in
theorem taggedMixture_norm_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : H) (u' : H') :
    ‖taggedMixture s t u u'‖ ^ 2 = s * ‖u‖ ^ 2 + t * ‖u'‖ ^ 2 := by
  rw [taggedMixture,WithLp.prod_norm_sq_eq_of_L2]
  change ‖√s • u‖^2 + ‖√t • u'‖^2 = _
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    Real.sq_sqrt hs,Real.sq_sqrt ht]

omit [CompleteSpace H] [CompleteSpace H'] in
theorem taggedMixture_inner {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u v : H) (u' v' : H') :
    ⟪taggedMixture s t u u',taggedMixture s t v v'⟫_ℝ = s * ⟪u,v⟫_ℝ + t * ⟪u',v'⟫_ℝ := by
  simp only [taggedMixture,WithLp.prod_inner_apply,real_inner_smul_left,real_inner_smul_right]
  have h₁ := Real.sq_sqrt hs
  have h₂ := Real.sq_sqrt ht
  linear_combination ⟪u,v⟫_ℝ * h₁ + ⟪u',v'⟫_ℝ * h₂

theorem taggedMixture_hasH2 {u l : R3 → H} {G : Fin 3 → R3 → H}
    {u' l' : R3 → H'} {G' : Fin 3 → R3 → H'}
    (hu : HasH2Laplacian u G l) (hu' : HasH2Laplacian u' G' l') (s t : ℝ) :
    HasH2Laplacian (fun x => taggedMixture s t (u x) (u' x))
      (fun i x => taggedMixture s t (G i x) (G' i x)) (fun x => taggedMixture s t (l x) (l' x)) := by
  let J : H →L[ℝ] WithLp 2 (H × H') :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ H H'
  let J' : H' →L[ℝ] WithLp 2 (H × H') :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H').symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ H H'
  have he (a : H) (b : H') : J (√s • a) + J' (√t • b) = taggedMixture s t a b := by
    rw [← WithLp.ofLp_injective 2 |>.eq_iff]
    simp [J,J',taggedMixture]
  simpa only [he] using ((hu.const_smul (√s)).clm J).add ((hu'.const_smul (√t)).clm J')

/-- A lower bound in the normalized neutral projection transfers to the
actual mixture, even though only one component carries that projection. -/
theorem taggedMixture_normalizedEnergy_lower {u : R3 → H} {G : Fin 3 → R3 → H}
    {u' : R3 → H'} {G' : Fin 3 → R3 → H'}
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) {w : R3 → ℝ} {Ω : Set R3} {c : ℝ} (hc : 0 < c)
    (hGrad : ∀ᵐ x ∂volume, x ∈ Ω → 2 * c * (w x)^2 / ‖x‖^2 ≤
      ∑ i, ‖G i x - (partialDeriv i w x / w x) • u x‖ ^ 2) :
    ∀ᵐ x ∂volume, x ∈ Ω → 2 * (s * c) * (w x)^2 / ‖x‖^2 ≤
      ∑ i, ‖taggedMixture s t (G i x) (G' i x) -
        (partialDeriv i w x / w x) • taggedMixture s t (u x) (u' x)‖ ^ 2 := by
  filter_upwards [hGrad] with x hx hxΩ
  have he (i : Fin 3) :
      taggedMixture s t (G i x) (G' i x) - (partialDeriv i w x / w x) • taggedMixture s t (u x) (u' x) =
        taggedMixture s t (G i x - (partialDeriv i w x / w x) • u x)
          (G' i x - (partialDeriv i w x / w x) • u' x) := by
    rw [← WithLp.ofLp_injective 2 |>.eq_iff]
    simp [taggedMixture,smul_sub,smul_comm (√s),smul_comm (√t)]
  simp_rw [he,taggedMixture_norm_sq hs.le ht,Finset.sum_add_distrib,← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (hx hxΩ) hs.le
  have h₂ : 0 ≤ t * ∑ i, ‖G' i x - (partialDeriv i w x / w x) • u' x‖ ^ 2 := by positivity
  exact (le_of_eq (by ring : 2 * (s * c) * (w x)^2 / ‖x‖^2 = s * (2 * c * (w x)^2 / ‖x‖^2))).trans
    (h₁.trans (le_add_of_nonneg_right h₂))

end MolecularGround.Fractional.ReciprocalCrossing
