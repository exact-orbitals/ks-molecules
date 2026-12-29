module

public import MolecularGround.Fractional.TrimerOddDirichlet

/-! Mirror-even cutoffs for the Dirichlet variational argument. -/

open Filter MeasureTheory Topology Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- Smooth compact cutoffs can be chosen mirror-even, equal to one on
any fixed compact for all sufficiently large indices, with derivatives
vanishing uniformly. -/
theorem exists_mirror_even_cutoffs :
    ∃ (χ : ℕ → R3 → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ k, IsTest (χ k)) ∧
      (∀ k x, χ k (g.reflect x) = χ k x) ∧
      (∀ K : Set R3, IsCompact K → ∀ᶠ k in atTop,
        ∀ x ∈ K, χ k x = 1 ∧ ∀ i, partialDeriv i (χ k) x = 0) ∧
      (∀ k i x, |partialDeriv i (χ k) x| ≤ C / ((k : ℝ) + 1)) := by
  let p := g.position 0
  let β : R3 → ℝ := fun x => Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)
  have hp : g.reflect p = p := by
    change g.reflect (g.position 0) = g.position 0
    rw [g.reflect_position 0]
    congr 1
  have hb : IsTest β := by
    refine ⟨?_, HasCompactSupport.intro (isCompact_closedBall 0 2) ?_⟩
    · have h : ContDiff ℝ ∞ (fun x : R3 => (4 - ‖x‖ ^ 2) / 3) :=
        (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _
      exact Real.smoothTransition.contDiff.comp h
    · intro x hx
      have hx' : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  obtain ⟨C, hC, hCd⟩ : ∃ C ≥ 0, ∀ i x, |partialDeriv i β x| ≤ C := by
    choose T hT using fun i => (hb.partialDeriv i).compact.exists_bound_of_continuous
      (hb.partialDeriv i).smooth.continuous
    refine ⟨∑ i, |T i|, by positivity, fun i x => ?_⟩
    exact ((hT i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (T j)) (Finset.mem_univ i))
  let χ (k : ℕ) (x : R3) := β (((k : ℝ) + 1)⁻¹ • (x - p))
  have hScale (k : ℕ) : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
  have hχ (k : ℕ) : IsTest (χ k) := by
    refine ⟨hb.smooth.comp ((contDiff_id.sub contDiff_const).const_smul (((k : ℝ) + 1)⁻¹)), ?_⟩
    have hc := (hb.compact.comp_smul (hScale k).ne').comp_homeomorph (Homeomorph.addRight (-p))
    change HasCompactSupport (fun x => β (((k : ℝ) + 1)⁻¹ • (x + -p))) at hc
    simpa only [χ, ← sub_eq_add_neg] using hc
  refine ⟨χ, C, hC, hχ, ?_, ?_, ?_⟩
  · intro k x
    have hdist := g.reflect_dist x p
    rw [hp, dist_eq_norm, dist_eq_norm] at hdist
    simp only [χ, β, norm_smul, hdist]
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N, hN⟩ := exists_nat_gt (R + ‖p‖)
    refine eventually_atTop.2 ⟨N, fun k hk x hx => ?_⟩
    have hnk : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hxb : ‖x - p‖ < (k : ℝ) + 1 := by linarith [norm_sub_le x p, hR x hx]
    have hOne : χ k =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      have hNbh : ball p ((k : ℝ) + 1) ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hxb)
      filter_upwards [hNbh] with y hy
      have hny : ‖y - p‖ < (k : ℝ) + 1 := by simpa [dist_eq_norm] using hy
      have hsc : ‖((k : ℝ) + 1)⁻¹ • (y - p)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hScale k), ← div_eq_inv_mul, div_le_one (by positivity)]
        exact hny.le
      have hsq : ‖((k : ℝ) + 1)⁻¹ • (y - p)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (((k : ℝ) + 1)⁻¹ • (y - p))]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    exact ⟨hOne.eq_of_nhds, fun i => by rw [partialDeriv, hOne.fderiv_eq]; simp⟩
  · intro k i x
    let a := ((k : ℝ) + 1)⁻¹
    have he : partialDeriv i (χ k) x = a * partialDeriv i β (a • (x - p)) := by
      let z : R3 → ℝ := fun y => β (a • y)
      have hz : ContDiff ℝ ∞ z := hb.smooth.comp (contDiff_const_smul a)
      have hF := ((hz.differentiable (by simp) (x + -p)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (-p))).fderiv
      simp only [id_eq] at hF
      have heχ : χ k = z ∘ fun y => y + -p := by
        funext y
        simp only [χ, Function.comp_apply, z, a, sub_eq_add_neg]
      rw [heχ, partialDeriv, hF, ContinuousLinearMap.comp_id, ← partialDeriv]
      change partialDeriv i (fun y => β (a • y)) (x + -p) = _
      rw [partialDeriv_comp_smul, smul_eq_mul, ← sub_eq_add_neg]
    rw [he, abs_mul, abs_of_pos (hScale k), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hCd i _) (hScale k).le

end MolecularGround.Fractional.EquilateralTrimer
