module

public import MolecularGround.Fractional.TrimerOddDirichlet

/-! The weak Sobolev sign-gluing step, with the vanishing strip cost
as its precise analytic input. -/

open Filter MeasureTheory Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private theorem bounded_mul_memLp {a b : R3 → ℝ}
    (ha : AEStronglyMeasurable a volume) (hbound : ∀ᵐ x, |a x| ≤ 1) (hb : MemLp b 2 volume) :
    MemLp (fun x => a x * b x) 2 volume := by
  refine hb.norm.mono' (ha.mul hb.aestronglyMeasurable) ?_
  filter_upwards [hbound] with x hx
  rw [norm_mul, Real.norm_eq_abs (a x)]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _)

private theorem bounded_mul_L2Limit {χ : ℕ → R3 → ℝ} {s f : R3 → ℝ}
    (hχ : ∀ k, AEStronglyMeasurable (χ k) volume) (hs : AEStronglyMeasurable s volume)
    (hχb : ∀ k x, |χ k x| ≤ 1) (hsb : ∀ᵐ x, |s x| ≤ 1)
    (ht : ∀ᵐ x, Tendsto (fun k => χ k x) atTop (𝓝 (s x))) (hf : MemLp f 2 volume) :
    L2Limit Set.univ (fun k x => χ k x * f x) (fun x => s x * f x) := by
  have hMem (k : ℕ) := bounded_mul_memLp (hχ k) (ae_of_all _ (hχb k)) hf
  have hLim := bounded_mul_memLp hs hsb hf
  refine L2Limit.of_integral_sq_sub hMem hLim ?_
  rw [← integral_zero R3 ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖f x‖ ^ 2)
    (fun k => (((hMem k).sub hLim).aestronglyMeasurable.norm.pow 2))
    ((hf.integrable_norm_pow two_ne_zero).const_mul 4) (fun k => ?_) ?_
  · filter_upwards [hsb] with x hx
    have hδ : |χ k x - s x| ≤ 2 := (abs_sub _ _).trans (by linarith [hχb k x])
    have hβ : ‖χ k x * f x - s x * f x‖ ≤ 2 * ‖f x‖ := by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (χ k x - s x)]
      exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg (χ k x * f x - s x * f x)) hβ 2]
  · filter_upwards [ht] with x hx
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      (((hx.mul_const (f x)).sub (tendsto_const_nhds (x := s x * f x))).norm.pow 2)

/-- A bounded smooth sign approximation can be passed through the weak
Sobolev gradient when its derivative times the orbital vanishes strongly
in `L²`. The latter is the exact strip-cost obligation. -/
theorem hasH1Gradient_mul_sign_of_cutoffs {f : R3 → ℝ} {df : Fin 3 → R3 → ℝ}
    (hf : HasH1Gradient f df) {χ : ℕ → R3 → ℝ} {s : R3 → ℝ}
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (hs : AEStronglyMeasurable s volume)
    (hχb : ∀ k x, |χ k x| ≤ 1) (hsb : ∀ᵐ x, |s x| ≤ 1)
    (ht : ∀ᵐ x, Tendsto (fun k => χ k x) atTop (𝓝 (s x)))
    (hStrip : ∀ i, L2Limit Set.univ (fun k x => partialDeriv i (χ k) x * f x) (fun _ => 0)) :
    HasH1Gradient (fun x => s x * f x) (fun i x => s x * df i x) := by
  have hm (k : ℕ) := (hχ k).continuous.aestronglyMeasurable (μ := volume)
  have h0 := bounded_mul_L2Limit hm hs hχb hsb ht hf.memLp
  have h1 (i : Fin 3) := bounded_mul_L2Limit hm hs hχb hsb ht (hf.memLp_gradient i)
  have h2 (i : Fin 3) : L2Limit Set.univ
      (fun k x => χ k x * df i x + partialDeriv i (χ k) x * f x) (fun x => s x * df i x) := by
    simpa only [add_zero] using (h1 i).add (hStrip i)
  have hfK (k : ℕ) : HasH1Gradient (fun x => χ k x * f x)
      (fun i x => χ k x * df i x + partialDeriv i (χ k) x * f x) :=
    ⟨h0.memLp k, fun i => (h2 i).memLp k, hf.weak_smul (hχ k)⟩
  exact HasH1Gradient.of_limit hfK h0 h2

end MolecularGround.Fractional
