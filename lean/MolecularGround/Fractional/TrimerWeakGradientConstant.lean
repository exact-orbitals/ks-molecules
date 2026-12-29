module

public import MolecularGround.Analysis.Smoothing

/-! A locally integrable function with zero global weak gradient is
constant almost everywhere, in each finite configuration dimension. -/

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff Convolution

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "X" => EuclideanSpace ℝ ι

/-- Vanishing weak gradient determines the scalar function almost everywhere,
without assuming a continuous representative in advance. -/
theorem ae_eq_const_of_weakGradient_zero {f : X → ℝ} (hf : LocallyIntegrable f volume)
    (hw : HasWeakGradient f (fun _ _ => 0)) : ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  let b : ℕ → ContDiffBump (0 : X) := fun n =>
    ⟨1/((n:ℝ)+1)/2, 1/((n:ℝ)+1), by positivity, half_lt_self (by positivity)⟩
  let F := fun n => (b n).normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hη (n : ℕ) : IsTest ((b n).normed volume) :=
    ⟨(b n).contDiff_normed, (b n).hasCompactSupport_normed⟩
  have hzero (n : ℕ) (i : ι) (y : X) : partialDeriv i (F n) y = 0 := by
    let η : X → ℝ := (b n).normed volume
    have href (x : X) : partialDeriv i (fun p => η (y-p)) x = -partialDeriv i η (y-x) := by
      have h := ((hη n).smooth.differentiable (by simp) (y-x)).hasFDerivAt.comp x
        ((hasFDerivAt_const y x).sub (hasFDerivAt_id x))
      change HasFDerivAt (fun p => η (y-p)) _ x at h
      simp [partialDeriv,h.fderiv,η]
    have h := hw _ (isTest_reflect (hη n) y) i
    change (∫ x, partialDeriv i (fun p => η (y-p)) x • f x) = -(∫ x : X, η (y-x) • (0:ℝ)) at h
    simp only [href,neg_smul,integral_neg,smul_zero,integral_zero,neg_zero,neg_eq_zero] at h
    change partialDeriv i (η ⋆[lsmul ℝ ℝ, volume] f) y = 0
    rw [partialDeriv_convolution (hη n) hf i,convolution_eq_swap]
    exact h
  have hconst (n : ℕ) (x y : X) : F n x = F n y := by
    have hs := contDiff_convolution (hη n) hf
    have hd (p : X) : fderiv ℝ (F n) p = fderiv ℝ (fun _ : X => F n y) p := by
      ext v
      change fderiv ℝ (F n) p v = fderiv ℝ (Function.const X (F n y)) p v
      rw [fderiv_apply_eq_sum, fderiv_const]
      simp [hzero]
    exact congrFun (eq_of_fderiv_eq (hs.differentiable (by simp))
      (differentiable_const _) hd y rfl) x
  have hB : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hIn : ∀ᶠ n in atTop, (b n).rOut ≤ 2*(b n).rIn := .of_forall fun n => by
    dsimp [b]
    linarith
  have hLim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hB hIn hf
  obtain ⟨y,hy⟩ := hLim.exists
  refine ⟨f y, hLim.mono fun x hx => ?_⟩
  exact tendsto_nhds_unique hx (hy.congr fun n => (hconst n x y).symm)

end MolecularGround.Fractional.ReciprocalCrossing
