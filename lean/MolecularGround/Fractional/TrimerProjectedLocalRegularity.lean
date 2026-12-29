module

public import MolecularGround.Analysis.SmoothDensity

/-! Local common-field regularity for one tagged component and its polarized overlap. -/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

/-- Smoothness of a single tagged norm near a point where all the common-field
derivatives are available. Only the selected slot enters the marginal. -/
theorem contDiffAt_tagNorm_of_fields {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (j : Fin (n + 1))
    {f : Config (n + 1) → F} {d ξ φ : R3 → ℝ} {x₀ : R3}
    (hd : Continuous d)
    (hde : d =ᵐ[volume] fun y => ∫ z, ‖f (putAt j y z)‖ ^ 2)
    (hξ : IsTest ξ) (hf : ∀ m, IsFieldRegular ξ 1 m f)
    (hφ : IsTest φ) (hφξ : ∀ y ∈ tsupport φ, ξ y = 1)
    (hφ₁ : φ =ᶠ[𝓝 x₀] fun _ => 1) : ContDiffAt ℝ ∞ d x₀ := by
  classical
  have hcut : ContDiff ℝ ∞ fun y => φ y * d y := by
    refine contDiff_of_waves (hφ.smooth.continuous.mul hd) hφ.compact.mul_right fun m => ?_
    obtain ⟨C,hC⟩ := (hf m).exists_wave_le hξ j m hφ hφξ
    refine ⟨C,fun κ θ => ?_⟩
    have h1 : (∫ y, wave κ θ y * (φ y * d y)) = waveIntegral j φ f κ θ := by
      let q (i : Fin (n + 1)) (x : Config (n + 1)) := if i = j then ‖f x‖ ^ 2 else 0
      have hq : ∀ i, Integrable fun x => (wave κ θ (pos x i) * φ (pos x i)) * q i x := by
        intro i
        by_cases hi : i = j
        · subst i
          simpa [q] using integrable_wave hφ (hf 0).isSobolev.memLp κ θ j
        · simp [q,hi]
      refine Eq.trans ?_ ((integral_mul_onePoint (f := q) (φ := fun y => wave κ θ y * φ y) hq).2.trans ?_)
      · refine integral_congr_ae ?_
        filter_upwards [hde] with y hy
        rw [mul_assoc, hy]
        congr 1
        unfold onePoint
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [q, hi]) (by simp)]
        simp [q]
      · have he (i : Fin (n + 1)) : (∫ x, (wave κ θ (pos x i) * φ (pos x i)) * q i x) =
            if i = j then waveIntegral j φ f κ θ else 0 := by
          by_cases hi : i = j
          · subst i
            simp only [q, ite_eq_left rfl, ite_true]
            rfl
          · simp [q,hi]
        simp [he,Finset.sum_ite_eq']
    rw [h1]
    exact hC κ θ
  refine hcut.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hφ₁] with y hy
  rw [hy,one_mul]

/-- Polarization is local in the selected slot. The two tagged norms
can be furnished by the continuous tagged Hilbert-space representatives. -/
theorem contDiffAt_tagOverlap_of_fields {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (j : Fin (n + 1))
    {f g : Config (n + 1) → F} {d dplus dminus ξ φ : R3 → ℝ} {x₀ : R3}
    (hdp : Continuous dplus) (hdm : Continuous dminus)
    (hde : d =ᶠ[𝓝 x₀] fun y => (dplus y - dminus y) / 4)
    (hplus : dplus =ᵐ[volume] fun y => ∫ z, ‖f (putAt j y z) + g (putAt j y z)‖ ^ 2)
    (hminus : dminus =ᵐ[volume] fun y => ∫ z, ‖f (putAt j y z) - g (putAt j y z)‖ ^ 2)
    (hξ : IsTest ξ) (hf : ∀ m, IsFieldRegular ξ 1 m f)
    (hg : ∀ m, IsFieldRegular ξ 1 m g)
    (hφ : IsTest φ) (hφξ : ∀ y ∈ tsupport φ, ξ y = 1)
    (hφ₁ : φ =ᶠ[𝓝 x₀] fun _ => 1) : ContDiffAt ℝ ∞ d x₀ := by
  have hp := contDiffAt_tagNorm_of_fields j hdp hplus hξ (fun m => (hf m).add hξ (hg m))
    hφ hφξ hφ₁
  have hm := contDiffAt_tagNorm_of_fields j (f := fun x => f x - g x) hdm hminus hξ (fun m => by
    simpa [sub_eq_add_neg] using (hf m).add hξ ((hg m).const_smul (-1)))
    hφ hφξ hφ₁
  exact ((hp.sub hm).div_const 4).congr_of_eventuallyEq hde

end MolecularGround
