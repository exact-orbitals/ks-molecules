module

public import MolecularGround.Fractional.TrimerReciprocalCutoff
public import MolecularGround.Analysis.LocalSobolevBootstrap

/-! The logarithmic-gradient estimate for the positive local zero-mode
on the crossing patch. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem cutoff_mul_test {Ω : Set R3} {χ f : R3 → ℝ}
    (hΩ : IsOpen Ω) (hχ : IsTest χ) (hχΩ : tsupport χ ⊆ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) : IsTest (fun x => χ x * f x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hχ.compact.mul_right⟩
  by_cases hx : x ∈ Ω
  · exact hχ.smooth.contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hx (hχΩ h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private theorem partialDeriv_inv_at {f : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (h : f x ≠ 0) (i : Fin 3) :
    partialDeriv i (fun y => (f y)⁻¹) x = -(f x ^ 2)⁻¹ * partialDeriv i f x := by
  have hInv := (hasFDerivAt_inv (𝕜 := ℝ) h).comp x hf.hasFDerivAt
  change HasFDerivAt (fun y : R3 => (f y)⁻¹) _ x at hInv
  unfold partialDeriv
  rw [hInv.fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm]

/-- Testing the classical local zero equation with `χ² / H` gives the
logarithmic gradient bound. All tests stay inside the smooth positive patch. -/
theorem logGradientEnergy_le_of_classical_zeroMode {Ω : Set R3} (hΩ : IsOpen Ω)
    {H v χ : R3 → ℝ} (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hEq : ∀ x ∈ Ω, Δ H x = 2 * v x * H x)
    (hχ : IsTest χ) (hχΩ : tsupport χ ⊆ Ω) :
    let q := fun i x => χ x * (partialDeriv i H x / H x)
    Integrable (fun x => ∑ i, q i x ^ 2) ∧
      Integrable (fun x => v x * χ x ^ 2) ∧
      directionalEnergy q ≤ 4 * (∫ x, v x * χ x ^ 2) + 4 * kinetic χ := by
  let q (i : Fin 3) (x : R3) := χ x * (partialDeriv i H x / H x)
  let dχ (i : Fin 3) := partialDeriv i χ
  let a (x : R3) := χ x * (χ x * (H x)⁻¹)
  have hHinv := hH.inv (fun x hx => (hHP x hx).ne')
  have ha : IsTest a :=
    cutoff_mul_test hΩ hχ hχΩ (hχ.smooth.contDiffOn.mul hHinv)
  have hq (i : Fin 3) : IsTest (q i) :=
    cutoff_mul_test hΩ hχ hχΩ ((contDiffOn_partialDeriv hΩ hH i).div hH fun x hx => (hHP x hx).ne')
  obtain ⟨ζ, hζ, hζΩ, _, V, hV, hχV, hζ1⟩ :=
    exists_cutoff_eq_one hΩ hχ.compact.isCompact hχΩ
  let W (x : R3) := ζ x * H x
  have hW : IsTest W := cutoff_mul_test hΩ hζ hζΩ hH
  have hWH {x : R3} (hx : x ∈ tsupport χ) : W =ᶠ[𝓝 x] H :=
    Filter.Eventually.mono (hV.mem_nhds (hχV hx) : V ∈ 𝓝 x) fun y hy => by simp [W, hζ1 y hy]
  have hLap (x : R3) : a x * Δ W x = 2 * (v x * χ x ^ 2) := by
    by_cases hx : x ∈ tsupport χ
    · rw [(InnerProductSpace.laplacian_congr_nhds (hWH hx)).eq_of_nhds, hEq x (hχΩ hx)]
      dsimp [a]
      field_simp [(hHP x (hχΩ hx)).ne']
    · simp [a, image_eq_zero_of_notMem_tsupport hx]
  have hda (i : Fin 3) (x : R3) :
      partialDeriv i a x * partialDeriv i W x = 2 * (dχ i x * q i x) - q i x ^ 2 := by
    by_cases hx : x ∈ tsupport χ
    · have hΩx := hχΩ hx
      have hdW := congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (hWH hx).fderiv_eq
      change partialDeriv i W x = partialDeriv i H x at hdW
      have hχD := hχ.smooth.differentiable (by simp) x
      have hHD := (hH.contDiffAt (hΩ.mem_nhds hΩx)).differentiableAt (by simp)
      have hHnz := (hHP x hΩx).ne'
      have hInv : DifferentiableAt ℝ (fun y => (H y)⁻¹) x := hHD.inv hHnz
      have hProd : DifferentiableAt ℝ (fun y => χ y * (H y)⁻¹) x := hχD.mul hInv
      dsimp [a, dχ, q]
      rw [hdW, partialDeriv_mul hχD hProd, partialDeriv_mul hχD hInv, partialDeriv_inv_at hHD hHnz]
      field_simp [hHnz]
      ring
    · have hax : x ∉ tsupport a := fun h => hx (tsupport_mul_subset_left h)
      rw [partialDeriv_eq_zero_of_notMem_tsupport hax i]
      simp [q, image_eq_zero_of_notMem_tsupport hx]
  have hquad (i : Fin 3) : Integrable (fun x => q i x ^ 2) := by
    have hcont : Continuous (fun x => q i x ^ 2) := (hq i).smooth.continuous.pow 2
    exact hcont.integrable_of_hasCompactSupport
      ((hq i).compact.comp_left (g := fun y : ℝ => y ^ 2) (by simp))
  have hkin (i : Fin 3) : Integrable (fun x => dχ i x ^ 2) := by
    simpa only [dχ, Real.norm_eq_abs, sq_abs] using hχ.integrable_partialDeriv_sq i
  have hmix (i : Fin 3) : Integrable (fun x => dχ i x * q i x) :=
    (((hχ.partialDeriv i).smooth.continuous).mul (hq i).smooth.continuous).integrable_of_hasCompactSupport
      (hχ.partialDeriv i).compact.mul_right
  have hL (i : Fin 3) : Integrable (fun x => a x * partialDeriv i (partialDeriv i W) x) :=
    (ha.smooth.continuous.mul ((hW.partialDeriv i).partialDeriv i).smooth.continuous).integrable_of_hasCompactSupport
      ha.compact.mul_right
  have hGrad (i : Fin 3) : Integrable (fun x => partialDeriv i a x * partialDeriv i W x) :=
    ((hmix i).const_mul 2 |>.sub (hquad i)).congr (ae_of_all _ fun x => (hda i x).symm)
  have hV : Integrable (fun x => v x * χ x ^ 2) := by
    have hh : Integrable (fun x => a x * Δ W x) volume :=
      (ha.smooth.continuous.mul hW.laplacian.smooth.continuous).integrable_of_hasCompactSupport ha.compact.mul_right
    refine (hh.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun x => ?_)
    change (1 / 2 : ℝ) * (a x * Δ W x) = v x * χ x ^ 2
    rw [hLap]
    ring
  have hIBP (i : Fin 3) :
      (∫ x, a x * partialDeriv i (partialDeriv i W) x) =
        -(∫ x, partialDeriv i a x * partialDeriv i W x) := by
    have h := hasWeakGradient_of_contDiff (hW.partialDeriv i).smooth a ha i
    change (∫ x, partialDeriv i a x * partialDeriv i W x) =
      -(∫ x, a x * partialDeriv i (partialDeriv i W) x) at h
    linarith
  have hI :
      2 * (∫ x, v x * χ x ^ 2) =
        -(∫ x, ∑ i, (2 * (dχ i x * q i x) - q i x ^ 2)) := by
    calc
      _ = ∫ x, a x * Δ W x := by simp_rw [hLap, integral_const_mul]
      _ = ∑ i, ∫ x, a x * partialDeriv i (partialDeriv i W) x := by
        simp only [laplacian_eq_sum_partialDeriv hW.smooth, Finset.mul_sum]
        exact integral_finsetSum _ fun i _ => hL i
      _ = -(∫ x, ∑ i, (2 * (dχ i x * q i x) - q i x ^ 2)) := by
        simp_rw [hIBP, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hGrad i), hda]
  have hQ : Integrable (fun x => ∑ i, q i x ^ 2) volume := integrable_finsetSum _ fun i _ => hquad i
  have hD : Integrable (fun x => ∑ i, dχ i x ^ 2) volume := integrable_finsetSum _ fun i _ => hkin i
  have hY :
      (∫ x, ∑ i, (2 * (dχ i x * q i x) - q i x ^ 2)) ≤
        2 * (∫ x, ∑ i, dχ i x ^ 2) - (1 / 2 : ℝ) * (∫ x, ∑ i, q i x ^ 2) := by
    have hInt :
        (∫ x, ∑ i, (2 * (dχ i x * q i x) - q i x ^ 2)) ≤
          ∫ x, 2 * (∑ i, dχ i x ^ 2) - (1 / 2 : ℝ) * (∑ i, q i x ^ 2) := integral_mono
      (integrable_finsetSum _ fun i _ => (hmix i).const_mul 2 |>.sub (hquad i))
      ((hD.const_mul 2).sub (hQ.const_mul (1 / 2 : ℝ))) fun x => by
        change (∑ i, (2 * (dχ i x * q i x) - q i x ^ 2)) ≤
          2 * (∑ i, dχ i x ^ 2) - (1 / 2 : ℝ) * (∑ i, q i x ^ 2)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (q i x - 2 * dχ i x)]
    rw [integral_sub (hD.const_mul 2) (hQ.const_mul (1 / 2 : ℝ)), integral_const_mul, integral_const_mul] at hInt
    exact hInt
  refine ⟨hQ, hV, ?_⟩
  change (∫ x, ∑ i, q i x ^ 2) ≤ 4 * (∫ x, v x * χ x ^ 2) + 4 * (∫ x, ∑ i, dχ i x ^ 2)
  linarith only [hI, hY]

/-- Annular cutoff estimates in the order used by the crossing argument.
The logarithmic gradient lower bound and volume prefactor are uniform as
the support window narrows. The quadratic cutoff constant may depend on
the window. -/
structure LogCrossingCutoffs (Ω : Set R3) (H : R3 → ℝ) where
  lower : ℝ
  lower_pos : 0 < lower
  volume : ℝ
  volume_nonneg : 0 ≤ volume
  cutoffs : ∀ η > (0 : ℝ), ∃ (χ : ℕ → R3 → ℝ) (K : ℝ), 0 ≤ K ∧
    (∀ n, IsTest (χ n) ∧ tsupport (χ n) ⊆ Ω) ∧
    ∀ᶠ n : ℕ in atTop,
      lower * (n : ℝ) ^ 3 ≤ directionalEnergy (fun i x => χ n x * (partialDeriv i H x / H x)) ∧
      kinetic (χ n) ≤ K * (n : ℝ) ^ 2 ∧ mass (χ n) ≤ volume * η * (n : ℝ) ^ 3

/-- The logarithmic annular cutoff bounds contradict a fixed
infinitesimal form bound after choosing the support window and then
sending the annulus to infinity. -/
theorem LogCrossingCutoffs.not_inInfinitesimalClass {Ω : Set R3} (hΩ : IsOpen Ω)
    {H v : R3 → ℝ} (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hEq : ∀ x ∈ Ω, Δ H x = 2 * v x * H x)
    (hC : LogCrossingCutoffs Ω H) : ¬ InInfinitesimalClass v := by
  intro hv
  obtain ⟨C, hCN, hBound⟩ := realCutoffBound hv
  let η := hC.lower / (8 * (C * hC.volume + 1))
  have hd0 : 0 < C * hC.volume + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCN hC.volume_nonneg) (by norm_num)
  have hd : 0 < 8 * (C * hC.volume + 1) := mul_pos (by norm_num) hd0
  have hη : 0 < η := div_pos hC.lower_pos hd
  have hSmall : 4 * C * (hC.volume * η) ≤ hC.lower / 2 := by
    calc
      _ = (hC.lower / 2) * (C * hC.volume / (C * hC.volume + 1)) := by
        dsimp [η]
        field_simp [hd0.ne']
        ring
      _ ≤ _ := mul_le_of_le_one_right (by linarith [hC.lower_pos])
        ((div_le_one hd0).2 (le_add_of_nonneg_right (by norm_num)))
  obtain ⟨χ, K, hK, hχ, hAnn⟩ := hC.cutoffs η hη
  obtain ⟨n, hn, hnL⟩ :=
    (hAnn.and (eventually_gt_atTop (⌈12 * K / hC.lower⌉₊))).exists
  have hnN : 0 < n := (Nat.zero_le _).trans_lt hnL
  have hnP : 0 < (n : ℝ) := Nat.cast_pos.mpr hnN
  have hnR : 12 * K / hC.lower < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hnL)
  have hblow : 6 * K * (n : ℝ) ^ 2 < (hC.lower / 2) * (n : ℝ) ^ 3 := by
    have hs := (div_lt_iff₀ hC.lower_pos).1 hnR
    have hs' : 6 * K < (hC.lower / 2) * (n : ℝ) := by linarith
    calc
      _ < ((hC.lower / 2) * (n : ℝ)) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hs' (by positivity)
      _ = _ := by ring
  have hMul := (logGradientEnergy_le_of_classical_zeroMode hΩ hH hHP hEq (hχ n).1 (hχ n).2).2.2
  have hForm := (hBound (χ n) (hχ n).1).2
  have hUpper :
      directionalEnergy (fun i x => χ n x * (partialDeriv i H x / H x)) ≤
        6 * kinetic (χ n) + (4 * C) * mass (χ n) := by linarith
  have hM : 4 * C * mass (χ n) ≤ (hC.lower / 2) * (n : ℝ) ^ 3 := by
    calc
      _ ≤ 4 * C * (hC.volume * η * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hn.2.2 (by positivity)
      _ = (4 * C * (hC.volume * η)) * (n : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (by positivity)
  have hT := hn.1.trans hUpper
  have hD : 6 * kinetic (χ n) < (hC.lower / 2) * (n : ℝ) ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hn.2.1 (by norm_num : (0 : ℝ) ≤ 6)).trans_lt ?_
    simpa only [mul_assoc] using hblow
  nlinarith only [hT, hM, hD]

end MolecularGround.Fractional.ReciprocalCrossing
