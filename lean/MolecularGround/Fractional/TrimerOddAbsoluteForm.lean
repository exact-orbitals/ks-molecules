module

public import MolecularGround.Fractional.TrimerMirrorEvenCutoff

/-! The mirror-odd form minimum transfers the zero-state equation to a
signed-absolute competitor once its Sobolev gluing is available. -/

open Filter MeasureTheory Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- A sign transform with unchanged modulus and no greater gradient
energy satisfies the very same polarized equation on odd tests. -/
theorem odd_form_pairing_zero_of_modulus {v u w : R3 → ℝ} {du dw : Fin 3 → R3 → ℝ}
    (hu : IsOrbitalSolution v u du 0) (hV : LocallyIntegrable v volume)
    (hw : IsLocalH1 Set.univ w dw) (hOdd : ∀ x, w (g.reflect x) = -w x)
    (hSq : ∀ x, w x ^ 2 = u x ^ 2)
    (hCross : ∀ i x, w x * dw i x = u x * du i x)
    (hGrad : ∀ i x, dw i x ^ 2 ≤ du i x ^ 2)
    (hFloor : ∀ (a : R3 → ℝ) (da : Fin 3 → R3 → ℝ),
      IsLocalH1 Set.univ a da → HasCompactSupport a → (∀ᵐ x, a (g.reflect x) = -a x) →
      0 ≤ 1 / 2 * (∫ x, ∑ i, da i x ^ 2) + ∫ x, v x * a x ^ 2)
    {a : R3 → ℝ} {da : Fin 3 → R3 → ℝ} (ha : IsLocalH1 Set.univ a da)
    (hca : HasCompactSupport a) (haOdd : ∀ᵐ x, a (g.reflect x) = -a x) :
    ∫ x, formDensity v 0 a da w dw x = 0 := by
  obtain ⟨χ, C, hC, hχ, hχeven, hχplateau, hχgrad⟩ := g.exists_mirror_even_cutoffs
  let U (k : ℕ) (x : R3) := χ k x * u x
  let W (k : ℕ) (x : R3) := χ k x * w x
  let DU (k : ℕ) (i : Fin 3) (x : R3) := χ k x * du i x + partialDeriv i (χ k) x * u x
  let DW (k : ℕ) (i : Fin 3) (x : R3) := χ k x * dw i x + partialDeriv i (χ k) x * w x
  let δ (k : ℕ) := (3 / 2 : ℝ) * (C / ((k : ℝ) + 1)) ^ 2 * ∫ x, u x ^ 2
  have hU (k : ℕ) : IsLocalH1 Set.univ (U k) (DU k) :=
    (IsLocalH1.of_contDiff (hχ k).smooth).mul isOpen_univ hu.isLocalH1
  have hW (k : ℕ) : IsLocalH1 Set.univ (W k) (DW k) :=
    (IsLocalH1.of_contDiff (hχ k).smooth).mul isOpen_univ hw
  have hUc (k : ℕ) : HasCompactSupport (U k) := (hχ k).compact.mul_right
  have hWc (k : ℕ) : HasCompactSupport (W k) := (hχ k).compact.mul_right
  have hq (k : ℕ) : (∫ x, formDensity v 0 (W k) (DW k) (W k) (DW k) x) ≤ δ k := by
    have hCompare (x : R3) : formDensity v 0 (W k) (DW k) (W k) (DW k) x ≤
        formDensity v 0 (U k) (DU k) (U k) (DU k) x := by
      have hsq (i : Fin 3) : (DW k i x) ^ 2 ≤ (DU k i x) ^ 2 := by
        dsimp only [DW, DU]
        nlinarith [mul_le_mul_of_nonneg_left (hGrad i x) (sq_nonneg (χ k x)),
          congrArg (fun z => (χ k x * partialDeriv i (χ k) x) * z) (hCross i x),
          congrArg (fun z => (partialDeriv i (χ k) x) ^ 2 * z) (hSq x)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hsq i
      simp only [formDensity, ← sq, W, U, mul_pow, hSq]
      linarith
    exact (integral_mono (integral_formDensity hV 0 (hW k) (hWc k) (hW k)).1
      (integral_formDensity hV 0 (hU k) (hUc k) (hU k)).1 hCompare).trans
      (hu.form_smul_mem_Icc hV (hχ k) (hχgrad k)).2
  let B := ∫ x, formDensity v 0 a da w dw x
  let Q := ∫ x, formDensity v 0 a da a da x
  have hPair : ∀ᶠ k in atTop, (∫ x, formDensity v 0 a da (W k) (DW k) x) = B := by
    filter_upwards [hχplateau (tsupport a) hca.isCompact] with k hk
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 ha.gradient_eq_zero] with x hx
    by_cases hxs : x ∈ tsupport a
    · obtain ⟨he, hd⟩ := hk x hxs
      simp [formDensity, W, DW, he, hd]
    · simp [formDensity, W, DW, image_eq_zero_of_notMem_tsupport hxs, fun i => hx i hxs]
  have hsmall : Tendsto δ atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simp only [mul_zero, div_eq_mul_inv, one_mul] at ht
    simpa only [δ, div_eq_mul_inv, zero_pow two_ne_zero, mul_zero, zero_mul] using
      ((ht.pow 2).const_mul (3 / 2 : ℝ)).mul_const (∫ x, u x ^ 2)
  have hPos (s : ℝ) : 0 ≤ 2 * s * B + s ^ 2 * Q := by
    have hSeq : ∀ᶠ k in atTop, 0 ≤ δ k + 2 * s * B + s ^ 2 * Q := by
      filter_upwards [hPair] with k hk
      have hLoc := (hW k).add (ha.const_smul s)
      have hComp : HasCompactSupport (fun x => W k x + s • a x) :=
        (hWc k).add (hca.smul_left (f := fun _ => s))
      have hParity : ∀ᵐ x, W k (g.reflect x) + s • a (g.reflect x) = -(W k x + s • a x) := by
        filter_upwards [haOdd] with x hx
        simp only [W, hχeven, hOdd, hx, smul_eq_mul]
        ring
      have hLo := hFloor _ _ hLoc hComp hParity
      have hForm := (integral_formDensity hV 0 hLoc hComp hLoc).2
      have hAdd := integral_formDensity_add hV 0 (hW k) (hWc k) ha hca s
      rw [hk] at hAdd
      simp only [zero_mul, sub_zero, ← sq] at hForm
      linarith [hq k]
    have hLim := (hsmall.add_const (2 * s * B)).add_const (s ^ 2 * Q)
    simp only [zero_add] at hLim
    exact ge_of_tendsto hLim hSeq
  change B = 0
  by_contra hB
  have h1 := hPos (-B / (|Q| + 1))
  have h2 : 0 < |Q| + 1 := by positivity
  have h3 : 2 * (-B / (|Q| + 1)) * B + (-B / (|Q| + 1)) ^ 2 * Q =
      B ^ 2 * (Q - 2 * (|Q| + 1)) / (|Q| + 1) ^ 2 := by
    field_simp
    ring
  rw [h3] at h1
  have h4 : B ^ 2 * (Q - 2 * (|Q| + 1)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith [le_abs_self Q, abs_nonneg Q])
  exact (not_le.2 (div_neg_of_neg_of_pos h4 (by positivity))) h1

end MolecularGround.Fractional.EquilateralTrimer
