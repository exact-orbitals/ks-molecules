module

public import MolecularGround.Fractional.TrimerTaggedKatoWeak
public import MolecularGround.Fractional.TrimerTaggedWeakMaximum

/-! Compact comparison for a continuous tagged-vector error controlled by an
inhomogeneous lower form. -/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A scalar supersolution bounds the full tagged-vector error through the
directional weak Laplacian and the two comparison boundaries. -/
theorem taggedError_compare_compact {K Ω : Set R3} {u l : R3 → H}
    {G : Fin 3 → R3 → H} {V S b : R3 → ℝ}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hu : HasH2Laplacian u G l) (huc : Continuous u)
    (hV : ContinuousOn V Ω) (hVp : ∀ x ∈ Ω, 0 < V x)
    (hS : ContinuousOn S Ω) (hSp : ∀ x ∈ Ω, 0 ≤ S x)
    (hEq : ∀ᵐ x ∂volume, x ∈ Ω →
      2 * (V x * ‖u x‖ ^ 2 - S x * ‖u x‖) ≤ ⟪u x,l x⟫_ℝ)
    (hbc : Continuous b) (hb : ContDiffOn ℝ ∞ b Ω)
    (hBarrier : ∀ x ∈ Ω, S x ≤ -(Δ b x)/2 + V x * b x)
    (hBoundary : ∀ x ∈ K, x ∉ Ω → ‖u x‖ ≤ b x) :
    ∀ x ∈ K, ‖u x‖ ≤ b x := by
  let f : R3 → ℝ := fun x => ‖u x‖ - b x
  have hf : Continuous f := huc.norm.sub hbc
  have hV' : ContinuousOn (fun x => 2 * V x) Ω := continuousOn_const.mul hV
  have hVp' (x) (hx : x ∈ Ω) : 0 < 2 * V x := mul_pos (by norm_num) (hVp x hx)
  have hhB (x) (hxK : x ∈ K) (hxN : x ∉ Ω) : f x ≤ 0 :=
    sub_nonpos.mpr (hBoundary x hxK hxN)
  have hh := weakPotential_compare_compact hK hΩ hΩK hf hV' hVp' hhB
  intro x hx
  apply sub_nonpos.mp
  refine hh (fun {η} hη hη0 hηΩ => ?_) x hx
  let Au : R3 → ℝ := fun y => 2 * (V y * ‖u y‖ - S y)
  let Af : R3 → ℝ := fun y => (2 * V y) * f y
  have hAu : ContinuousOn Au Ω := continuousOn_const.mul ((hV.mul huc.norm.continuousOn).sub hS)
  have hAf : ContinuousOn Af Ω := hV'.mul hf.continuousOn
  have hIu := (LocallyMemLp.of_continuousOn (p := 1) hAu).integrable_smul le_rfl
    hη.smooth.continuous hη.compact hηΩ
  have hIf := (LocallyMemLp.of_continuousOn (p := 1) hAf).integrable_smul le_rfl
    hη.smooth.continuous hη.compact hηΩ
  change Integrable (fun y => η y * Au y) at hIu
  change Integrable (fun y => η y * Af y) at hIf
  have hW := taggedNorm_weak_subsolution hu hEq hSp hη hη0 hηΩ hIu
  obtain ⟨hIb,hIBP⟩ := real_laplacian_pair_on hΩ hb hη hηΩ
  have hInt₁ : Integrable fun y => Δ η y * ‖u y‖ :=
    huc.norm.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hη.laplacian.smooth.continuous hη.laplacian.compact
  have hInt₂ : Integrable fun y => Δ η y * b y :=
    hbc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hη.laplacian.smooth.continuous hη.laplacian.compact
  have hP : (∫ y, η y * Af y) ≤ (∫ y, η y * Au y) - ∫ y, Δ b y * η y := by
    rw [← integral_sub hIu hIb]
    refine integral_mono hIf (hIu.sub hIb) fun y => ?_
    by_cases hy : η y = 0
    · simp [hy]
    have hB := hBarrier y (hηΩ (subset_tsupport _ hy))
    have h := mul_le_mul_of_nonneg_left hB (hη0 y)
    dsimp only [Au, Af, f]
    linarith only [h]
  calc
    _ ≤ (∫ y, η y * Au y) - ∫ y, Δ b y * η y := hP
    _ ≤ (∫ y, Δ η y * ‖u y‖) - ∫ y, Δ b y * η y := sub_le_sub_right hW _
    _ = _ := by
      rw [← hIBP, ← integral_sub hInt₁ hInt₂]
      congr 1
      funext y
      exact (mul_sub _ _ _).symm

end MolecularGround.Fractional.ReciprocalCrossing
