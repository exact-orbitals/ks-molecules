module

public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Analysis.CompactVariations

/-!
# The equation of a factor divided by its length

Let `U` be a function with values in a Hilbert space that satisfies `-½ ΔU + v U = D U`, and let
`ρ = |U|²`. If the potential is `v = (¼ Δρ - ½ |∇U|² + ⟨D U, U⟩) / ρ`, the potential and the
Laplacian of `ρ` drop out of the equation of the unit vectors `u = U / √ρ`:
`-div(ρ ∇u) = ρ (|∇u|² - 2 ⟨D u, u⟩) u + 2 ρ D u`
(`isUnitSolution_of_equation`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ s l V : R3 → ℝ} {ds : Fin 3 → R3 → ℝ} {D : H →L[ℝ] H} {u U : R3 → H} {du G : Fin 3 → R3 → H}

/-- The unit vectors `u` solve `-div(ρ ∇u) = ρ (|∇u|² - 2 ⟨D u, u⟩) u + 2 ρ D u`, tested against
bounded functions in `H¹` with compact support. -/
structure IsUnitSolution (ρ : R3 → ℝ) (D : H →L[ℝ] H) (u : R3 → H) (du : Fin 3 → R3 → H) :
    Prop where
  isLocalH1 : IsLocalH1 Set.univ u du
  norm_eq : ∀ᵐ x, ‖u x‖ = 1
  equation : ∀ z dz, IsLocalH1 Set.univ z dz → HasCompactSupport z →
    ∫ x, ρ x * (∑ a, ⟪dz a x, du a x⟫_ℝ -
      (∑ a, ‖du a x‖ ^ 2 - 2 * ⟪D (u x), u x⟫_ℝ) * ⟪z x, u x⟫_ℝ - 2 * ⟪z x, D (u x)⟫_ℝ) = 0

/-- Unit vectors are orthogonal to their derivatives. -/
lemma IsLocalH1.inner_gradient_eq_zero (h : IsLocalH1 Set.univ u du) (h1 : ∀ᵐ x, ‖u x‖ = 1) :
    ∀ᵐ x, ∀ a, ⟪u x, du a x⟫_ℝ = 0 := by
  refine ae_all_iff.2 fun a => ?_
  have h2 := (h.inner isOpen_univ h).gradient_ae_eq (.const (1 : ℝ)) (h1.mono fun x hx => by
    simp only [real_inner_self_eq_norm_sq, hx, one_pow]) a
  filter_upwards [h2] with x hx
  rw [real_inner_comm (u x)] at hx
  linarith

/-- The Laplacian of `ρ` tested against a function in `H¹`. -/
lemma IsWeakLaplacian.integral_mul_eq (hl : IsWeakLaplacian ρ l) (hρ : Continuous ρ)
    (hl2 : ∀ K, IsCompact K → MemLp (K.indicator l) 2 volume) (hU : HasH1Gradient U G)
    (hUρ : ∀ᵐ x, ‖U x‖ ^ 2 = ρ x) {χ : R3 → ℝ} {dχ : Fin 3 → R3 → ℝ}
    (hχ : IsLocalH1 Set.univ χ dχ) (hc : HasCompactSupport χ) (hUb : LocallyMemLp Set.univ U ∞) :
    Integrable (fun x => 1 / 2 * (χ x * l x) + ∑ a, dχ a x * ⟪G a x, U x⟫_ℝ) ∧
      ∫ x, (1 / 2 * (χ x * l x) + ∑ a, dχ a x * ⟪G a x, U x⟫_ℝ) = 0 := by
  have h1 := hl.integral_gradient_eq hρ hl2 hU hUρ (hχ.hasH1Gradient hc) hc
  have i1 : Integrable fun x => χ x * l x := by
    refine (hχ.bounded.bilin (r := 1) (ContinuousLinearMap.mul ℝ ℝ)
      (.of_locallyIntegrable hl.locallyIntegrable)).integrable_of_eq_zero hc.isCompact
      (ae_of_all _ fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 : ∀ a, Integrable fun x => dχ a x * ⟪G a x, U x⟫_ℝ := fun a => by
    have h2 : LocallyMemLp Set.univ (fun x => ⟪G a x, U x⟫_ℝ) 2 :=
      (LocallyMemLp.of_memLp (hU.memLp_gradient a)).bilin (innerSL ℝ) hUb
    refine ((hχ.gradient a).bilin (r := 1) (ContinuousLinearMap.mul ℝ ℝ)
      h2).integrable_of_eq_zero hc.isCompact ((hχ.gradient_eq_zero a).mono fun x hx hx' => ?_)
    simp [hx hx']
  have i3 : Integrable fun x => ∑ a, dχ a x * ⟪G a x, U x⟫_ℝ :=
    integrable_finsetSum _ fun a _ => i2 a
  refine ⟨(i1.const_mul _).add i3, ?_⟩
  rw [integral_add (i1.const_mul _) i3, integral_const_mul,
    integral_finsetSum _ fun a _ => i2 a, h1]
  ring

/-- **The equation of the unit vectors.** -/
theorem isUnitSolution_of_equation (hs : IsLocalH1 Set.univ s ds) (hsc : Continuous s)
    (hs0 : ∀ x, 0 < s x) (hρs : ∀ x, ρ x = s x ^ 2) (hl : IsWeakLaplacian ρ l)
    (hl2 : ∀ K, IsCompact K → MemLp (K.indicator l) 2 volume) (hU : HasH1Gradient U G)
    (hUs : ∀ᵐ x, ‖U x‖ = s x) (hV : LocallyIntegrable V volume)
    (hVl : ∀ᵐ x, V x * ρ x = l x / 4 - 1 / 2 * ∑ a, ‖G a x‖ ^ 2 + ⟪D (U x), U x⟫_ℝ)
    (he : ∀ w dw, IsLocalH1 Set.univ w dw → HasCompactSupport w →
      1 / 2 * (∫ x, ∑ a, ⟪dw a x, G a x⟫_ℝ) + ∫ x, V x * ⟪w x, U x⟫_ℝ = ∫ x, ⟪w x, D (U x)⟫_ℝ) :
    ∃ du, IsUnitSolution ρ D (fun x => (s x)⁻¹ • U x) du ∧
      ∀ᵐ x, ∀ a, G a x = s x • du a x + ds a x • (s x)⁻¹ • U x := by
  have hUb : LocallyMemLp Set.univ U ∞ := fun K _ hK => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine MemLp.of_bound hU.memLp.aestronglyMeasurable.restrict C
      ((ae_restrict_iff' hK.measurableSet).2 (hUs.mono fun x hx hxK => ?_))
    rw [hx]
    exact (le_abs_self _).trans (hC x hxK)
  have hUL : IsLocalH1 Set.univ U G := .of_hasH1Gradient hU hUb
  have hinv := hs.inv isOpen_univ fun K _ hK => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, -, hx⟩ := hK.exists_isMinOn hne hsc.continuousOn
      exact ⟨s x, hs0 x, ae_of_all _ fun y hy => hx hy⟩
  have hu := hinv.smul isOpen_univ hUL
  set u : R3 → H := fun x => (s x)⁻¹ • U x with hudef
  set du : Fin 3 → R3 → H := fun a x => (s x)⁻¹ • G a x + (-(s x ^ 2)⁻¹ * ds a x) • U x with hdu
  have hUu : ∀ x, U x = s x • u x := fun x => (smul_inv_smul₀ (hs0 x).ne' _).symm
  have hGu : ∀ x a, G a x = s x • du a x + ds a x • u x := fun x a => by
    have h0 := (hs0 x).ne'
    simp only [hdu, hudef, smul_add, smul_smul, mul_inv_cancel₀ h0, one_smul, add_assoc, ← add_smul]
    rw [show s x * (-(s x ^ 2)⁻¹ * ds a x) + ds a x * (s x)⁻¹ = 0 by field_simp; ring, zero_smul,
      add_zero]
  have hu1 : ∀ᵐ x, ‖u x‖ = 1 := hUs.mono fun x hx => by
    rw [hudef, norm_smul, hx, norm_inv, Real.norm_of_nonneg (hs0 x).le,
      inv_mul_cancel₀ (hs0 x).ne']
  have hu0 := hu.inner_gradient_eq_zero hu1
  refine ⟨du, ⟨hu, hu1, fun z dz hz hc => ?_⟩, ae_of_all _ fun x a => hGu x a⟩
  have hw := hs.smul isOpen_univ hz
  have hwc : HasCompactSupport fun x => s x • z x := hc.smul_left
  have hχ := hz.inner isOpen_univ hu
  have hχc : HasCompactSupport fun x => ⟪z x, u x⟫_ℝ := hc.mono' fun x hx =>
    subset_tsupport _ fun h => hx (by simp [h])
  have hρ : Continuous ρ := (hsc.pow 2).congr fun x => (hρs x).symm
  obtain ⟨j1, j2⟩ := hl.integral_mul_eq hρ hl2 hU (hUs.mono fun x hx => by rw [hx, hρs]) hχ hχc hUb
  have e1 := he _ _ hw hwc
  have i1 : Integrable fun x => ∑ a, ⟪s x • dz a x + ds a x • z x, G a x⟫_ℝ :=
    integrable_finsetSum _ fun a _ => integrable_inner_of_memLp
      ((hw.hasH1Gradient hwc).memLp_gradient a) (hU.memLp_gradient a)
  have i2 : Integrable fun x => V x * ⟪s x • z x, U x⟫_ℝ := by
    refine ((LocallyMemLp.of_locallyIntegrable hV).bilin (r := 1) (ContinuousLinearMap.mul ℝ ℝ)
      (hw.inner isOpen_univ hUL).bounded).integrable_of_eq_zero hwc.isCompact
      (ae_of_all _ fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have i3 : Integrable fun x => ⟪s x • z x, D (U x)⟫_ℝ :=
    integrable_inner_of_memLp (hw.hasH1Gradient hwc).memLp (D.comp_memLp' hU.memLp)
  have i4 : Integrable fun x => 1 / 2 * ∑ a, ⟪s x • dz a x + ds a x • z x, G a x⟫_ℝ +
      V x * ⟪s x • z x, U x⟫_ℝ := (i1.const_mul _).add i2
  have i5 : Integrable fun x => 1 / 2 * ∑ a, ⟪s x • dz a x + ds a x • z x, G a x⟫_ℝ +
      V x * ⟪s x • z x, U x⟫_ℝ - ⟪s x • z x, D (U x)⟫_ℝ := i4.sub i3
  have e2 : ∫ x, (2 * (1 / 2 * ∑ a, ⟪s x • dz a x + ds a x • z x, G a x⟫_ℝ +
      V x * ⟪s x • z x, U x⟫_ℝ - ⟪s x • z x, D (U x)⟫_ℝ) -
      (1 / 2 * (⟪z x, u x⟫_ℝ * l x) +
        ∑ a, (⟪z x, du a x⟫_ℝ + ⟪dz a x, u x⟫_ℝ) * ⟪G a x, U x⟫_ℝ)) = 0 := by
    rw [integral_sub (i5.const_mul 2) j1, j2, integral_const_mul, integral_sub i4 i3,
      integral_add (i1.const_mul _) i2, integral_const_mul, e1]
    ring
  rw [← e2]
  refine integral_congr_ae ?_
  filter_upwards [hVl, hu1, hu0] with x h1 h2 h3
  have h4 : ∀ a, ⟪du a x, u x⟫_ℝ = 0 := fun a => by rw [real_inner_comm, h3 a]
  have h5 : ⟪u x, u x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h6 : ∀ a, ‖G a x‖ ^ 2 = ρ x * ‖du a x‖ ^ 2 + ds a x ^ 2 := fun a => by
    rw [hGu, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h4]
    simp only [norm_smul, h2, mul_pow, Real.norm_eq_abs, sq_abs, hρs]
    ring
  have h7 : V x * ⟪s x • z x, U x⟫_ℝ = (l x / 4 - 1 / 2 * ∑ a, ‖G a x‖ ^ 2 +
      ⟪D (U x), U x⟫_ℝ) * ⟪z x, u x⟫_ℝ := by
    rw [← h1, hUu x, real_inner_smul_left, real_inner_smul_right, hρs]
    ring
  rw [h7]
  simp only [h6]
  simp only [hGu, hUu x, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h4, h5, hρs, Fin.sum_univ_three]
  ring

end MolecularGround
