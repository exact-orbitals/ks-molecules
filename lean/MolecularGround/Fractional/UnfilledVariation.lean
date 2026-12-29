module

public import MolecularGround.Fractional.Factors
public import MolecularGround.Analysis.VariationProducts

/-!
# Multiplying the unfilled orbitals

The filled part is unchanged before rescaling. The gap between the remaining
occupations and two absorbs the cross term against the orthogonal complement.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The gap absorbs the mixed term in the square of the unfilled norm. -/
theorem unfilled_square_le {c a b : ℝ} (hc : c < 2) :
    c * (a + b) ^ 2 ≤ 2 * a ^ 2 + (2 * c / (2 - c)) * b ^ 2 := by
  have hd : 0 < 2 - c := sub_pos.mpr hc
  have h := div_nonneg (sq_nonneg ((2 - c) * a - c * b)) hd.le
  have he : 2 * a ^ 2 + (2 * c / (2 - c)) * b ^ 2 - c * (a + b) ^ 2 =
      ((2 - c) * a - c * b) ^ 2 / (2 - c) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact h

/-- If `A` is the squared norm of the filled projection of a test vector and
`a²` the squared norm of its orthogonal complement, the combined cap can
grow only quadratically in the multiplier parameter. -/
theorem unfilled_cap_le {c A a M t L Q : ℝ} (hc : c < 2)
    (hparts : A + a ^ 2 = M ^ 2) (hQ : Q ≤ c * (a + |t| * L * M) ^ 2) :
    2 * A + Q ≤ 2 * (1 + (c * L ^ 2 / (2 - c)) * t ^ 2) * M ^ 2 := by
  calc
    2 * A + Q ≤ 2 * A + (2 * a ^ 2 + (2 * c / (2 - c)) * (|t| * L * M) ^ 2) :=
      add_le_add_right (hQ.trans (unfilled_square_le hc)) _
    _ = 2 * (1 + (c * L ^ 2 / (2 - c)) * t ^ 2) * M ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      linear_combination 2 * hparts

/-- Cap for the orthogonal pair of filled and multiplied unfilled factors.
Here `U` is the unfilled response to a test vector and `V` its response to
that vector multiplied by `u`, with bound `L` for `|u|`. -/
theorem unfilled_pair_cap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : H} {c A a M t L : ℝ} (hc₀ : 0 ≤ c) (hc : c < 2)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hL : 0 ≤ L) (hparts : A + a ^ 2 = M ^ 2)
    (hU : ‖U‖ ^ 2 ≤ c * a ^ 2) (hV : ‖V‖ ^ 2 ≤ c * (L * M) ^ 2) :
    2 * A + ‖U + t • V‖ ^ 2 ≤ 2 * (1 + (c * L ^ 2 / (2 - c)) * t ^ 2) * M ^ 2 := by
  have hU' : ‖U‖ ≤ √c * a := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hc₀]
  have hV' : ‖V‖ ≤ √c * (L * M) := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hc₀]
  have hsum : ‖U + t • V‖ ≤ √c * (a + |t| * L * M) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      ‖U‖ + |t| * ‖V‖ ≤ √c * a + |t| * (√c * (L * M)) :=
        add_le_add hU' (mul_le_mul_of_nonneg_left hV' (abs_nonneg _))
      _ = _ := by ring
  apply unfilled_cap_le hc hparts
  rw [← Real.sq_sqrt hc₀, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hsum 2

/-- Apply the cap estimate to one kernel test. The projection and Bessel
estimates enter as `hparts`, `hF`, `hU` and `hV`. -/
theorem unfilled_kernel_cap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F U : R3 → H} {u κ : R3 → ℝ} {c A a M t L : ℝ}
    (hc₀ : 0 ≤ c) (hc : c < 2) (ha : 0 ≤ a) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hparts : A + a ^ 2 = M ^ 2)
    (iF : Integrable (fun x => κ x • F x) volume)
    (iU : Integrable (fun x => κ x • U x) volume)
    (iV : Integrable (fun x => (κ x * u x) • U x) volume)
    (hF : ‖∫ x, κ x • F x‖ ^ 2 = 2 * A)
    (hU : ‖∫ x, κ x • U x‖ ^ 2 ≤ c * a ^ 2)
    (hV : ‖∫ x, (κ x * u x) • U x‖ ^ 2 ≤ c * (L * M) ^ 2)
    (hoU : ⟪∫ x, κ x • F x, ∫ x, κ x • U x⟫_ℝ = 0)
    (hoV : ⟪∫ x, κ x • F x, ∫ x, (κ x * u x) • U x⟫_ℝ = 0) :
    ‖∫ x, κ x • (F x + (1 + t * u x) • U x)‖ ^ 2 ≤
      2 * (1 + (c * L ^ 2 / (2 - c)) * t ^ 2) * M ^ 2 := by
  have he : (∫ x, κ x • (F x + (1 + t * u x) • U x)) =
      (∫ x, κ x • F x) + ((∫ x, κ x • U x) + t • ∫ x, (κ x * u x) • U x) := by
    calc
      _ = ∫ x, κ x • F x + (κ x • U x + t • ((κ x * u x) • U x)) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        simp only [smul_add, add_smul, one_smul, smul_smul]
        rw [mul_left_comm (κ x) t (u x)]
      _ = _ := by
        have e₁ := integral_add iF (iU.add (iV.smul t))
        have e₂ := integral_add iU (iV.smul t)
        simp only [Pi.add_def, Pi.smul_apply] at e₁ e₂
        rw [e₁, e₂, integral_smul]
  rw [he, norm_add_sq_real, inner_add_right, real_inner_smul_right, hoU, hoV,
    mul_zero, add_zero, mul_zero, add_zero, hF]
  exact unfilled_pair_cap hc₀ hc ha hM hL hparts hU hV

/-- The exact relative density of the rescaled trial with multiplier `1 + t*u`.
In the caller `p` is the unfilled density divided by the original density. -/
theorem unfilled_density_eq (ρ p u t C : ℝ) (hC : 0 ≤ C) :
    (ρ * (1 - p) + (1 + t * u) ^ 2 * (ρ * p)) / (1 + C * t ^ 2) =
      ρ * (1 + (2 * t * (u * p) + t ^ 2 * (u ^ 2 * p - C)) / (1 + C * t ^ 2)) := by
  have hd : 0 < 1 + C * t ^ 2 := by positivity
  field_simp
  ring

/-- The unfilled factor is dominated by the total density, so the relative
variation product rule applies to it in the Hilbert space of orbitals. -/
theorem unfilled_product_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ρ u : R3 → ℝ} {du : Fin 3 → R3 → ℝ} {U : R3 → H}
    {G : Fin 3 → R3 → H} (hu : IsRelativeVariation ρ u du) (hρ : Continuous ρ)
    (hρ₀ : ∀ x, 0 < ρ x) (hG : HasH1Gradient U G) (hU : ∀ᵐ x, ‖U x‖ ^ 2 ≤ ρ x) :
    HasH1Gradient (fun x => u x • U x) (fun a x => u x • G a x + du a x • U x) := by
  have hgm := fun a => (hu.locallyIntegrable a).aestronglyMeasurable
  have huL := hu.isLocalH1 hρ hρ₀
  refine ⟨hu.bounded.smul hG.memLp, fun a =>
    (hu.bounded.smul (hG.memLp_gradient a)).add ?_, fun η hη a => ?_⟩
  · have hm := (hgm a).smul hG.memLp.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
    refine (hu.integrable a).mono' (hm.norm.pow 2) (hU.mono fun x hx => ?_)
    change ‖‖du a x • U x‖ ^ 2‖ ≤ ρ x * du a x ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  · exact huL.weak.bilin isOpen_univ
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H) huL.memLp_two huL.gradient
      (fun η hη _ a => hG.weak η hη a) (.of_memLp hG.memLp)
      (fun a => .of_memLp (hG.memLp_gradient a)) η hη (Set.subset_univ _) a

/-- The relative-variation algebra contains products. This is used for
`u*p` and `u²*p` with `p` the unfilled fraction of the density. -/
theorem exists_relativeVariation_mul {ρ u v s : R3 → ℝ} {du dv ds : Fin 3 → R3 → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hs : HasH1Gradient s ds)
    (hsc : Continuous s) (hs₀ : ∀ x, 0 < s x) (hsρ : ∀ x, s x ^ 2 = ρ x)
    (hu : IsRelativeVariation ρ u du) (hv : IsRelativeVariation ρ v dv) :
    ∃ g, IsRelativeVariation ρ (fun x => u x * v x) g := by
  let L := (eLpNorm u ∞ volume).toReal
  let M := (eLpNorm v ∞ volume).toReal
  have hsBound : ∀ᵐ x, s x ^ 2 ≤ 1 * ρ x := ae_of_all _ fun x => by rw [one_mul, hsρ]
  have hv' := hv.hasH1Gradient_mul hρ hρ₀ hs hsBound
  have hvBound : ∀ᵐ x, (v x * s x) ^ 2 ≤ M ^ 2 * ρ x := by
    filter_upwards [hv.abs_le] with x hx
    have hx' : v x ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v x)) hx 2
    rw [mul_pow, hsρ]
    exact mul_le_mul_of_nonneg_right hx' (hρ₀ x).le
  have huv := hu.hasH1Gradient_mul hρ hρ₀ hv' hvBound
  have huvBound : ∀ᵐ x, (u x * (v x * s x)) ^ 2 ≤ (L ^ 2 * M ^ 2) * ρ x := by
    filter_upwards [hu.abs_le, hvBound] with x hx hy
    have hx' : u x ^ 2 ≤ L ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
    rw [mul_pow, mul_assoc]
    exact mul_le_mul hx' hy (sq_nonneg _) (sq_nonneg _)
  have hquot := HasH1Gradient.isRelativeVariation_div hs hsc hs₀ hsρ huv huvBound
  have he : (fun x => (s x)⁻¹ * (u x * (v x * s x))) = fun x => u x * v x := by
    funext x
    field_simp [(hs₀ x).ne']
  rw [he] at hquot
  exact ⟨_, hquot⟩

/-- The unfilled fraction is a relative variation because the filled density
is a finite sum of occupied orbital squares. -/
theorem exists_unfilledFraction_variation {ρ s : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hs : HasH1Gradient s ds)
    (hsc : Continuous s) (hs₀ : ∀ x, 0 < s x) (hsρ : ∀ x, s x ^ 2 = ρ x)
    (F : Finset ℕ) {φ : ℕ → R3 → ℝ} {g : ℕ → Fin 3 → R3 → ℝ}
    (hφ : ∀ i ∈ F, HasH1Gradient (φ i) (g i))
    (hbound : ∀ i ∈ F, ∀ᵐ x, (φ i x) ^ 2 ≤ ρ x) :
    ∃ dp, IsRelativeVariation ρ (fun x => 1 - ∑ i ∈ F, 2 * (φ i x ^ 2 / ρ x)) dp := by
  have hv : ∀ i ∈ F, ∃ di, IsRelativeVariation ρ (fun x => 2 * (φ i x ^ 2 / ρ x)) di := by
    intro i hi
    have hb : ∀ᵐ x, φ i x ^ 2 ≤ 1 * ρ x := by simpa using hbound i hi
    obtain ⟨di, hdi⟩ := exists_isRelativeVariation_mul_div
      hs hsc hs₀ hsρ (hφ i hi) (hφ i hi) hb hb
    refine ⟨fun a x => 2 * di a x, ?_⟩
    simpa only [pow_two] using hdi.const_mul 2
  choose! di hdi using hv
  have hsum := IsRelativeVariation.sum hρ hρ₀ F hdi
  have hp := (IsRelativeVariation.const ρ 1).add (fun x => (hρ₀ x).le)
    (hsum.const_mul (-1)) hρ.aestronglyMeasurable
  refine ⟨fun a x => -(∑ i ∈ F, di i a x), ?_⟩
  simpa only [zero_add, neg_one_mul, sub_eq_add_neg] using hp

/-- Exact kinetic expansion for the unfilled factor and the gradient of its
product with the relative variation. -/
theorem unfilled_kinetic_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G J : Fin 3 → R3 → H} (hG : ∀ a, MemLp (G a) 2 volume)
    (hJ : ∀ a, MemLp (J a) 2 volume) (t : ℝ) :
    (1 / 2 * ∑ a, ∫ x, ‖G a x + t • J a x‖ ^ 2) =
      (1 / 2 * ∑ a, ∫ x, ‖G a x‖ ^ 2) +
        t * (∑ a, ∫ x, ⟪G a x, J a x⟫_ℝ) + t ^ 2 * (1 / 2 * ∑ a, ∫ x, ‖J a x‖ ^ 2) := by
  have hterm : ∀ a, (∫ x, ‖G a x + t • J a x‖ ^ 2) =
      (∫ x, ‖G a x‖ ^ 2) + 2 * t * (∫ x, ⟪G a x, J a x⟫_ℝ) +
        t ^ 2 * (∫ x, ‖J a x‖ ^ 2) := by
    intro a
    have ig := (hG a).integrable_norm_pow two_ne_zero
    have ij := (hJ a).integrable_norm_pow two_ne_zero
    have ii := integrable_inner_of_memLp (hG a) (hJ a)
    calc
      _ = ∫ x, ‖G a x‖ ^ 2 + (2 * t) * ⟪G a x, J a x⟫_ℝ + t ^ 2 * ‖J a x‖ ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      _ = _ := by
        have e₁ := integral_add (ig.add (ii.const_mul (2 * t))) (ij.const_mul (t ^ 2))
        have e₂ := integral_add ig (ii.const_mul (2 * t))
        simp only [Pi.add_def, integral_const_mul] at e₁ e₂
        rw [e₁, e₂]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The trial estimate consumed by the supporting functional. The trial may
have a different real trace for each parameter. `p` is the relative density
of the unfilled part. `K` and `E` are the linear and quadratic changes of its
kinetic energy before the common rescaling. -/
structure HasUnfilledTrials (ρ p u : R3 → ℝ) (T K E : ℝ) where
  correction : ℝ
  correction_nonneg : 0 ≤ correction
  trial : ∀ᶠ t : ℝ in 𝓝 0, ∃ (M U : ℝ) (η : DensityMatrix ℝ M),
    η.HasDensity (fun x => ρ x * (1 +
      (2 * t * (u x * p x) + t ^ 2 * (u x ^ 2 * p x - correction)) /
        (1 + correction * t ^ 2))) ∧
    η.HasKineticEnergy U ∧ U ≤ (T + t * K + t ^ 2 * E) / (1 + correction * t ^ 2)

/-- Rescale an unnormalized factor to restore the cap, then diagonalize it at
its own real trace. The hypotheses state the three estimates on the factor
before rescaling, so none of them depends on that trace. -/
def hasUnfilledTrials_of_factor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ρ p u : R3 → ℝ} {T K E C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ t : ℝ in 𝓝 0, ∃ (W : R3 → H) (G : Fin 3 → R3 → H),
      HasH1Gradient W G ∧
      (∀ᵐ x, ‖W x‖ ^ 2 = ρ x * (1 - p x) + (1 + t * u x) ^ 2 * (ρ x * p x)) ∧
      (1 / 2 * ∑ a, ∫ x, ‖G a x‖ ^ 2) ≤ T + t * K + t ^ 2 * E ∧
      ∀ κ : R3 → ℝ, MemLp κ 2 volume →
        ‖∫ x, κ x • W x‖ ^ 2 ≤ 2 * (1 + C * t ^ 2) * ∫ x, κ x ^ 2) :
    HasUnfilledTrials ρ p u T K E := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf] with t ht
  obtain ⟨W, G, hG, hden, hkin, hcap⟩ := ht
  let d := 1 + C * t ^ 2
  let s := √d⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : ∀ y : H, ‖s • y‖ ^ 2 = ‖y‖ ^ 2 / d := by
    intro y
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.mpr hd.le)]
    exact mul_comm _ _
  let σ : R3 → ℝ := fun x => ρ x * (1 +
    (2 * t * (u x * p x) + t ^ 2 * (u x ^ 2 * p x - C)) / d)
  have hfactor : IsFactor (fun x => s • W x) (fun a x => s • G a x) σ
      ((T + t * K + t ^ 2 * E) / d) := by
    refine ⟨hG.const_smul s, ?_, ?_, ?_⟩
    · filter_upwards [hden] with x hx
      rw [hs, hx]
      exact unfilled_density_eq (ρ x) (p x) (u x) t C hC
    · simpa only [hs, div_eq_mul_inv, integral_mul_const, ← Finset.sum_mul, mul_assoc] using
        (div_le_div_of_nonneg_right hkin hd.le)
    · intro κ hκ
      have hI : (∫ x, κ x • (s • W x)) = s • ∫ x, κ x • W x := by
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun x => smul_comm (κ x) s (W x))
      rw [hI, hs, div_le_iff₀ hd]
      convert hcap κ hκ using 1; ring
  obtain ⟨η, U, hη, hT, hle⟩ := exists_densityMatrix_of_factor hfactor
    (N := ∫ x, σ x) rfl
  exact ⟨_, U, η, hη, hT, hle⟩

/-- Take the trial by keeping `F` fixed and replacing `U` by `(1+t*u)U`.
The kernel cap is the only assumption here on the complete trial. The
density and kinetic expansions follow from the two split factors. -/
def hasUnfilledTrials_of_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ρ p u : R3 → ℝ} {du : Fin 3 → R3 → ℝ} {F U : R3 → H}
    {D G : Fin 3 → R3 → H} {T C : ℝ} (hC : 0 ≤ C)
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hu : IsRelativeVariation ρ u du)
    (hF : HasH1Gradient F D) (hU : HasH1Gradient U G)
    (hdom : ∀ᵐ x, ‖U x‖ ^ 2 ≤ ρ x)
    (hden : ∀ᵐ x, ‖F x‖ ^ 2 = ρ x * (1 - p x) ∧ ‖U x‖ ^ 2 = ρ x * p x ∧
        ⟪F x, U x⟫_ℝ = 0)
    (hT : 1 / 2 * ∑ a, ∫ x, ‖D a x + G a x‖ ^ 2 ≤ T)
    (hcap : ∀ᶠ t : ℝ in 𝓝 0, ∀ κ : R3 → ℝ, MemLp κ 2 volume →
      ‖∫ x, κ x • (F x + (1 + t * u x) • U x)‖ ^ 2 ≤ 2 * (1 + C * t ^ 2) * ∫ x, κ x ^ 2) :
    let J : Fin 3 → R3 → H := fun a x => u x • G a x + du a x • U x
    HasUnfilledTrials ρ p u T (∑ a, ∫ x, ⟪D a x + G a x, J a x⟫_ℝ)
      (1 / 2 * ∑ a, ∫ x, ‖J a x‖ ^ 2) := by
  dsimp only
  apply hasUnfilledTrials_of_factor (H := H) hC
  have hmul := unfilled_product_gradient hu hρ hρ₀ hU hdom
  filter_upwards [hcap] with t ht
  let W : R3 → H := fun x => F x + (1 + t * u x) • U x
  let J : Fin 3 → R3 → H := fun a x => u x • G a x + du a x • U x
  let B : Fin 3 → R3 → H := fun a x => D a x + G a x + t • J a x
  refine ⟨W, B, ?_, ?_, ?_, ht⟩
  · have he : W = fun x => F x + U x + t • (u x • U x) := by
      funext x
      simp only [W, add_smul, one_smul, mul_smul, add_assoc]
    rw [he]
    exact (hF.add hU).add (hmul.const_smul t)
  · filter_upwards [hden] with x hx
    dsimp only [W]
    rw [norm_add_sq_real, real_inner_smul_right, hx.2.2, mul_zero, mul_zero, add_zero,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx.1, hx.2.1]
  · have he := unfilled_kinetic_eq
      (G := fun a x => D a x + G a x) (J := J)
      (fun a => (hF.memLp_gradient a).add (hU.memLp_gradient a)) hmul.memLp_gradient t
    dsimp only [B]
    rw [he]
    exact add_le_add_left (add_le_add_left hT _) _

/-- Both signs of the capped trial determine the supporting functional on
the unfilled part. The quadratic terms need only be admissible variations. -/
theorem HasUnfilledTrials.functional_eq {ρ p u : R3 → ℝ} {N T K E : ℝ}
    {γ : DensityMatrix ℝ N} {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ}
    (h : HasUnfilledTrials ρ p u T K E) (support : SupportsKineticEnergy ρ γ T ℓ)
    (hρ : ∀ x, 0 ≤ ρ x) (hρm : AEStronglyMeasurable ρ volume)
    {g₁ g₂ : Fin 3 → R3 → ℝ}
    (h₁ : IsRelativeVariation ρ (fun x => u x * p x) g₁)
    (h₂ : IsRelativeVariation ρ (fun x => u x ^ 2 * p x) g₂) :
    2 * ℓ (fun x => u x * p x) = K := by
  let A := ℓ (fun x => u x * p x)
  let B := ℓ (fun x => u x ^ 2 * p x - h.correction)
  have hl : ∀ᶠ t : ℝ in 𝓝 0,
      0 ≤ t * (K - 2 * A) + t ^ 2 * (E - h.correction * T - B) := by
    filter_upwards [h.trial] with t ht
    obtain ⟨M, U, η, hden, hkin, hU⟩ := ht
    let d := 1 + h.correction * t ^ 2
    have hC := h.correction_nonneg
    have hd : 0 < d := by dsimp [d]; positivity
    have h₂' := h₂.add hρ (IsRelativeVariation.const ρ (-h.correction)) hρm
    have hvar := ((h₁.const_mul (2 * t)).add hρ (h₂'.const_mul (t ^ 2)) hρm).const_mul d⁻¹
    let v : R3 → ℝ := fun x => (2 * t * (u x * p x) + t ^ 2 * (u x ^ 2 * p x - h.correction)) / d
    have hv : v = d⁻¹ • ((2 * t) • (fun x => u x * p x) +
        t ^ 2 • (fun x => u x ^ 2 * p x - h.correction)) := by
      funext x
      simp only [v, Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hr : ∃ g, IsRelativeVariation ρ v g := by
      have hv' : v = fun x =>
          d⁻¹ * (2 * t * (u x * p x) + t ^ 2 * (u x ^ 2 * p x + -h.correction)) := by
        funext x
        simp only [v, div_eq_mul_inv, sub_eq_add_neg, mul_comm d⁻¹]
      rw [hv']
      exact ⟨_, hvar⟩
    obtain ⟨g, hg⟩ := hr
    have he := (support.support v g hg M U η hden hkin).trans hU
    rw [hv, map_smul, map_add, map_smul, map_smul] at he
    change T + d⁻¹ * ((2 * t) * A + t ^ 2 * B) ≤ (T + t * K + t ^ 2 * E) / d at he
    have he' := (le_div_iff₀ hd).1 he
    have hcancel : (T + d⁻¹ * ((2 * t) * A + t ^ 2 * B)) * d =
        T * d + (2 * t) * A + t ^ 2 * B := by
      field_simp
      ring
    rw [hcancel] at he'
    dsimp [d] at he'
    nlinarith
  have hm : IsLocalMin (fun t : ℝ => t * (K - 2 * A) +
      t ^ 2 * (E - h.correction * T - B)) 0 := by
    simpa [IsLocalMin, IsMinFilter] using hl
  have hder : HasDerivAt (fun t : ℝ => t * (K - 2 * A) +
      t ^ 2 * (E - h.correction * T - B)) (K - 2 * A) 0 := by
    simpa [Pi.add_def, mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_mul (K - 2 * A)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (E - h.correction * T - B)))
  have hz := hm.hasDerivAt_eq_zero hder
  change K - 2 * ℓ (fun x => u x * p x) = 0 at hz
  linarith

end MolecularGround.Fractional
