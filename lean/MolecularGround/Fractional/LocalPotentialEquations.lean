module

public import MolecularGround.Fractional.OrbitalEquations
public import MolecularGround.Analysis.RealTestForms

/-!
# The scalar potential in the zero-gauge equations

A bounded compactly supported Sobolev test belongs to the root domain. Products
with an occupied orbital divided by the density are compact relative variations.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

public section

namespace MolecularGround.Fractional

/-- The occupied weak equations and the lower bound for bounded compact tests
in the scalar potential, with the Fermi level at zero. -/
structure SolvesLocalPotentialEquations {N : ℝ} (ρ v : R3 → ℝ) (X : DensityMatrix ℝ N)
    (T : ℝ) (g : ℕ → Fin 3 → R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) : Prop where
  least : X.IsLeastKinetic ρ T
  gradient : ∀ i, X.occupation i ≠ 0 → HasH1Gradient (X.orbital i) (g i)
  kinetic : HasSum (fun i => X.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T
  filled : ∀ i, i ∈ F ↔ X.occupation i = 2
  energy : ∀ i, X.occupation i ≠ 0 → ε i ≤ 0 ∧ (i ∉ F → ε i = 0)
  locallyIntegrable : LocallyIntegrable v volume
  equation : ∀ i, X.occupation i ≠ 0 → ∀ a ga,
    MemLp a ∞ volume → HasCompactSupport a → HasH1Gradient a ga →
      1 / 2 * (∫ x, ∑ j, ga j x * g i j x) + ∫ x, v x * (a x * X.orbital i x) =
        ε i * ∫ x, a x * X.orbital i x
  lower : ∀ a ga, MemLp a ∞ volume → HasCompactSupport a → HasH1Gradient a ga →
    (∑ i ∈ F, ε i * (∫ x, a x * X.orbital i x) ^ 2) ≤
      1 / 2 * (∫ x, ∑ j, ga j x ^ 2) + ∫ x, v x * a x ^ 2

private theorem mem_rootDomain_of_compact {ρ a : R3 → ℝ} {ga : Fin 3 → R3 → ℝ}
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) (ha : MemLp a ∞ volume)
    (hc : HasCompactSupport a) (hga : HasH1Gradient a ga) : a ∈ rootDomain ρ := by
  let M := (eLpNorm a ∞ volume).toReal
  have hcap : ∀ᵐ x, |a x| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := volume)] with x hx
    rw [← eLpNorm_exponent_top ha.aestronglyMeasurable] at hx
    simpa [M] using ENNReal.toReal_mono ha.ne hx
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn
    (hρ.inv₀ fun x => (hp x).ne').continuousOn
  refine ⟨⟨ga, hga⟩, M ^ 2 * |C|, ?_⟩
  filter_upwards [hcap] with x hx
  by_cases hxK : x ∈ tsupport a
  · have hinv := (hC x hxK).trans (le_abs_self C)
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.2 (hp x).le),
      inv_le_iff_one_le_mul₀ (hp x)] at hinv
    rw [← sq_abs, mul_assoc]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) hinv)
  · rw [image_eq_zero_of_notMem_tsupport hxK, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hp x).le

/-- Substituting the compact-variation potential formula gives the occupied weak
equations and the compact-test form bound for the same matrix. -/
theorem SolvesZeroGaugeEquations.toLocalPotentialEquations
    {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ}
    {ds : Fin 3 → R3 → ℝ} (hX : SolvesZeroGaugeEquations ρ X T q F ε)
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (hv : LocallyIntegrable v volume)
    (hq : ∀ a ∈ rootDomain ρ, ∀ b ∈ rootDomain ρ, ∀ ga gb,
      HasH1Gradient a ga → HasH1Gradient b gb →
        q a b = 1 / 2 * (∫ x, ∑ j, ga j x * gb j x) - ℓ fun x => a x * b x / ρ x)
    (hℓ : ∀ u du, IsRelativeVariation ρ u du → HasCompactSupport u →
      ℓ u = -∫ x, v x * (ρ x * u x)) :
    ∃ g, SolvesLocalPotentialEquations ρ v X T g F ε := by
  obtain ⟨g, hg, hT⟩ := hX.least.2.1
  have hform {a b : R3 → ℝ} {ga gb : Fin 3 → R3 → ℝ}
      (ha : a ∈ rootDomain ρ) (hb : b ∈ rootDomain ρ)
      (hga : HasH1Gradient a ga) (hgb : HasH1Gradient b gb) (hc : HasCompactSupport a) :
      q a b = 1 / 2 * (∫ x, ∑ j, ga j x * gb j x) + ∫ x, v x * (a x * b x) := by
    obtain ⟨C, hC⟩ := ha.2
    obtain ⟨D, hD⟩ := hb.2
    obtain ⟨du, hu⟩ := exists_isRelativeVariation_mul_div hs hρ.sqrt
      (fun x => Real.sqrt_pos.2 (hp x)) (fun x => Real.sq_sqrt (hp x).le) hga hgb (C := max C D)
      (hC.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp x).le))
      (hD.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp x).le))
    have hcu : HasCompactSupport (fun x => a x * b x / ρ x) := by
      simp only [div_eq_mul_inv, mul_assoc]
      exact hc.mul_right
    rw [hq a ha b hb ga gb hga hgb, hℓ _ _ hu hcu, sub_neg_eq_add]
    simp only [mul_div_cancel₀ _ (hp _).ne']
  refine ⟨g, ⟨hX.least, hg, hT, hX.filled, hX.energy, hv, ?_, ?_⟩⟩
  · intro i hi a ga ha hc hga
    have hD := mem_rootDomain_of_compact hρ hp ha hc hga
    rw [← hform hD (hX.domain i hi) hga (hg i hi) hc]
    exact hX.equation i hi a hD
  · intro a ga ha hc hga
    have hD := mem_rootDomain_of_compact hρ hp ha hc hga
    have hle := hX.lower a hD
    rw [hform hD hD hga hga hc] at hle
    simpa only [← sq] using hle

namespace SolvesLocalPotentialEquations

variable {N T : ℝ} {ρ v : R3 → ℝ} {X : DensityMatrix ℝ N} {F : Finset ℕ} {ε : ℕ → ℝ}
  {g : ℕ → Fin 3 → R3 → ℝ}

/-- The zero-gauge lower bound on the real smooth core uses the actual occupied orbitals. -/
theorem core_lower (h : SolvesLocalPotentialEquations ρ v X T g F ε)
    {a : R3 → ℝ} (ha : IsTest a) :
    (∑ i ∈ F, ε i * (∫ x, a x * X.orbital i x) ^ 2) ≤ potentialForm v a := by
  have hle := h.lower a (fun i => partialDeriv i a) ((IsLocalH1.of_contDiff (Ω := Set.univ) ha.smooth).memLp_top ha.compact) ha.compact ha.hasH1Gradient
  simpa only [potentialForm, Real.norm_eq_abs, sq_abs] using hle

/-- The occupied-block bound gives a scalar lower bound on the real test core. -/
theorem core_semibounded (h : SolvesLocalPotentialEquations ρ v X T g F ε) :
    ∀ a : R3 → ℝ, IsTest a → -(∑ i ∈ F, |ε i|) * (∫ x, ‖a x‖ ^ 2) ≤ potentialForm v a := by
  intro a ha
  let A := ∫ x, ‖a x‖ ^ 2
  have hsq (i : ℕ) (hi : i ∈ F) : (∫ x, a x * X.orbital i x) ^ 2 ≤ A := by
    have hi₀ : X.occupation i ≠ 0 := by rw [(h.filled i).1 hi]; norm_num
    have ha₂ : MemLp a 2 volume := ha.memLp
    have hb := X.memLp i hi₀
    let u := ha₂.toLp a
    let z := hb.toLp (X.orbital i)
    have hu : ‖u‖ ^ 2 = A := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae ha₂.coeFn_toLp ha₂.coeFn_toLp]
      simp only [A, Real.inner_apply, ← sq, Real.norm_eq_abs, sq_abs]
    have hz : ‖z‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hb.coeFn_toLp hb.coeFn_toLp]
      have hh := X.orthonormal i i hi₀ hi₀
      simpa only [Real.inner_apply, ite_true, ← sq, Real.norm_eq_abs, sq_abs] using hh
    have hinner : ⟪u, z⟫_ℝ = ∫ x, a x * X.orbital i x := by
      rw [inner_eq_integral_of_ae ha₂.coeFn_toLp hb.coeFn_toLp]
      simp only [Real.inner_apply]
    rw [← hinner, ← hu, ← mul_one (‖u‖ ^ 2), ← hz, ← mul_pow]
    have h₀ : 0 ≤ ‖u‖ * ‖z‖ := by positivity
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg h₀]
      exact abs_real_inner_le_norm u z)
  refine le_trans ?_ (h.core_lower ha)
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi => by
    calc
      -(|ε i| * A) ≤ -|ε i| * (∫ x, a x * X.orbital i x) ^ 2 := by
        rw [neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (hsq i hi) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _)

end SolvesLocalPotentialEquations

end MolecularGround.Fractional
