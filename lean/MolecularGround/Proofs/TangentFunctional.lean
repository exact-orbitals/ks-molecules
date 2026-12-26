module

public import MolecularGround.Analysis.LeastKinetic
public import MolecularGround.Analysis.NearbyDensities
public import MolecularGround.Analysis.Subgradient

/-!
# The tangent functional of the least kinetic energy

The least kinetic energy `T` of `ρ` is attained (`exists_least_kineticEnergy`). For a variation `u`
let `P u = u - (∫ ρ u) / N`, so that `ρ (1 + P u)` has the integral `N`. The kinetic energies of the
density matrices with this density are convex in `u`, they are at least `T` for `u = 0`, and they
are bounded for all small `u` (`exists_bounded_kineticEnergy`). So a linear functional is below them
(`exists_linearMap_le`). It is bounded, since it is bounded above for all small `u` and `-u`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

public section

namespace MolecularGround

variable {ρ : R3 → ℝ} {N : ℕ}

/-- Two density matrices have a mixture. -/
lemma exists_mixture {γ γ' : DensityMatrix ℝ N} {σ σ' : R3 → ℝ} {T T' : ℝ} (hσ : γ.HasDensity σ)
    (hT : γ.HasKineticEnergy T) (hσ' : γ'.HasDensity σ') (hT' : γ'.HasKineticEnergy T') {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hN : ∫ x, (s * σ x + t * σ' x) = N) :
    ∃ (γ₁ : DensityMatrix ℝ N) (T₁ : ℝ), γ₁.HasDensity (fun x => s * σ x + t * σ' x) ∧
      γ₁.HasKineticEnergy T₁ ∧ T₁ ≤ s * T + t * T' := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure R3)) := inferInstance
  have : TopologicalSpace.SeparableSpace
      (WithLp 2 (Lp ℝ 2 (volume : Measure R3) × Lp ℝ 2 (volume : Measure R3))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous
  obtain ⟨U, G, h, -⟩ := γ.exists_factor hσ hT
  obtain ⟨U', G', h', -⟩ := γ'.exists_factor hσ' hT'
  exact (h.combine h' hs ht hst).exists_densityMatrix hN

lemma variationSize_nonneg (ρ u : R3 → ℝ) (g : Fin 3 → R3 → ℝ) : 0 ≤ variationSize ρ u g :=
  add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

namespace IsRelativeVariation

variable {u : R3 → ℝ} {g : Fin 3 → R3 → ℝ}

lemma integrable_mul (h : IsRelativeVariation ρ u g) (hi : Integrable ρ) :
    Integrable fun x => ρ x * u x :=
  hi.mul_bdd (c := (eLpNorm u ∞ volume).toReal) h.locallyIntegrable_self.aestronglyMeasurable
    h.abs_le

lemma size_const_mul (_h : IsRelativeVariation ρ u g) (c : ℝ) :
    variationSize ρ (fun x => c * u x) (fun a x => c * g a x) = |c| * variationSize ρ u g := by
  have h1 : (eLpNorm (fun x => c * u x) ∞ volume).toReal =
      |c| * (eLpNorm u ∞ volume).toReal := by
    have := eLpNorm_const_smul c u ∞ (volume : Measure R3)
    rw [show (fun x => c * u x) = c • u from rfl, this, ENNReal.toReal_mul]
    simp
  have h2 : ∫ x, ρ x * ∑ a, (c * g a x) ^ 2 = c ^ 2 * ∫ x, ρ x * ∑ a, g a x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [variationSize, variationSize, h1, h2, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    mul_add]

/-- The mean value of a variation is at most its norm. -/
lemma abs_mean_le (h : IsRelativeVariation ρ u g) (hi : Integrable ρ) (hρ0 : ∀ x, 0 < ρ x)
    (hN : ∫ x, ρ x = N) (h1 : 1 ≤ N) :
    |(∫ x, ρ x * u x) / N| ≤ (eLpNorm u ∞ volume).toReal := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1
  rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0, ← hN, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (h.abs_le.mono fun x hx => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hρ0 x).le, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (hρ0 x).le

lemma size_sub_le (h : IsRelativeVariation ρ u g) (hi : Integrable ρ) (hρ0 : ∀ x, 0 < ρ x)
    (hN : ∫ x, ρ x = N) (h1 : 1 ≤ N) :
    variationSize ρ (fun x => u x + -((∫ x, ρ x * u x) / N)) (fun a x => g a x + 0) ≤
      2 * variationSize ρ u g := by
  have h2 : (eLpNorm (fun x => u x + -((∫ x, ρ x * u x) / N)) ∞ volume).toReal ≤
      2 * (eLpNorm u ∞ volume).toReal := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have hm : AEStronglyMeasurable (fun x => u x + -((∫ x, ρ x * u x) / N)) volume :=
      h.locallyIntegrable_self.aestronglyMeasurable.add aestronglyMeasurable_const
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_bound (h.abs_le.mono fun x hx => ?_)
    have h3 := h.abs_mean_le hi hρ0 hN h1
    rw [← abs_neg] at h3
    exact (abs_add_le _ _).trans (by linarith)
  have h3 := Real.sqrt_nonneg (∫ x, ρ x * ∑ a, g a x ^ 2)
  simp only [variationSize, add_zero] at h2 ⊢
  linarith

end IsRelativeVariation

/-- **Tangent functional.** -/
theorem tangentFunctional : TangentFunctional := by
  intro N ρ h1 hρ hρ0 hi hN ⟨ds, hs⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast h1
  obtain ⟨C, hC⟩ := exists_bounded_kineticEnergy hρ hρ0 hi hN hs
  -- the least kinetic energy
  obtain ⟨γ, T, hγ, hT, hmin⟩ := exists_least_kineticEnergy hi (fun x => (hρ0 x).le) hN (by
    obtain ⟨γ, T, h2, h3, -⟩ := hC _ _ (.const ρ 0) (by simp [variationSize]) (by simp)
    exact ⟨γ, T, by simpa using h2, h3⟩)
  -- the variations with the integral zero
  let m : (R3 → ℝ) → ℝ := fun u => (∫ x, ρ x * u x) / N
  have hP : ∀ {u g}, IsRelativeVariation ρ u g →
      IsRelativeVariation ρ (fun x => u x + -m u) (fun a x => g a x + 0) := fun h =>
    h.add (fun x => (hρ0 x).le) (.const ρ _) hρ.aestronglyMeasurable
  have hP0 : ∀ {u g}, IsRelativeVariation ρ u g → ∫ x, ρ x * (u x + -m u) = 0 := fun {u g} h => by
    simp only [mul_add]
    rw [integral_add (h.integrable_mul hi) (hi.mul_const _), integral_mul_const, hN]
    simp only [m]
    field_simp
    ring
  let Y : Submodule ℝ (R3 → ℝ) :=
    { carrier := {u | ∃ g, IsRelativeVariation ρ u g}
      zero_mem' := ⟨_, .const ρ 0⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ =>
        ⟨_, h.add (fun x => (hρ0 x).le) h' hρ.aestronglyMeasurable⟩
      smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, h.const_mul c⟩ }
  -- the energies of the density matrices
  let F : Y → Set ℝ := fun u => {r | ∃ (γ' : DensityMatrix ℝ N),
    γ'.HasDensity (fun x => ρ x * (1 + (u.1 x + -m u.1))) ∧ γ'.HasKineticEnergy (T + r)}
  have hnear : ∀ (u : Y) g, IsRelativeVariation ρ u.1 g → variationSize ρ u.1 g ≤ 1 / 4 →
      ∃ r ∈ F u, r ≤ C - T := fun u g h hsize => by
    obtain ⟨γ', T', h2, h3, h4⟩ := hC _ _ (hP h)
      ((h.size_sub_le hi hρ0 hN h1).trans (by linarith)) (hP0 h)
    exact ⟨T' - T, ⟨γ', h2, by rwa [add_sub_cancel]⟩, by linarith⟩
  have hm0 : m 0 = 0 := by simp [m]
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_le F ⟨γ, by simpa [hm0] using hγ, by rwa [add_zero]⟩
    (fun r ⟨γ', h2, h3⟩ => by
      have := hmin γ' _ (by simpa [hm0] using h2) h3
      linarith)
    (fun u v r ⟨γ₁, h2, h3⟩ s ⟨γ₂, h4, h5⟩ a b ha hb hab => by
      obtain ⟨g, hu⟩ := u.2
      obtain ⟨g', hv⟩ := v.2
      have hm1 : m (a • u + b • v : Y).1 = a * m u.1 + b * m v.1 := by
        have i1 := (hu.integrable_mul hi).const_mul a
        have i2 := (hv.integrable_mul hi).const_mul b
        have e1 : ∫ x, ρ x * (a • u + b • v : Y).1 x =
            a * (∫ x, ρ x * u.1 x) + b * ∫ x, ρ x * v.1 x := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        simp only [m, e1]
        ring
      have e : (fun x => ρ x * (1 + ((a • u + b • v : Y).1 x + -m (a • u + b • v : Y).1))) =
          fun x => a * (ρ x * (1 + (u.1 x + -m u.1))) + b * (ρ x * (1 + (v.1 x + -m v.1))) := by
        ext x
        rw [hm1]
        simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-ρ x) * hab
      have hint : ∀ {u g}, IsRelativeVariation ρ u g →
          Integrable (fun x => ρ x * (1 + (u x + -m u))) ∧
            ∫ x, ρ x * (1 + (u x + -m u)) = N := fun {u g} h => by
        have i1 := (hP h).integrable_mul hi
        simp only [mul_add, mul_one] at i1 ⊢
        refine ⟨hi.add i1, ?_⟩
        have h6 := hP0 h
        simp only [mul_add] at h6
        rw [integral_add hi i1, h6, hN, add_zero]
      obtain ⟨γ₃, T₃, h6, h7, h8⟩ := exists_mixture h2 h3 h4 h5 ha.le hb.le hab (by
        rw [integral_add ((hint hu).1.const_mul a) ((hint hv).1.const_mul b), integral_const_mul,
          integral_const_mul, (hint hu).2, (hint hv).2, ← add_mul, hab, one_mul])
      refine ⟨T₃ - T, ⟨γ₃, ?_, by rwa [add_sub_cancel]⟩, ?_⟩
      · rw [e]
        exact h6
      · linear_combination h8 + T * hab)
    (fun u => by
      obtain ⟨g, h⟩ := u.2
      have h2 : 0 < 4 * variationSize ρ u.1 g + 1 := by linarith [variationSize_nonneg ρ u.1 g]
      obtain ⟨r, hr, -⟩ := hnear ((4 * variationSize ρ u.1 g + 1)⁻¹ • u) _
        (h.const_mul (4 * variationSize ρ u.1 g + 1)⁻¹) (by
          refine (h.size_const_mul _).le.trans ?_
          rw [abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]
          linarith)
      exact ⟨_, inv_pos.2 h2, r, hr⟩)
  -- the bound
  have hupper : ∀ (u : Y) g, IsRelativeVariation ρ u.1 g → variationSize ρ u.1 g ≤ 1 / 4 →
      ℓ u ≤ C - T := fun u g h hsize => by
    obtain ⟨r, hr, hrC⟩ := hnear u g h hsize
    exact (hℓ u r hr).trans hrC
  obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
  have hℓY : ∀ {u g} (h : IsRelativeVariation ρ u g), ℓ' u = ℓ ⟨u, g, h⟩ := fun {u g} h =>
    LinearMap.congr_fun hℓ' ⟨u, g, h⟩
  refine ⟨γ, T, ℓ', hγ, hT, ?_, ⟨4 * (C - T), fun u g h => ?_⟩, fun u g h hu _ γ' T' h2 h3 => ?_⟩
  · -- constants
    have h2 : ∀ c : ℝ, ℓ' (fun _ => c) ≤ 0 := fun c => by
      rw [hℓY (.const ρ c)]
      refine hℓ _ 0 ⟨γ, ?_, by rwa [add_zero]⟩
      have : m (fun _ => c) = c := by
        simp only [m]
        rw [integral_mul_const, hN]
        field_simp
      simpa [this] using hγ
    have h3 : ℓ' (fun _ => (-1 : ℝ)) = -ℓ' fun _ => 1 := by
      rw [← map_neg]
      rfl
    linarith [h2 1, h2 (-1)]
  · -- the size of a multiple
    have h2 : ∀ c : ℝ, |c| * variationSize ρ u g ≤ 1 / 4 → c * ℓ' u ≤ C - T := fun c hc => by
      have h3 := hupper ⟨_, _, h.const_mul c⟩ _ (h.const_mul c) (by rwa [h.size_const_mul])
      rw [← hℓY (h.const_mul c)] at h3
      have h4 : ℓ' (fun x => c * u x) = c * ℓ' u := ℓ'.map_smul c u
      rwa [h4] at h3
    have h3 := h2 0 (by norm_num)
    rcases (variationSize_nonneg ρ u g).eq_or_lt with h0 | h0
    · have h4 : ℓ' u = 0 := by
        by_contra hne
        have h5 := h2 ((C - T + 1) / ℓ' u) (by rw [← h0]; norm_num)
        rw [div_mul_cancel₀ _ hne] at h5
        linarith
      rw [h4, ← h0]
      simp
    · have h4 : |(4 * variationSize ρ u g)⁻¹| * variationSize ρ u g ≤ 1 / 4 := by
        rw [abs_of_pos (by positivity)]
        field_simp
        norm_num
      have h5 := h2 _ h4
      have h6 := h2 (-(4 * variationSize ρ u g)⁻¹) (by rwa [abs_neg])
      rw [neg_mul, ← mul_neg] at h6
      rw [inv_mul_le_iff₀ (by positivity)] at h5 h6
      exact abs_le'.2 ⟨by linarith, by linarith⟩
  · have h4 := hℓ ⟨u, g, h⟩ (T' - T) ⟨γ', by simpa [m, hu] using h2, by rwa [add_sub_cancel]⟩
    rw [hℓY h]
    linarith

end MolecularGround
