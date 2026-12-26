module

public import MolecularGround.Analysis.CompactVariations
public import MolecularGround.Proofs.OrbitalFunctional

/-!
# The potential of the orbital equations

Let `ℓ` be a tangent functional of the least kinetic energy at a positive regular density `ρ`. For
a variation `u` with compact support, an integration by parts in the integral for `ℓ(u)` gives
`ℓ(u) = -∫ v ρ u` with `v = (¼ Δρ - τ + e) / ρ`, where `τ` is the density of the kinetic energy and
`e` the density of the orbital energies. So the equations of the occupied orbitals for the form
`½ ∫ ∇a·∇b - ℓ(a b / ρ)` are equations in the potential `v` (`orbitalEquationsExist`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

public section

namespace MolecularGround

variable {N : ℕ} {ρ l : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}

/-- A regular positive density satisfies the assumptions on `ρ` in the statement of the tangent
functional. -/
lemma IsRegularDensity.exists_hasRootGradient {mol : Molecule} (h : IsRegularDensity mol N ρ)
    (h0 : ∀ x, 0 < ρ x) : ∃ ds, HasRootGradient N ρ ds := by
  obtain ⟨ds, hds⟩ := h.sqrt_memH1
  exact ⟨ds, h.locallyLipschitz.continuous, h0, h.integrable, h.integral, hds⟩

/-- A bounded function with compact support is bounded by a multiple of `√ρ`. -/
lemma HasRootGradient.exists_sq_le (hds : HasRootGradient N ρ ds) {a : R3 → ℝ}
    (ha : MemLp a ∞ volume) (ham : AEStronglyMeasurable a volume) (hc : HasCompactSupport a) :
    ∃ C, ∀ᵐ x, a x ^ 2 ≤ C * ρ x := by
  obtain ⟨D, hD⟩ := hc.isCompact.exists_bound_of_continuousOn
    (hds.continuous.inv₀ fun x => (hds.pos x).ne').continuousOn
  have h1 := ae_le_eLpNormEssSup (f := a) (μ := (volume : Measure R3))
  refine ⟨(eLpNorm a ∞ volume).toReal ^ 2 * |D|, ?_⟩
  filter_upwards [h1] with x hx
  have h2 : |a x| ≤ (eLpNorm a ∞ volume).toReal := by
    rw [← eLpNorm_exponent_top ham] at hx
    simpa using ENNReal.toReal_mono ha.ne hx
  by_cases hxK : x ∈ tsupport a
  · have h3 := (hD x hxK).trans (le_abs_self D)
    rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.2 (hds.pos x).le),
      inv_le_iff_one_le_mul₀ (hds.pos x)] at h3
    rw [← sq_abs, mul_assoc]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (le_mul_of_one_le_right (sq_nonneg _) h3)
  · rw [image_eq_zero_of_notMem_tsupport hxK, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hds.pos x).le

/-- The potential `(¼ Δρ - τ + e) / ρ`. -/
@[expose] noncomputable def orbitalPotential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ l : R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ) (v : ℕ → H)
    (U : R3 → H) (G : Fin 3 → R3 → H) (x : R3) : ℝ :=
  (l x / 4 - kineticDensity G x + energyDensity ρ F ε μ v U x) / ρ x

namespace SolvesFormEquations

variable {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {T : ℝ}
  {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
  {U : R3 → H} {G : Fin 3 → R3 → H} {u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}

/-- **The tangent functional is given by the potential** on variations with compact support. -/
theorem functional_eq_potential (hds : HasRootGradient N ρ ds)
    (h : SolvesFormEquations ρ ℓ γ g T F ε μ) (hU : IsOrbitalFactor γ g ρ T v U G) (h1N : 1 ≤ N)
    (hl : IsWeakLaplacian ρ l) (hl2 : ∀ K, IsCompact K → MemLp (K.indicator l) 2 volume)
    (hu : IsRelativeVariation ρ u du) (hc : HasCompactSupport u) :
    ℓ u = -∫ x, orbitalPotential ρ l F ε μ v U G x * (ρ x * u x) := by
  have hu1 := hu.hasH1Gradient hds.continuous hds.pos hc
  have i1 : Integrable fun x => u x * (kineticDensity G x - energyDensity ρ F ε μ v U x) :=
    ((integrable_kineticDensity hU).sub (integrable_energyDensity hds hU)).bdd_mul
      hu.locallyIntegrable_self.aestronglyMeasurable hu.abs_le
  have i2 : ∀ a, Integrable fun x => du a x * ⟪G a x, U x⟫_ℝ := fun a =>
    (integrable_inner_of_memLp (hU.factor.gradient.memLp_gradient a)
      ((memLp_smul_factor hU hu).2 a).2).congr (ae_of_all _ fun _ => real_inner_smul_right _ _ _)
  have i3 : Integrable fun x => u x * l x := by
    refine (hu1.memLp.integrable_mul (hl2 _ hc.isCompact)).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport u
    · simp only [Pi.mul_apply, Set.indicator_of_mem hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have i4 : Integrable fun x => 1 / 2 * -(1 / 2 * (u x * l x)) :=
    (i3.const_mul _).neg.const_mul _
  have h1 := hl.integral_gradient_eq hds.continuous hl2 hU.factor.gradient hU.factor.density hu1 hc
  rw [h.functional_eq hds hU h1N hu,
    integral_add i1 ((integrable_finsetSum _ fun a _ => i2 a).const_mul _), integral_const_mul,
    integral_finsetSum _ fun a _ => i2 a, h1, ← integral_neg, ← integral_const_mul,
    ← integral_neg, ← integral_const_mul, ← integral_add i1 i4]
  congr 1
  ext x
  have h2 : orbitalPotential ρ l F ε μ v U G x * (ρ x * u x) =
      (l x / 4 - kineticDensity G x + energyDensity ρ F ε μ v U x) * u x := by
    rw [orbitalPotential, ← mul_assoc, div_mul_cancel₀ _ (hds.pos x).ne']
  rw [h2]
  ring

/-- **The orbital equations in the potential.** -/
theorem solvesOrbitalEquations (hds : HasRootGradient N ρ ds)
    (h : SolvesFormEquations ρ ℓ γ g T F ε μ) (hU : IsOrbitalFactor γ g ρ T v U G) (h1N : 1 ≤ N)
    (hl : IsWeakLaplacian ρ l) {mol : Molecule}
    (hb : IsLocallyBounded fun x => l x + 4 * mol.potential x * ρ x) :
    SolvesOrbitalEquations ρ (orbitalPotential ρ l F ε μ v U G) γ g F ε μ := by
  have hl2 := fun K (hK : IsCompact K) => hl.memLp_indicator hds.continuous hb hK
  have hinv : Continuous fun x => (ρ x)⁻¹ := hds.continuous.inv₀ fun x => (hds.pos x).ne'
  -- the functional on products
  have key : ∀ {a b : R3 → ℝ} {ga gb : Fin 3 → R3 → ℝ} {C C' : ℝ}, HasH1Gradient a ga →
      HasH1Gradient b gb → (∀ᵐ x, a x ^ 2 ≤ C * ρ x) → (∀ᵐ x, b x ^ 2 ≤ C' * ρ x) →
      HasCompactSupport a → ℓ (fun x => a x * b x / ρ x) =
        -∫ x, orbitalPotential ρ l F ε μ v U G x * (a x * b x) := fun ha hb' hC hC' hc => by
    obtain ⟨gu, hgu⟩ := hds.exists_variation ha hb' hC hC'
    rw [h.functional_eq_potential hds hU h1N hl hl2 hgu (by
      simp only [div_eq_mul_inv, mul_assoc]
      exact hc.mul_right)]
    simp only [mul_div_cancel₀ _ (hds.pos _).ne']
  refine ⟨h.density, h.gradient, ?_, h.mem_iff, h.energy_le, ?_, fun K hK => ?_, ⟨l, hl, ?_⟩,
    fun i hi a ga ha hc hga => ?_, fun a ga ha hc hga => ?_⟩
  · simpa only [Real.norm_eq_abs, sq_abs] using h.kinetic.summable
  · have h1 : LocallyIntegrable (fun x => l x / 4 - kineticDensity G x +
        energyDensity ρ F ε μ v U x) volume := by
      refine LocallyIntegrable.add (LocallyIntegrable.sub ?_
        (integrable_kineticDensity hU).locallyIntegrable)
        (integrable_energyDensity hds hU).locallyIntegrable
      convert hl.locallyIntegrable.smul (4 : ℝ)⁻¹ using 1
      ext x
      exact div_eq_inv_mul _ _
    exact locallyIntegrable_iff.2 fun K hK =>
      (h1.integrableOn_isCompact hK).mul_continuousOn hinv.continuousOn hK
  · -- the Laplacian is bounded above because the attraction of the nuclei is positive
    obtain ⟨C, hC⟩ := hb K hK
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hinv.continuousOn
    refine ⟨|C| / 4 * D + μ, ?_⟩
    filter_upwards [hC] with x hx hxK
    have h1 := (le_abs_self _).trans ((hx hxK).trans (le_abs_self C))
    have h2 : 0 ≤ mol.potential x := Finset.sum_nonneg fun a _ =>
      div_nonneg (mol.charge_pos a).le dist_nonneg
    have h3 : 0 ≤ kineticDensity G x :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have h4 : energyDensity ρ F ε μ v U x ≤ μ * ρ x :=
      add_le_of_nonpos_right (Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (h.energy_le i (h.ne_zero hi)).1) (sq_nonneg _))
    have h5 := hD x hxK
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hds.pos x).le)] at h5
    have h6 : l x / 4 - kineticDensity G x + energyDensity ρ F ε μ v U x ≤
        |C| / 4 + μ * ρ x := by
      nlinarith [mul_nonneg h2 (hds.pos x).le]
    calc orbitalPotential ρ l F ε μ v U G x ≤ (|C| / 4 + μ * ρ x) / ρ x :=
          div_le_div_of_nonneg_right h6 (hds.pos x).le
      _ = |C| / 4 * (ρ x)⁻¹ + μ := by
          rw [add_div, mul_div_cancel_right₀ _ (hds.pos x).ne', div_eq_mul_inv (|C| / 4)]
      _ ≤ |C| / 4 * D + μ := by
          have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ |C| / 4)
          linarith
  · filter_upwards [hU.coordinates, h.density, ae_all_iff.2 hU.isSeries_gradient] with x h1 h2 h3
    have hn := fun i => Real.sq_sqrt (γ.occupation_nonneg i)
    refine ⟨kineticDensity G x, energyDensity ρ F ε μ v U x, ?_, ?_, ?_⟩
    · refine ((hasSum_sum fun a (_ : a ∈ Finset.univ) => h3 a).mul_left (1 / 2)).congr_fun
        fun i => ?_
      simp only [(h1 i).2, mul_pow, hn, ← Finset.mul_sum]
      ring
    · convert h.hasSum_energy (p := fun i => γ.orbital i x ^ 2) (S := ρ x)
        (by simpa only [Real.norm_eq_abs, sq_abs] using h2) using 1
      simp only [energyDensity, (h1 _).1, mul_pow, hn]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact div_mul_cancel₀ _ (hds.pos x).ne'
  · obtain ⟨C, hC⟩ := hds.exists_sq_le ha hga.memLp.aestronglyMeasurable hc
    rw [← h.equation i hi a ga C hga hC,
      key hga (h.gradient i hi) hC (h.density.orbital_sq_le hi) hc, sub_neg_eq_add]
  · obtain ⟨C, hC⟩ := hds.exists_sq_le ha hga.memLp.aestronglyMeasurable hc
    have h1 := h.lower_bound a ga C hga hC
    rw [key hga hga hC hC hc, sub_neg_eq_add] at h1
    simpa only [← sq] using h1

end SolvesFormEquations

/-- **The potential.** -/
theorem orbitalEquationsExist (hB1 : TangentFunctional) (hB2 : FiniteRankVariations) :
    OrbitalEquationsExist := by
  intro mol N ρ h1N hρ h0
  obtain ⟨ds, hds⟩ := hρ.exists_hasRootGradient h0
  obtain ⟨l, hl, hb⟩ := hρ.laplacian
  obtain ⟨ℓ, γ, g, T, F, ε, μ, h⟩ := exists_formEquations hB1 hB2 h1N hds
  obtain ⟨v, U, G, hU⟩ := h.exists_orbitalFactor
  exact ⟨_, γ, g, F, ε, μ, h.solvesOrbitalEquations hds hU h1N hl hb⟩

end MolecularGround
