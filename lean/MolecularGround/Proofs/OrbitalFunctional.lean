module

public import MolecularGround.Analysis.Hardy
public import MolecularGround.Proofs.OrbitalTail

/-!
# The tangent functional as an integral

The upper bound for `ℓ(θ²)` holds for `θ = 1 + t u` with every real `t`. At `t = 0` its left side
is zero and its right side is at most zero, so the terms of first order in `t` are equal. This gives
`ℓ(u) = ∫ u (τ - e) + ½ ∫ ∇u·⟪∇U, U⟫`, where `τ = ½ |∇U|²` is the density of the kinetic energy and
`e = ∑ nᵢ εᵢ φᵢ²` (`SolvesFormEquations.functional_eq`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

public section

namespace MolecularGround

variable {N : ℕ} {ρ : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}

section Densities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The density of the energies of the orbitals, as a finite sum. -/
@[expose] noncomputable def energyDensity (ρ : R3 → ℝ) (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ)
    (v : ℕ → H) (U : R3 → H) (x : R3) : ℝ :=
  μ * ρ x + ∑ i ∈ F, (ε i - μ) * ⟪v i, U x⟫_ℝ ^ 2

/-- The density of the kinetic energy. -/
@[expose] noncomputable def kineticDensity (G : Fin 3 → R3 → H) (x : R3) : ℝ :=
  1 / 2 * ∑ a, ‖G a x‖ ^ 2

end Densities

namespace SolvesFormEquations

variable {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {T : ℝ}
  {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
  {U : R3 → H} {G : Fin 3 → R3 → H} {θ u : R3 → ℝ} {dθ du : Fin 3 → R3 → ℝ}

omit [CompleteSpace H] in
lemma integrable_energyDensity (hds : HasRootGradient N ρ ds)
    (hU : IsOrbitalFactor γ g ρ T v U G) : Integrable (energyDensity ρ F ε μ v U) :=
  (hds.integrable.const_mul μ).add (integrable_finsetSum _ fun i _ =>
    (hU.factor.gradient.memLp.const_inner (v i)).integrable_sq.const_mul _)

omit [CompleteSpace H] in
lemma integrable_kineticDensity (hU : IsOrbitalFactor γ g ρ T v U G) :
    Integrable (kineticDensity G) :=
  (integrable_finsetSum _ fun a _ =>
    (hU.factor.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero).const_mul _

omit [CompleteSpace H] in
/-- The kinetic energy is at most the sum of the orbital energies, as an integral. -/
lemma integral_density_nonpos (hds : HasRootGradient N ρ ds)
    (h : SolvesFormEquations ρ ℓ γ g T F ε μ) (hU : IsOrbitalFactor γ g ρ T v U G) (h1N : 1 ≤ N) :
    ∫ x, (kineticDensity G x - energyDensity ρ F ε μ v U x) ≤ 0 := by
  have h1 : ∫ x, energyDensity ρ F ε μ v U x = μ * N + ∑ i ∈ F, γ.occupation i * (ε i - μ) := by
    have i1 : ∀ i, Integrable fun x => (ε i - μ) * ⟪v i, U x⟫_ℝ ^ 2 := fun i =>
      (hU.factor.gradient.memLp.const_inner (v i)).integrable_sq.const_mul _
    simp only [energyDensity]
    rw [integral_add (hds.integrable.const_mul μ) (integrable_finsetSum _ fun i _ => i1 i),
      integral_const_mul, hds.integral, integral_finsetSum _ fun i _ => i1 i]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : ∫ x, ⟪v i, U x⟫_ℝ ^ 2 = γ.occupation i := by
      have h3 := γ.orthonormal i i (h.ne_zero hi) (h.ne_zero hi)
      simp only [Real.inner_apply, ite_true, ← sq] at h3
      rw [← mul_one (γ.occupation i), ← h3, ← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).1, mul_pow, Real.sq_sqrt (γ.occupation_nonneg i)]
    rw [integral_const_mul, h2, mul_comm]
  have h2 : ∫ x, kineticDensity G x ≤ T := by
    simp only [kineticDensity]
    rw [integral_const_mul, integral_finsetSum _ fun a _ =>
      (hU.factor.gradient.memLp_gradient a).integrable_norm_pow two_ne_zero]
    exact hU.factor.kinetic
  rw [integral_sub (integrable_kineticDensity hU) (integrable_energyDensity hds hU), h1]
  linarith [h.kinetic_le hds h1N]

omit [CompleteSpace H] in
lemma integrable_gradient_mul (hU : IsOrbitalFactor γ g ρ T v U G)
    (hθ : IsRelativeVariation ρ θ dθ) : Integrable fun x => ∑ a, dθ a x * ⟪G a x, U x⟫_ℝ :=
  integrable_finsetSum _ fun a _ => (integrable_inner_of_memLp
    (hU.factor.gradient.memLp_gradient a) ((memLp_smul_factor hU hθ).2 a).2).congr
      (ae_of_all _ fun _ => real_inner_smul_right _ _ _)

/-- The upper bound for `ℓ(θ²)` as one integral. -/
lemma functional_sq_le_integral (hds : HasRootGradient N ρ ds)
    (h : SolvesFormEquations ρ ℓ γ g T F ε μ) (hU : IsOrbitalFactor γ g ρ T v U G)
    (hθ : IsRelativeVariation ρ θ dθ) :
    ℓ (fun x => θ x * θ x) ≤ ∫ x, (θ x ^ 2 * (kineticDensity G x - energyDensity ρ F ε μ v U x) +
      θ x * ∑ a, dθ a x * ⟪G a x, U x⟫_ℝ) := by
  obtain ⟨hV, hY⟩ := memLp_smul_factor hU hθ
  refine (h.functional_sq_le hds hU hθ).trans_eq ?_
  have i1 : ∀ a, Integrable fun x => 1 / 2 * ⟪θ x • G a x, θ x • G a x⟫_ℝ := fun a =>
    (integrable_inner_of_memLp (hY a).1 (hY a).1).const_mul _
  have i2 : ∀ a, Integrable fun x => ⟪θ x • G a x, dθ a x • U x⟫_ℝ := fun a =>
    integrable_inner_of_memLp (hY a).1 (hY a).2
  have i3 : ∀ a, Integrable fun x => 1 / 2 * ⟪θ x • G a x, θ x • G a x⟫_ℝ +
    ⟪θ x • G a x, dθ a x • U x⟫_ℝ := fun a => (i1 a).add (i2 a)
  have i4 : Integrable fun x => μ * ⟪θ x • U x, θ x • U x⟫_ℝ :=
    (integrable_inner_of_memLp hV hV).const_mul _
  have i5 : ∀ i, Integrable fun x => (ε i - μ) * (⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) :=
    fun i => ((hV.const_inner (v i)).integrable_mul (hV.const_inner (v i))).const_mul _
  have i6 := integrable_finsetSum F fun i _ => i5 i
  have i7 : Integrable fun x => μ * ⟪θ x • U x, θ x • U x⟫_ℝ +
    ∑ i ∈ F, (ε i - μ) * (⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) := i4.add i6
  simp only [← integral_const_mul]
  rw [Finset.sum_congr rfl fun a _ => (integral_add (i1 a) (i2 a)).symm,
    ← integral_finsetSum _ fun a _ => i3 a, ← integral_finsetSum _ fun i _ => i5 i,
    ← integral_add i4 i6, ← integral_sub (integrable_finsetSum _ fun a _ => i3 a) i7]
  refine integral_congr_ae ?_
  filter_upwards [hU.factor.density] with x hx
  have e0 : ∀ w : H, ⟪θ x • w, θ x • w⟫_ℝ = θ x ^ 2 * ‖w‖ ^ 2 := fun w => by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  simp only [kineticDensity, energyDensity, e0, real_inner_smul_left, real_inner_smul_right, hx,
    Finset.sum_add_distrib, mul_sub, mul_add, Finset.mul_sum]
  have e1 : ∀ a, 1 / 2 * (θ x ^ 2 * ‖G a x‖ ^ 2) = θ x ^ 2 * (1 / 2 * ‖G a x‖ ^ 2) :=
    fun a => by ring
  have e2 : ∀ a, θ x * (dθ a x * ⟪G a x, U x⟫_ℝ) = dθ a x * (θ x * ⟪G a x, U x⟫_ℝ) :=
    fun a => by ring
  have e3 : ∀ i, (ε i - μ) * (θ x * ⟪v i, U x⟫_ℝ * (θ x * ⟪v i, U x⟫_ℝ)) =
    θ x ^ 2 * ((ε i - μ) * ⟪v i, U x⟫_ℝ ^ 2) := fun i => by ring
  simp only [e1, e2, e3]
  ring

/-- **The tangent functional as an integral.** -/
theorem functional_eq (hds : HasRootGradient N ρ ds) (h : SolvesFormEquations ρ ℓ γ g T F ε μ)
    (hU : IsOrbitalFactor γ g ρ T v U G) (h1N : 1 ≤ N) (hu : IsRelativeVariation ρ u du) :
    ℓ u = ∫ x, (u x * (kineticDensity G x - energyDensity ρ F ε μ v U x) +
      1 / 2 * ∑ a, du a x * ⟪G a x, U x⟫_ℝ) := by
  set K : R3 → ℝ := fun x => kineticDensity G x - energyDensity ρ F ε μ v U x with hK
  set J : R3 → ℝ := fun x => ∑ a, du a x * ⟪G a x, U x⟫_ℝ with hJ
  have iK : Integrable K := (integrable_kineticDensity hU).sub (integrable_energyDensity hds hU)
  have iJ : Integrable J := integrable_gradient_mul hU hu
  have hb : ∀ {f : R3 → ℝ}, Integrable f → Integrable fun x => u x * f x := fun hf =>
    hf.bdd_mul hu.locallyIntegrable_self.aestronglyMeasurable hu.abs_le
  have i1 : Integrable fun x => u x * K x + 1 / 2 * J x := (hb iK).add (iJ.const_mul _)
  have i2 : Integrable fun x => u x * (u x * K x) + u x * J x := (hb (hb iK)).add (hb iJ)
  have i3 : ∀ t : ℝ, Integrable fun x => 2 * t * (u x * K x + 1 / 2 * J x) +
    t ^ 2 * (u x * (u x * K x) + u x * J x) := fun t => (i1.const_mul _).add (i2.const_mul _)
  have h0 : ∫ x, K x ≤ 0 := h.integral_density_nonpos hds hU h1N
  have key : ∀ t : ℝ, 2 * t * ℓ u + t ^ 2 * ℓ (fun x => u x * u x) ≤
      2 * t * (∫ x, (u x * K x + 1 / 2 * J x)) +
        t ^ 2 * ∫ x, (u x * (u x * K x) + u x * J x) := fun t => by
    have h1 := h.functional_sq_le_integral hds hU ((IsRelativeVariation.const ρ 1).add
      (fun x => (hds.pos x).le) (hu.const_mul t) hds.continuous.aestronglyMeasurable)
    have h2 : (fun x => (1 + t * u x) * (1 + t * u x)) =
        (fun _ => 1) + (2 * t) • u + t ^ 2 • fun x => u x * u x := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h3 : ∫ x, ((1 + t * u x) ^ 2 * K x + (1 + t * u x) *
        ∑ a, (0 + t * du a x) * ⟪G a x, U x⟫_ℝ) = (∫ x, K x) +
          (2 * t * (∫ x, (u x * K x + 1 / 2 * J x)) +
            t ^ 2 * ∫ x, (u x * (u x * K x) + u x * J x)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul _) (i2.const_mul _),
        ← integral_add iK (i3 t)]
      congr 1
      ext x
      simp only [hJ, zero_add, mul_assoc, ← Finset.mul_sum]
      ring
    rw [h2, map_add, map_add, map_smul, map_smul, h.map_one, h3] at h1
    simp only [smul_eq_mul] at h1
    linarith
  -- an inequality of first order for both signs
  set A := ℓ u - ∫ x, (u x * K x + 1 / 2 * J x) with hA
  set B := ℓ (fun x => u x * u x) - ∫ x, (u x * (u x * K x) + u x * J x) with hB
  have h4 : ∀ t : ℝ, 2 * t * A + t ^ 2 * B ≤ 0 := fun t => by
    rw [hA, hB]
    linarith [key t]
  have h5 := h4 (A / (|B| + 1))
  have h6 : 0 < |B| + 1 := by positivity
  have h7 : 2 * (A / (|B| + 1)) * A + (A / (|B| + 1)) ^ 2 * B =
      A ^ 2 * (2 * (|B| + 1) + B) / (|B| + 1) ^ 2 := by
    field_simp
  rw [h7, div_le_iff₀ (by positivity), zero_mul] at h5
  have h8 : 0 < 2 * (|B| + 1) + B := by linarith [neg_abs_le B]
  have h9 : A ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_left h5 h8) (sq_nonneg A)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h9)

end SolvesFormEquations

end MolecularGround
