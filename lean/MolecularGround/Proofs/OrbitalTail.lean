module

public import MolecularGround.Analysis.Modulus
public import MolecularGround.Analysis.OrbitalSeries
public import MolecularGround.Proofs.FiniteRankVariations
public import MolecularGround.Proofs.OrbitalEnergySum

/-!
# The tail of the occupied orbitals leaves no rest

Let `U` be a factor of the minimizer `γ` with the gradient `G`, so that the coordinates of `U` are
the orbitals times the roots of their occupations. For a variation `θ` the orbital equations, tested
with `θ² φᵢ`, give `ℓ(θ² ∑_{i ∈ S} nᵢ φᵢ² / ρ)` for finite `S`. The rest of `ℓ(θ²)` is
`ℓ(ψ² / ρ)`, where `ψ` is `θ` times the length of the tail of `U`. The lower bound of the form
estimates it from above by the kinetic energy of `ψ`, which tends to zero. This gives an upper bound
for `ℓ(θ²)` (`SolvesFormEquations.functional_sq_le`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

variable {N : ℕ} {ρ : R3 → ℝ} {ds : Fin 3 → R3 → ℝ}

/-- The Cauchy–Schwarz inequality for real functions. -/
lemma sq_integral_mul_le {f g : R3 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := by
  have h1 := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_eq_integral_of_ae hf.coeFn_toLp hg.coeFn_toLp,
    inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp,
    inner_eq_integral_of_ae hg.coeFn_toLp hg.coeFn_toLp] at h1
  simpa only [Real.inner_apply, sq] using h1

/-- The product with a variation keeps the bound by a multiple of `√ρ`. -/
lemma IsRelativeVariation.sq_mul_le {θ a : R3 → ℝ} {dθ : Fin 3 → R3 → ℝ}
    (hθ : IsRelativeVariation ρ θ dθ) {C : ℝ} (ha : ∀ᵐ x, a x ^ 2 ≤ C * ρ x) :
    ∀ᵐ x, (θ x * a x) ^ 2 ≤ (eLpNorm θ ∞ volume).toReal ^ 2 * C * ρ x := by
  filter_upwards [ha, hθ.abs_le] with x hx hx'
  rw [mul_pow, mul_assoc]
  exact mul_le_mul (sq_le_sq' (_root_.abs_le.1 hx').1 (_root_.abs_le.1 hx').2) hx (sq_nonneg _)
    (sq_nonneg _)

/-- A factor `U` of `γ` with the gradient `G`, whose coordinates for the vectors `v i` are the
orbitals and their gradients, times the roots of the occupations. -/
structure IsOrbitalFactor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ : DensityMatrix ℝ N) (g : ℕ → Fin 3 → R3 → ℝ) (ρ : R3 → ℝ) (T : ℝ) (v : ℕ → H)
    (U : R3 → H) (G : Fin 3 → R3 → H) : Prop where
  factor : IsFactor U G ρ T
  orthonormal : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ γ.occupation i ≠ 0 then 1 else 0
  coordinates : ∀ᵐ x, ∀ i, ⟪v i, U x⟫_ℝ = √(γ.occupation i) * γ.orbital i x ∧
    ∀ a, ⟪v i, G a x⟫_ℝ = √(γ.occupation i) * g i a x
  isSeries : IsSeries v U
  isSeries_gradient : ∀ a, IsSeries v (G a)

/-- The orbitals as the coordinates of one function with values in a Hilbert space. -/
lemma DensityMatrix.HasDensity.exists_orbitalFactor {γ : DensityMatrix ℝ N}
    {g : ℕ → Fin 3 → R3 → ℝ} {T : ℝ} (h : γ.HasDensity ρ)
    (hg : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i))
    (hT : HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T) :
    ∃ (v : ℕ → Lp ℝ 2 (volume : Measure R3)) (U : R3 → Lp ℝ 2 (volume : Measure R3))
      (G : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)), IsOrbitalFactor γ g ρ T v U G := by
  classical
  obtain ⟨v, U, G, hf, hv, hc, -, -⟩ :=
    γ.exists_factor_of_gradient h hg hT
  have hn := fun i => Real.sq_sqrt (γ.occupation_nonneg i)
  refine ⟨v, U, G, hf, hv, hc, ?_, fun a => hf.isSeries_gradient
    (P := fun i => γ.occupation i ≠ 0) hv ?_ a⟩
  · filter_upwards [hc, h, hf.density] with x h1 h2 h3
    simpa only [(h1 _).1, h3, mul_pow, hn, Real.norm_eq_abs, sq_abs] using h2
  · refine hT.congr_fun fun i => ?_
    rw [mul_left_comm, ← integral_const_mul (γ.occupation i)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hc] with x h1
    simp only [(h1 i).2, mul_pow, hn, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

namespace SolvesFormEquations

variable {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {T : ℝ}
  {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ}

lemma exists_orbitalFactor (h : SolvesFormEquations ρ ℓ γ g T F ε μ) :
    ∃ (v : ℕ → Lp ℝ 2 (volume : Measure R3)) (U : R3 → Lp ℝ 2 (volume : Measure R3))
      (G : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)), IsOrbitalFactor γ g ρ T v U G :=
  h.density.exists_orbitalFactor h.gradient h.kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H}
  {U : R3 → H} {G : Fin 3 → R3 → H} {θ : R3 → ℝ} {dθ : Fin 3 → R3 → ℝ}

omit [CompleteSpace H] in
/-- The functions `θ U`, `θ G` and `(∇θ) U` are in `L²`. -/
lemma memLp_smul_factor (hU : IsOrbitalFactor γ g ρ T v U G)
    (hθ : IsRelativeVariation ρ θ dθ) :
    MemLp (fun x => θ x • U x) 2 volume ∧ ∀ a, MemLp (fun x => θ x • G a x) 2 volume ∧
      MemLp (fun x => dθ a x • U x) 2 volume := by
  have hm := hθ.locallyIntegrable_self.aestronglyMeasurable
  have hb : ∀ {Y : R3 → H}, MemLp Y 2 volume → MemLp (fun x => θ x • Y x) 2 volume := fun hY =>
    hY.of_le_mul (hm.smul hY.aestronglyMeasurable) (hθ.abs_le.mono fun x hx => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine ⟨hb hU.factor.gradient.memLp, fun a => ⟨hb (hU.factor.gradient.memLp_gradient a), ?_⟩⟩
  have hm' : AEStronglyMeasurable (fun x => dθ a x • U x) volume :=
    (hθ.locallyIntegrable a).aestronglyMeasurable.smul
      hU.factor.gradient.memLp.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm').2 ((hθ.integrable a).congr ?_)
  filter_upwards [hU.factor.density] with x hx
  rw [norm_smul, mul_pow, hx, Real.norm_eq_abs, sq_abs, mul_comm]

omit [CompleteSpace H] in
/-- The equation of one orbital, tested with `θ² φᵢ`. -/
lemma equation_sq (hds : HasRootGradient N ρ ds) (h : SolvesFormEquations ρ ℓ γ g T F ε μ)
    (hU : IsOrbitalFactor γ g ρ T v U G) (hθ : IsRelativeVariation ρ θ dθ) (i : ℕ) :
    ℓ (fun x => γ.occupation i * ((θ x * (θ x * γ.orbital i x)) * γ.orbital i x / ρ x)) =
      ∑ a, (1 / 2 * (∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ) +
        ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ) -
      ε i * ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ := by
  obtain ⟨hV, hY⟩ := memLp_smul_factor hU hθ
  have hv := hU.coordinates
  by_cases h0 : γ.occupation i = 0
  · -- an orbital that is not occupied
    have e1 : ∀ᵐ x, ⟪v i, U x⟫_ℝ = 0 ∧ ∀ a, ⟪v i, G a x⟫_ℝ = 0 := hv.mono fun x hx => by
      simpa only [h0, Real.sqrt_zero, zero_mul] using hx i
    have e2 : ∀ a, ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ = 0 := fun a =>
      integral_eq_zero_of_ae (e1.mono fun x hx => by simp [real_inner_smul_right, hx.2 a])
    have e3 : ∀ a, ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ = 0 := fun a =>
      integral_eq_zero_of_ae (e1.mono fun x hx => by simp [real_inner_smul_right, hx.2 a])
    have e4 : ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ = 0 :=
      integral_eq_zero_of_ae (e1.mono fun x hx => by simp [real_inner_smul_right, hx.1])
    simp only [h0, zero_mul, e2, e3, e4]
    simp only [mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
    exact map_zero ℓ
  -- the test function `θ² φᵢ`
  have hsq := h.density.orbital_sq_le h0
  have h1 := hθ.hasH1Gradient_mul hds.continuous hds.pos (h.gradient i h0) hsq
  have h2 := hθ.hasH1Gradient_mul hds.continuous hds.pos h1 (hθ.sq_mul_le hsq)
  have h3 := h.equation i h0 _ _ _ h2 (hθ.sq_mul_le (hθ.sq_mul_le hsq))
  have hn : √(γ.occupation i) * √(γ.occupation i) = γ.occupation i :=
    Real.mul_self_sqrt (γ.occupation_nonneg i)
  have i1 : ∀ a, Integrable fun x => ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ := fun a =>
    ((hY a).1.const_inner (v i)).integrable_mul ((hY a).1.const_inner (v i))
  have i2 : ∀ a, Integrable fun x => ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ := fun a =>
    ((hY a).1.const_inner (v i)).integrable_mul ((hY a).2.const_inner (v i))
  have h4 : ∑ a, (1 / 2 * (∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ) +
      ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ) = γ.occupation i * (1 / 2 *
        ∫ x, ∑ a, (θ x * (θ x * g i a x + dθ a x * γ.orbital i x) +
          dθ a x * (θ x * γ.orbital i x)) * g i a x) := by
    have i3 : ∀ a, Integrable fun x => 1 / 2 * (⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ) +
        ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ := fun a => ((i1 a).const_mul _).add (i2 a)
    simp only [← integral_const_mul]
    rw [Finset.sum_congr rfl fun a _ => (integral_add ((i1 a).const_mul _) (i2 a)).symm,
      ← integral_finsetSum _ fun a _ => i3 a]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    simp only [real_inner_smul_right, (hx i).1, (hx i).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination (1 / 2 * θ x ^ 2 * g i a x ^ 2 +
      θ x * g i a x * dθ a x * γ.orbital i x) * hn
  have h5 : ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ =
      γ.occupation i * ∫ x, θ x * (θ x * γ.orbital i x) * γ.orbital i x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    simp only [real_inner_smul_right, (hx i).1]
    linear_combination (θ x ^ 2 * γ.orbital i x ^ 2) * hn
  have h6 : (fun x => γ.occupation i * (θ x * (θ x * γ.orbital i x) * γ.orbital i x / ρ x)) =
      γ.occupation i • fun x => θ x * (θ x * γ.orbital i x) * γ.orbital i x / ρ x := rfl
  rw [h4, h5, h6, map_smul, smul_eq_mul]
  linear_combination -γ.occupation i * h3

/-- **The tail leaves no rest.** An upper bound for `ℓ(θ²)`. -/
theorem functional_sq_le (hds : HasRootGradient N ρ ds) (h : SolvesFormEquations ρ ℓ γ g T F ε μ)
    (hU : IsOrbitalFactor γ g ρ T v U G) (hθ : IsRelativeVariation ρ θ dθ) :
    ℓ (fun x => θ x * θ x) ≤
      ∑ a, (1 / 2 * (∫ x, ⟪θ x • G a x, θ x • G a x⟫_ℝ) + ∫ x, ⟪θ x • G a x, dθ a x • U x⟫_ℝ) -
      (μ * (∫ x, ⟪θ x • U x, θ x • U x⟫_ℝ) +
        ∑ i ∈ F, (ε i - μ) * ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) := by
  obtain ⟨hV, hY⟩ := memLp_smul_factor hU hθ
  have hv := hU.orthonormal
  have sV : IsSeries v fun x => θ x • U x := hU.isSeries.smul θ
  have sG : ∀ a, IsSeries v fun x => θ x • G a x := fun a => (hU.isSeries_gradient a).smul θ
  have sD : ∀ a, IsSeries v fun x => dθ a x • U x := fun a => hU.isSeries.smul (dθ a)
  have l1 := fun a => hasSum_integral_inner (P := fun i => γ.occupation i ≠ 0) hv (hY a).1 (hY a).1
    (sG a) (sG a)
  have l2 := fun a => hasSum_integral_inner (P := fun i => γ.occupation i ≠ 0) hv (hY a).1 (hY a).2
    (sG a) (sD a)
  have l3 := hasSum_integral_inner (P := fun i => γ.occupation i ≠ 0) hv hV hV sV sV
  have r1 := fun a => tendsto_integral_tailMap (P := fun i => γ.occupation i ≠ 0) hv (hY a).1 (sG a)
  have r2 := fun a => tendsto_integral_tailMap (P := fun i => γ.occupation i ≠ 0) hv (hY a).2 (sD a)
  have r3 := tendsto_integral_tailMap (P := fun i => γ.occupation i ≠ 0) hv hV sV
  -- the sum of the equations of all orbitals
  have l4 := (l3.mul_left μ).add (hasSum_sum_of_ne_finset_zero (s := F)
    (f := fun i => (ε i - μ) * ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) fun i hi => by
      by_cases h0 : γ.occupation i = 0
      · rw [integral_eq_zero_of_ae (hU.coordinates.mono fun x hx => by
          simp [real_inner_smul_right, (hx i).1, h0]), mul_zero]
      · rw [(h.energy_le i h0).2 hi, sub_self, zero_mul])
  have l5 := (hasSum_sum fun a (_ : a ∈ Finset.univ) => ((l1 a).mul_left (1 / 2)).add (l2 a)).sub l4
  set c : ℝ := |μ| + ∑ i ∈ F, (μ - ε i) with hc
  have l6 := Tendsto.add l5 ((tendsto_finsetSum Finset.univ fun a _ => (r1 a).add (r2 a)).add
    (r3.const_mul c))
  simp only [add_zero, Finset.sum_const_zero, mul_zero] at l6
  refine ge_of_tendsto' l6 fun S => ?_
  -- the function `ψ`, which is `θ` times the length of the tail
  have ht := (hU.factor.gradient.clm (tailMap v S)).norm
  have htρ : ∀ᵐ x, ‖tailMap v S (U x)‖ ^ 2 ≤ 1 * ρ x := hU.factor.density.mono fun x hx => by
    rw [one_mul, ← hx]
    exact norm_tailMap_le (P := fun i => γ.occupation i ≠ 0) hv S (U x)
  have hψ := hθ.hasH1Gradient_mul hds.continuous hds.pos ht htρ
  have hlow := h.lower_bound _ _ _ hψ (hθ.sq_mul_le htρ)
  set ψ : R3 → ℝ := fun x => θ x * ‖tailMap v S (U x)‖ with hψd
  have hψV : ∫ x, ψ x ^ 2 = ∫ x, ‖tailMap v S (θ x • U x)‖ ^ 2 := by
    simp only [hψd, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- its kinetic energy
  have i1 : ∀ {Y : R3 → H}, MemLp Y 2 volume → Integrable fun x => ‖tailMap v S (Y x)‖ ^ 2 :=
    fun hY => ((tailMap v S).comp_memLp' hY).integrable_norm_pow two_ne_zero
  have hkin : 1 / 2 * (∫ x, ∑ a, (θ x * (‖tailMap v S (U x)‖⁻¹ *
      ⟪tailMap v S (U x), tailMap v S (G a x)⟫_ℝ) + dθ a x * ‖tailMap v S (U x)‖) *
        (θ x * (‖tailMap v S (U x)‖⁻¹ * ⟪tailMap v S (U x), tailMap v S (G a x)⟫_ℝ) +
          dθ a x * ‖tailMap v S (U x)‖)) ≤
      ∑ a, ((∫ x, ‖tailMap v S (θ x • G a x)‖ ^ 2) + ∫ x, ‖tailMap v S (dθ a x • U x)‖ ^ 2) := by
    have i2 : ∀ a, Integrable fun x => ‖tailMap v S (θ x • G a x)‖ ^ 2 +
      ‖tailMap v S (dθ a x • U x)‖ ^ 2 := fun a => (i1 (hY a).1).add (i1 (hY a).2)
    rw [Finset.sum_congr rfl fun a _ => (integral_add (i1 (hY a).1) (i1 (hY a).2)).symm,
      ← integral_finsetSum _ fun a _ => i2 a, ← integral_const_mul]
    refine integral_mono ((integrable_finsetSum _ fun a _ => (hψ.memLp_gradient a).integrable_mul
      (hψ.memLp_gradient a)).const_mul _) (integrable_finsetSum _ fun a _ => i2 a) fun x => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    set t := ‖tailMap v S (U x)‖
    set z := t⁻¹ * ⟪tailMap v S (U x), tailMap v S (G a x)⟫_ℝ with hz
    have h1 : z ^ 2 ≤ ‖tailMap v S (G a x)‖ ^ 2 := by
      refine sq_le_sq.2 ?_
      rw [abs_norm, hz, abs_mul, abs_inv, abs_norm]
      exact inv_mul_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _)
    rw [map_smul, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (θ x)), sq_nonneg (θ x * z - dθ a x * t)]
  -- the lower bound of the form
  have hform : -(c * ∫ x, ψ x ^ 2) ≤
      μ * (∫ x, ψ x ^ 2) + ∑ i ∈ F, (ε i - μ) * (∫ x, ψ x * γ.orbital i x) ^ 2 := by
    have h1 : 0 ≤ ∫ x, ψ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h2 : ∀ i ∈ F, -((μ - ε i) * ∫ x, ψ x ^ 2) ≤
        (ε i - μ) * (∫ x, ψ x * γ.orbital i x) ^ 2 := fun i hi => by
      have h3 := sq_integral_mul_le hψ.memLp (γ.memLp i (h.ne_zero hi))
      have h4 : ∫ x, γ.orbital i x ^ 2 = 1 := by
        simpa only [Real.inner_apply, ite_true, ← sq] using
          γ.orthonormal i i (h.ne_zero hi) (h.ne_zero hi)
      rw [h4, mul_one] at h3
      nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 (h.energy_le i (h.ne_zero hi)).1)]
    have h5 := Finset.sum_le_sum h2
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h5
    rw [hc, add_mul]
    nlinarith [neg_abs_le μ]
  -- the decomposition of `θ²`
  have hdec : (fun x => θ x * θ x) =ᵐ[volume] ∑ i ∈ S, (fun x => γ.occupation i *
      ((θ x * (θ x * γ.orbital i x)) * γ.orbital i x / ρ x)) + fun x => ψ x * ψ x / ρ x := by
    filter_upwards [hU.factor.density, hU.coordinates] with x h1 h2
    have h3 := norm_sq_tailMap (P := fun i => γ.occupation i ≠ 0) hv S (U x)
    simp only [h1, (h2 _).1, mul_pow, Real.sq_sqrt (γ.occupation_nonneg _)] at h3
    have h4 : ψ x * ψ x = θ x * θ x * (ρ x - ∑ i ∈ S, γ.occupation i * γ.orbital i x ^ 2) := by
      rw [← h3]
      ring
    have h5 := (hds.pos x).ne'
    rw [Pi.add_apply, Finset.sum_apply, h4, eq_comm, ← mul_right_inj' h5, mul_add,
      mul_div_cancel₀ _ h5, Finset.mul_sum, mul_sub, Finset.mul_sum, add_sub_left_comm,
      ← Finset.sum_sub_distrib, Finset.sum_eq_zero, add_zero]
    · ring
    · intro i _
      field_simp
      ring
  rw [map_congr_ae h.bounded hdec, map_add, map_sum,
    Finset.sum_congr rfl fun i _ => h.equation_sq hds hU hθ i, ← hψV]
  have h7 : ∑ i ∈ S, (∑ a, (1 / 2 * (∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ) +
        ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ) -
      ε i * ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) =
    ∑ i ∈ S, (∑ a, (1 / 2 * (∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, θ x • G a x⟫_ℝ) +
        ∫ x, ⟪v i, θ x • G a x⟫_ℝ * ⟪v i, dθ a x • U x⟫_ℝ) -
      (μ * (∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ) +
        (ε i - μ) * ∫ x, ⟪v i, θ x • U x⟫_ℝ * ⟪v i, θ x • U x⟫_ℝ)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h7]
  refine add_le_add_right ?_ _
  linarith

end SolvesFormEquations

end MolecularGround
