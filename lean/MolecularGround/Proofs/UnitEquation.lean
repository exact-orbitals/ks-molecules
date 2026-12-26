module

public import MolecularGround.Analysis.UnitSolution
public import MolecularGround.Proofs.LowestOrbital
public import MolecularGround.Proofs.OrbitalEquations

/-!
# All orbitals as one unit vector

The orbitals `φᵢ`, times the roots of their occupations, are the coordinates of one function `U`
with values in a Hilbert space, and `|U|² = ρ`. The sum of the orbital equations is the equation
`-½ ΔU + v U = D U`, where `D` has the eigenvalues `εᵢ`
(`SolvesOrbitalEquations.vector_equation`). So the unit vectors `u = U / √ρ` solve an equation
without the potential (`SolvesOrbitalEquations.exists_unitSolution`). One coordinate of `u` has a
positive lower bound on every ball.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

section EnergyMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operator with the eigenvalues `ε i` on the vectors `v i` for `i ∈ F`, and `μ` on their
orthogonal complement. -/
noncomputable def energyMap (F : Finset ℕ) (ε : ℕ → ℝ) (μ : ℝ) (v : ℕ → H) : H →L[ℝ] H :=
  μ • ContinuousLinearMap.id ℝ H + ∑ i ∈ F, (ε i - μ) • (innerSL ℝ (v i)).smulRight (v i)

variable {F : Finset ℕ} {ε : ℕ → ℝ} {μ : ℝ} {v : ℕ → H}

lemma energyMap_apply (y : H) :
    energyMap F ε μ v y = μ • y + ∑ i ∈ F, ((ε i - μ) * ⟪v i, y⟫_ℝ) • v i := by
  simp [energyMap, smul_smul]

lemma inner_energyMap (y z : H) :
    ⟪energyMap F ε μ v y, z⟫_ℝ = μ * ⟪y, z⟫_ℝ + ∑ i ∈ F, (ε i - μ) * (⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ) := by
  simp only [energyMap_apply, inner_add_left, real_inner_smul_left, sum_inner, mul_assoc]

lemma energyMap_symm (y z : H) : ⟪energyMap F ε μ v y, z⟫_ℝ = ⟪y, energyMap F ε μ v z⟫_ℝ := by
  rw [real_inner_comm _ y, inner_energyMap, inner_energyMap, real_inner_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The vectors `v i` are eigenvectors. -/
lemma inner_energyMap_vector {P : ℕ → Prop} [DecidablePred P]
    (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0) {i : ℕ} (hi : P i)
    (h : i ∉ F → ε i = μ) (y : H) : ⟪v i, energyMap F ε μ v y⟫_ℝ = ε i * ⟪v i, y⟫_ℝ := by
  rw [energyMap_apply, inner_add_right, real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right, hv]
  by_cases hF : i ∈ F
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) fun h => (h hF).elim]
    simp [hi]
    ring
  · rw [Finset.sum_eq_zero fun j hj => by simp [show i ≠ j from fun h => hF (h ▸ hj)], h hF,
      add_zero]

end EnergyMap

variable {N : ℕ} {ρ v : R3 → ℝ} {γ : DensityMatrix ℝ N} {g : ℕ → Fin 3 → R3 → ℝ} {F : Finset ℕ}
  {ε : ℕ → ℝ} {μ T : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {e : ℕ → H} {U : R3 → H} {G : Fin 3 → R3 → H}

namespace SolvesOrbitalEquations

/-- **The sum of the orbital equations.** -/
theorem vector_equation (h : SolvesOrbitalEquations ρ v γ g F ε μ) (hρ : Continuous ρ)
    (hU : IsOrbitalFactor γ g ρ T e U G) {w : R3 → H} {dw : Fin 3 → R3 → H}
    (hw : IsLocalH1 Set.univ w dw) (hc : HasCompactSupport w) :
    1 / 2 * (∫ x, ∑ a, ⟪dw a x, G a x⟫_ℝ) + ∫ x, v x * ⟪w x, U x⟫_ℝ =
      ∫ x, ⟪w x, energyMap F ε μ e (U x)⟫_ℝ := by
  set D := energyMap F ε μ e
  have hG := hU.factor.gradient
  have hwH := hw.hasH1Gradient hc
  have hv0 := hU.orthonormal
  have hUb : LocallyMemLp Set.univ U ∞ := fun K _ hK => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine MemLp.of_bound hG.memLp.aestronglyMeasurable.restrict √C
      ((ae_restrict_iff' hK.measurableSet).2 (hU.factor.density.mono fun x hx hxK => ?_))
    exact Real.le_sqrt_of_sq_le (hx.trans_le ((le_abs_self _).trans (hC x hxK)))
  have h2 : ∀ {f g : R3 → H}, MemLp f 2 volume → MemLp g 2 volume →
      Integrable fun x => (1 : ℝ) * (‖f x‖ * ‖g x‖) := fun hf hg => by
    simp only [one_mul]
    exact hf.norm.integrable_mul hg.norm
  -- the three series
  have s1 : ∀ a, HasSum (fun i => ∫ x, ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ) (∫ x, ⟪dw a x, G a x⟫_ℝ) :=
    fun a => by
      simpa only [one_mul] using hasSum_integral_mul_inner hv0 (hU.isSeries_gradient a)
        (k := fun _ => 1) aestronglyMeasurable_const (hG.memLp_gradient a).aestronglyMeasurable
        (hwH.memLp_gradient a).aestronglyMeasurable
        (h2 (hwH.memLp_gradient a) (hG.memLp_gradient a))
  have s2 : HasSum (fun i => ∫ x, v x * (⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ))
      (∫ x, v x * ⟪w x, U x⟫_ℝ) := by
    refine hasSum_integral_mul_inner hv0 hU.isSeries h.locallyIntegrable.aestronglyMeasurable
      hG.memLp.aestronglyMeasurable hwH.memLp.aestronglyMeasurable ?_
    refine ((LocallyMemLp.of_locallyIntegrable h.locallyIntegrable).bilin (r := 1)
      (ContinuousLinearMap.mul ℝ ℝ) (hw.bounded.norm.bilin (r := ∞) (ContinuousLinearMap.mul ℝ ℝ)
        hUb.norm)).integrable_of_eq_zero hc.isCompact (ae_of_all _ fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have s3 : HasSum (fun i => ∫ x, ⟪e i, D (w x)⟫_ℝ * ⟪e i, U x⟫_ℝ) (∫ x, ⟪w x, D (U x)⟫_ℝ) := by
    have := hasSum_integral_mul_inner hv0 hU.isSeries (Z := fun x => D (w x))
      (k := fun _ => 1) aestronglyMeasurable_const hG.memLp.aestronglyMeasurable
      (D.comp_memLp' hwH.memLp).aestronglyMeasurable (h2 (D.comp_memLp' hwH.memLp) hG.memLp)
    simpa only [one_mul, D, energyMap_symm] using this
  have hi : ∀ i a, Integrable fun x => ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ := fun i a =>
    ((hwH.memLp_gradient a).const_inner (e i)).integrable_mul
      ((hG.memLp_gradient a).const_inner (e i))
  rw [integral_finsetSum _ fun a _ => integrable_inner_of_memLp (hwH.memLp_gradient a)
    (hG.memLp_gradient a)]
  refine HasSum.unique (((hasSum_sum fun a (_ : a ∈ Finset.univ) => s1 a).mul_left (1 / 2)).add s2)
    (s3.congr_fun fun i => ?_)
  by_cases h0 : γ.occupation i = 0
  · have : e i = 0 := by
      have := hv0 i i
      rwa [ite_eq_right (by simp [h0]), inner_self_eq_zero] at this
    simp [this]
  · have h3 := h.equation i h0 _ _
      ((hw.clm (innerSL ℝ (e i))).memLp_top (hc.comp_left (map_zero _)))
      (hc.comp_left (map_zero _)) ((hw.clm (innerSL ℝ (e i))).hasH1Gradient
        (hc.comp_left (map_zero _)))
    have h4 := congrArg (√(γ.occupation i) * ·) h3
    simp only [mul_add, innerSL_apply_apply] at h4
    rw [← integral_finsetSum _ fun a _ => hi i a, eq_comm]
    simp only [D, inner_energyMap_vector hv0 h0 (h.energy_le i h0).2]
    have t1 : ∫ x, ∑ a, ⟪e i, dw a x⟫_ℝ * ⟪e i, G a x⟫_ℝ =
        √(γ.occupation i) * ∫ x, ∑ a, ⟪e i, dw a x⟫_ℝ * g i a x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have t2 : ∫ x, v x * (⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ) =
        √(γ.occupation i) * ∫ x, v x * (⟪e i, w x⟫_ℝ * γ.orbital i x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).1]
      ring
    have t3 : ∫ x, ε i * ⟪e i, w x⟫_ℝ * ⟪e i, U x⟫_ℝ =
        √(γ.occupation i) * (ε i * ∫ x, ⟪e i, w x⟫_ℝ * γ.orbital i x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (hU.coordinates.mono fun x hx => ?_)
      simp only [(hx i).1]
      ring
    rw [t1, t2, t3, ← h4]
    ring

omit [CompleteSpace H] in
/-- The formula for the potential in terms of `U`. -/
lemma formula_vector (h : SolvesOrbitalEquations ρ v γ g F ε μ) (hU : IsOrbitalFactor γ g ρ T e U G)
    {l : R3 → ℝ} (hl : IsWeakLaplacian ρ l) : ∀ᵐ x, v x * ρ x = l x / 4 -
      1 / 2 * ∑ a, ‖G a x‖ ^ 2 + ⟪energyMap F ε μ e (U x), U x⟫_ℝ := by
  obtain ⟨l', hl', h1⟩ := h.formula
  have h2 : l' =ᵐ[volume] l := ae_eq_of_integral_contDiff_smul_eq hl'.locallyIntegrable
    hl.locallyIntegrable fun η h3 h4 => by
      simp only [smul_eq_mul, mul_comm (η _)]
      rw [← hl'.weak η ⟨h3, h4⟩, ← hl.weak η ⟨h3, h4⟩]
  have hn := fun i => Real.sq_sqrt (γ.occupation_nonneg i)
  filter_upwards [h1, h2, hU.coordinates, hU.isSeries, ae_all_iff.2 hU.isSeries_gradient]
    with x ⟨τ, E, h3, h4, h5⟩ h6 h7 h8 h9
  have h10 : τ = 1 / 2 * ∑ a, ‖G a x‖ ^ 2 := by
    refine h3.unique (((hasSum_sum fun a (_ : a ∈ Finset.univ) => h9 a).mul_left (1 / 2)).congr_fun
      fun i => ?_)
    simp only [(h7 i).2, mul_pow, hn, ← Finset.mul_sum]
    ring
  have h11 : E = ⟪energyMap F ε μ e (U x), U x⟫_ℝ := by
    rw [inner_energyMap, real_inner_self_eq_norm_sq]
    have h12 : HasSum (fun i => (ε i - μ) * (⟪e i, U x⟫_ℝ * ⟪e i, U x⟫_ℝ))
        (∑ i ∈ F, (ε i - μ) * (⟪e i, U x⟫_ℝ * ⟪e i, U x⟫_ℝ)) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        by_cases h0 : γ.occupation i = 0
        · simp [(h7 i).1, h0]
        · rw [(h.energy_le i h0).2 hi, sub_self, zero_mul]
    refine h4.unique (((h8.mul_left μ).add h12).congr_fun fun i => ?_)
    simp only [(h7 i).1, ← sq, mul_pow, hn]
    ring
  rw [h5, h6, h10, h11]

/-- **The unit vectors.** The occupied orbitals are the coordinates of `u`, times `√ρ`, and one
coordinate of `u` has a positive lower bound on every ball. -/
theorem exists_unitSolution (h : SolvesOrbitalEquations ρ v γ g F ε μ)
    (hU : IsOrbitalFactor γ g ρ T e U G) (h1N : 1 ≤ N) {mol : Molecule}
    (hρ : IsRegularDensity mol N ρ) (h0 : ∀ x, 0 < ρ x) :
    ∃ (D : H →L[ℝ] H) (u : R3 → H) (du : Fin 3 → R3 → H) (ds : Fin 3 → R3 → ℝ) (l : R3 → ℝ),
      IsUnitSolution ρ D u du ∧ HasH1Gradient (fun x => √(ρ x)) ds ∧ IsWeakLaplacian ρ l ∧
      (IsLocallyBounded fun x => l x + 4 * mol.potential x * ρ x) ∧
      (∀ᵐ x, v x * ρ x = l x / 4 - 1 / 2 * (ρ x * ∑ a, ‖du a x‖ ^ 2 + ∑ a, ds a x ^ 2) +
        ρ x * ⟪D (u x), u x⟫_ℝ) ∧
      (∀ i, ‖e i‖ ≤ 1) ∧
      (∀ᵐ x, ∀ i, √(ρ x) * ⟪e i, u x⟫_ℝ = √(γ.occupation i) * γ.orbital i x) ∧
      ∃ i, γ.occupation i ≠ 0 ∧ ∀ R, ∃ m > 0, ∀ᵐ x, ‖x‖ < R → m ≤ |⟪e i, u x⟫_ℝ| := by
  have hρc : Continuous ρ := hρ.locallyLipschitz.continuous
  have hs0 : ∀ x, 0 < √(ρ x) := fun x => Real.sqrt_pos.2 (h0 x)
  have hsq : ∀ x, ρ x = √(ρ x) ^ 2 := fun x => (Real.sq_sqrt (h0 x).le).symm
  obtain ⟨ds, hds⟩ := hρ.sqrt_memH1
  obtain ⟨l, hl, hlb⟩ := hρ.laplacian
  have hUs : ∀ᵐ x, ‖U x‖ = √(ρ x) := hU.factor.density.mono fun x hx => by
    rw [← hx, Real.sqrt_sq (norm_nonneg _)]
  have hVl := h.formula_vector hU hl
  obtain ⟨du, h1, h2⟩ := isUnitSolution_of_equation
    (.of_hasH1Gradient hds (.of_continuousOn hρc.sqrt.continuousOn)) hρc.sqrt hs0 hsq hl
    (fun K hK => hl.memLp_indicator hρc hlb hK) hU.factor.gradient hUs h.locallyIntegrable hVl
    fun w dw hw hc => h.vector_equation hρc hU hw hc
  set u := fun x => (√(ρ x))⁻¹ • U x with hu
  have hUu : ∀ x, U x = √(ρ x) • u x := fun x => (smul_inv_smul₀ (hs0 x).ne' _).symm
  have h3 : ∀ᵐ x, ∀ i, √(ρ x) * ⟪e i, u x⟫_ℝ = √(γ.occupation i) * γ.orbital i x := by
    filter_upwards [hU.coordinates] with x hx i
    simp only [← (hx i).1, hu, real_inner_smul_right, mul_inv_cancel_left₀ (hs0 x).ne']
  replace h2 : ∀ᵐ x, ∀ a, G a x = √(ρ x) • du a x + ds a x • u x := h2
  refine ⟨_, u, du, ds, l, h1, hds, hl, hlb, ?_, fun i => ?_, h3, ?_⟩
  · filter_upwards [hVl, h2, h1.norm_eq, h1.isLocalH1.inner_gradient_eq_zero h1.norm_eq]
      with x h4 h5 h6 h7
    have h8 : ∀ a, ‖G a x‖ ^ 2 = ρ x * ‖du a x‖ ^ 2 + ds a x ^ 2 := fun a => by
      rw [h5 a, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
        h7 a]
      simp only [norm_smul, h6, mul_pow, Real.norm_eq_abs, sq_abs, ← hsq]
      ring
    rw [h4]
    simp only [h8, hUu x, map_smul, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← mul_assoc (√(ρ x)), ← sq, ← hsq]
  · have := hU.orthonormal i i
    rw [real_inner_self_eq_norm_sq] at this
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (this.le.trans ?_)
    split_ifs <;> norm_num
  · obtain ⟨i, hi, -, h4⟩ := h.exists_positive_orbital hρc h1N
    refine ⟨i, hi, fun R => ?_⟩
    obtain ⟨m, hm, h5⟩ := h4 R
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
      hρc.sqrt.continuousOn
    have hn : 0 < √(γ.occupation i) := Real.sqrt_pos.2 ((γ.occupation_nonneg i).lt_of_ne' hi)
    refine ⟨√(γ.occupation i) * m / (|C| + 1), by positivity, ?_⟩
    filter_upwards [h5, h3] with x h6 h7 hx
    have h8 := hC x (by simpa using hx.le)
    rw [Real.norm_of_nonneg (hs0 x).le] at h8
    have h9 := congrArg abs (h7 i)
    rw [abs_mul, abs_mul, abs_of_pos (hs0 x), abs_of_pos hn] at h9
    rw [div_le_iff₀ (by positivity)]
    calc √(γ.occupation i) * m ≤ √(γ.occupation i) * |γ.orbital i x| :=
          mul_le_mul_of_nonneg_left (h6 hx) hn.le
      _ = √(ρ x) * |⟪e i, u x⟫_ℝ| := h9.symm
      _ ≤ |⟪e i, u x⟫_ℝ| * (|C| + 1) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (abs_nonneg _)

end SolvesOrbitalEquations

end MolecularGround
