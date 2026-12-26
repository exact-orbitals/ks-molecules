module

public import MolecularGround.Analysis.ContinuumScalarSpectral
public import MolecularGround.Analysis.ContinuumThreshold

/-! # No spectral atom without an eigenvector (bounded CFC)

For a bounded self-adjoint operator B, the scalar Riesz measures constructed earlier
have no atom at r if B-r is injective. The proof uses elementary rational approximate
projections onto the eigenspace. This provides the atom-zero facts for the bounded
inverse and the physical zero-energy threshold without unbounded spectral calculus.
-/

open MeasureTheory Filter Topology Set
open scoped CStarAlgebra InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar cut-off selecting an atom, of width 1/(n+1). -/
def continuumAtomFilter (r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 + ((n+1 : ℕ) : ℝ)^2 * (x-r)^2)⁻¹

theorem continuumAtomFilter_continuous (r : ℝ) (n : ℕ) :
    Continuous (continuumAtomFilter r n) := by
  unfold continuumAtomFilter
  rw [continuous_iff_continuousAt]
  intro x
  fun_prop (disch := positivity)

theorem continuumAtomFilter_nonneg (r : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ continuumAtomFilter r n x := by unfold continuumAtomFilter; positivity

theorem continuumAtomFilter_le_one (r : ℝ) (n : ℕ) (x : ℝ) :
    continuumAtomFilter r n x ≤ 1 := by
  unfold continuumAtomFilter
  apply inv_le_one_of_one_le₀
  have h : 0 ≤ ((n+1 : ℕ) : ℝ)^2 * (x-r)^2 := by positivity
  linarith

theorem continuumAtomFilter_shift_bound (r : ℝ) (n : ℕ) (x : ℝ) :
    ‖continuumAtomFilter r n x * (x-r)‖ ≤ ((n+1 : ℕ) : ℝ)⁻¹ := by
  let N : ℝ := (n+1 : ℕ)
  have hN : 0 < N := by positivity
  let y := |x-r|
  have hy : 0 ≤ y := abs_nonneg _
  have hy2 : (x-r)^2 = y^2 := (sq_abs _).symm
  rw [norm_mul, Real.norm_of_nonneg (continuumAtomFilter_nonneg r n x), Real.norm_eq_abs]
  change continuumAtomFilter r n x * y ≤ N⁻¹
  unfold continuumAtomFilter
  change (1 + N^2 * (x-r)^2)⁻¹ * y ≤ N⁻¹
  rw [hy2, mul_comm, ← div_eq_mul_inv, ← one_div]
  have hd : 0 < 1+N^2*y^2 := by positivity
  apply (div_le_div_iff₀ hd hN).2
  nlinarith [sq_nonneg (N*y-1/2)]

/-- The functional-calculus atom filters are contractions. -/
theorem continuumAtomFilter_cfc_norm_le (B : H →L[ℂ] H) (r : ℝ) (n : ℕ) :
    ‖cfc (continuumAtomFilter r n) B‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x _
  rw [Real.norm_of_nonneg (continuumAtomFilter_nonneg r n x)]
  exact continuumAtomFilter_le_one r n x

theorem continuum_shift_cfc (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (r : ℝ) :
    cfc (fun x : ℝ => x-r) B = B - r • ContinuousLinearMap.id ℂ H := by
  change cfc (fun x => (id : ℝ → ℝ) x - r) B = _
  rw [cfc_sub (id : ℝ → ℝ) (fun _ => r) B continuous_id.continuousOn
    continuous_const.continuousOn, cfc_id ℝ B hB, cfc_const r B hB,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- The atom filter multiplied by the shifted operator is small in operator norm. -/
theorem continuumAtomFilter_cfc_shift_norm_le (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (n : ℕ) :
    ‖cfc (continuumAtomFilter r n) B * (B - r • ContinuousLinearMap.id ℂ H)‖ ≤
      ((n+1 : ℕ) : ℝ)⁻¹ := by
  rw [← continuum_shift_cfc B hB r, ← cfc_mul (continuumAtomFilter r n) (fun x => x-r) B
    (continuumAtomFilter_continuous r n).continuousOn (continuous_id.sub continuous_const).continuousOn]
  apply norm_cfc_le (by positivity)
  intro x _
  exact continuumAtomFilter_shift_bound r n x

theorem continuumAtomFilter_tendsto_shift (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (r : ℝ) (x : H) :
    Tendsto (fun n : ℕ => (cfc (continuumAtomFilter r n) B) ((B - r • ContinuousLinearMap.id ℂ H) x))
      atTop (𝓝 0) := by
  have hnorm : ∀ n : ℕ, ‖(cfc (continuumAtomFilter r n) B) ((B - r • ContinuousLinearMap.id ℂ H) x)‖ ≤
      ((n+1 : ℕ) : ℝ)⁻¹ * ‖x‖ := by
    intro n
    rw [← ContinuousLinearMap.mul_apply]
    calc
      _ ≤ ‖cfc (continuumAtomFilter r n) B * (B - r • ContinuousLinearMap.id ℂ H)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (continuumAtomFilter_cfc_shift_norm_le B hB r n) (norm_nonneg _)
  apply squeeze_zero_norm hnorm
  have hNat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa using (tendsto_inv_atTop_zero.comp hNat).mul tendsto_const_nhds

/-- The atom filter converges strongly to zero if the shifted operator is injective. -/
theorem continuumAtomFilter_strong_zero (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (hinj : Function.Injective (B - r • ContinuousLinearMap.id ℂ H)) (u : H) :
    Tendsto (fun n : ℕ => (cfc (continuumAtomFilter r n) B) u) atTop (𝓝 0) := by
  let S := B - r • ContinuousLinearMap.id ℂ H
  have hS : IsSelfAdjoint S := by
    change IsSelfAdjoint (B - r • ContinuousLinearMap.id ℂ H)
    rw [← continuum_shift_cfc B hB r]
    have hc : Continuous (fun x : ℝ => x-r) := continuous_id.sub continuous_const
    rw [cfc_apply (fun x : ℝ => x-r) B hB hc.continuousOn]
    exact continuum_cfcHom_selfAdjoint _ _ _
  have hdense := continuum_denseRange_of_selfAdjoint_injective S hS hinj
  refine strong_zero_of_denseRange S hdense (fun n : ℕ => cfc (continuumAtomFilter r n) B)
    1 zero_le_one (Eventually.of_forall (continuumAtomFilter_cfc_norm_le B r)) 
    (continuumAtomFilter_tendsto_shift B hB r) u

/-- Absence of the atom at any r for which the shifted operator is injective. -/
theorem continuumSpectralMeasure_no_atom (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (r : ℝ) (hinj : Function.Injective (B - r • ContinuousLinearMap.id ℂ H)) (u : H) :
    continuumSpectralMeasure B hB u {x | (x : ℝ) = r} = 0 := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  let μ := continuumSpectralMeasure B hB u
  letI : IsFiniteMeasure μ := continuumSpectralMeasure_finite B hB u
  let A : Set (↑(spectrum ℝ B)) := {x | (x : ℝ) = r}
  have hA : MeasurableSet A := (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  let f (n : ℕ) : CompactlySupportedContinuousMap (↑(spectrum ℝ B)) ℝ :=
    ⟨⟨fun x => continuumAtomFilter r n x, (continuumAtomFilter_continuous r n).comp continuous_subtype_val⟩,
      HasCompactSupport.of_compactSpace _⟩
  have hf (n : ℕ) : cfc (continuumAtomFilter r n) B = cfcHom hB (f n).toContinuousMap := by
    rw [cfc_apply _ _ hB (continuumAtomFilter_continuous r n).continuousOn]
    rfl
  have hmass (n : ℕ) : μ.real A ≤ (inner ℂ u (cfc (continuumAtomFilter r n) B u)).re := by
    have hind : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator hA
    have hfi : Integrable (f n) μ := (f n).continuous.integrable_of_hasCompactSupport
      (f n).hasCompactSupport
    have hpoint : ∀ x, A.indicator (fun _ => (1:ℝ)) x ≤ f n x := by
      intro x
      by_cases hx : x ∈ A
      · have hx' : (x : ℝ) = r := hx
        rw [Set.indicator_of_mem hx]
        change 1 ≤ continuumAtomFilter r n (x : ℝ)
        simp [continuumAtomFilter, hx']
      · rw [Set.indicator_of_notMem hx]
        exact continuumAtomFilter_nonneg r n x
    have hi := integral_mono_ae hind hfi (Eventually.of_forall hpoint)
    rw [integral_indicator hA, integral_const] at hi
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one] at hi
    rw [hf]
    exact hi.trans_eq (continuumSpectralMeasure_integral B hB u (f n))
  have hlim := continuumAtomFilter_strong_zero B hB r hinj u
  have hh : Tendsto (fun n : ℕ => (inner ℂ u (cfc (continuumAtomFilter r n) B u)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_zero_right, Complex.zero_re] using (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.inner hlim))
  have hz : μ.real A ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hh (Eventually.of_forall hmass)
  have h0 : μ.real A = 0 := le_antisymm hz ENNReal.toReal_nonneg
  change (μ A).toReal = 0 at h0
  exact ((ENNReal.toReal_eq_zero_iff (μ A)).1 h0).resolve_right (measure_ne_top μ A)

end MolecularGround
