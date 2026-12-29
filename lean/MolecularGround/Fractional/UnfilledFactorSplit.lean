module

public import MolecularGround.Fractional.Factors
public import MolecularGround.Analysis.FiniteRank
public import MolecularGround.Fractional.UnfilledVariation

/-!
# The filled projection of a kinetic factor

The filled projection uses finitely many orthonormal orbital vectors. Its
orthogonal complement inherits the occupation gap from the full response.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection onto the span of the indicated orthonormal vectors. -/
def filledProjection (F : Finset ℕ) (e : ℕ → H) : H →L[ℝ] H :=
  ∑ i ∈ F, (innerSL ℝ (e i)).smulRight (e i)

theorem filledProjection_apply (F : Finset ℕ) (e : ℕ → H) (x : H) :
    filledProjection F e x = ∑ i ∈ F, ⟪e i, x⟫_ℝ • e i := by
  simp [filledProjection]

variable {F : Finset ℕ} {e : ℕ → H}

theorem inner_filledProjection
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    {i : ℕ} (hi : i ∈ F) (x : H) : ⟪e i, filledProjection F e x⟫_ℝ = ⟪e i, x⟫_ℝ := by
  classical
  rw [filledProjection_apply, inner_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_right, he _ hi _ hi, ite_eq_left rfl, mul_one]
  · intro j hj hji
    rw [real_inner_smul_right, he _ hi _ hj, ite_eq_right (Ne.symm hji), mul_zero]

theorem filledProjection_inner_residual
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) (x y : H) :
    ⟪filledProjection F e x, y - filledProjection F e y⟫_ℝ = 0 := by
  rw [filledProjection_apply, sum_inner]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [real_inner_smul_left, inner_sub_right, inner_filledProjection he hi, sub_self, mul_zero]

theorem filledProjection_norm_sq
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) (x : H) :
    ‖filledProjection F e x‖ ^ 2 = ∑ i ∈ F, ⟪e i, x⟫_ℝ ^ 2 := by
  calc
    _ = ⟪filledProjection F e x, filledProjection F e x⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪∑ i ∈ F, ⟪e i, x⟫_ℝ • e i, filledProjection F e x⟫_ℝ := by
      exact congrArg (fun z => ⟪z, filledProjection F e x⟫_ℝ) (filledProjection_apply F e x)
    _ = _ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left, inner_filledProjection he hi, sq]

theorem filledProjection_pythagoras
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0) (x : H) :
    ‖filledProjection F e x‖ ^ 2 + ‖x - filledProjection F e x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (filledProjection_inner_residual he x x)
  simpa only [add_sub_cancel, sq] using hx.symm

/-- A gap for a full factor gives the sharp cap on its residual after
subtracting the fully occupied projection. -/
theorem residual_response_le {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {w : ℕ → H'} {R : H} {x : H'} {c : ℝ}
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (hcoord : ∀ i ∈ F, ⟪e i, R⟫_ℝ ^ 2 = 2 * ⟪w i, x⟫_ℝ ^ 2)
    (hgap : ‖R‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 - (2 - c) * (‖x‖ ^ 2 - ∑ i ∈ F, ⟪w i, x⟫_ℝ ^ 2)) :
    ‖R - filledProjection F e R‖ ^ 2 ≤ c * (‖x‖ ^ 2 - ∑ i ∈ F, ⟪w i, x⟫_ℝ ^ 2) := by
  have hP : ‖filledProjection F e R‖ ^ 2 = 2 * ∑ i ∈ F, ⟪w i, x⟫_ℝ ^ 2 := by
    rw [filledProjection_norm_sq he, Finset.mul_sum]
    exact Finset.sum_congr rfl hcoord
  have hpy := filledProjection_pythagoras he R
  rw [hP] at hpy
  linarith

variable [CompleteSpace H]

/-- Apply the occupation gap to the tested kernel of a density matrix. -/
theorem exists_splitResponse_gap {N : ℝ} (X : DensityMatrix ℝ N) {W : R3 → H}
    (hW : MemLp W 2 volume) (hF : ∀ i, i ∈ F ↔ X.occupation i = 2)
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (hcoord : ∀ᵐ x, ∀ i, ⟪e i, W x⟫_ℝ = √(X.occupation i) * X.orbital i x)
    (hsum : ∀ κ : R3 → ℝ, MemLp κ 2 volume → HasSum
      (fun i => X.occupation i * (∫ x, κ x * X.orbital i x) ^ 2) (‖∫ x, κ x • W x‖ ^ 2)) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 2 ∧ ∀ (κ : R3 → ℝ), MemLp κ 2 volume →
      let A := ∑ i ∈ F, (∫ x, κ x * X.orbital i x) ^ 2
      0 ≤ (∫ x, κ x ^ 2) - A ∧
      ‖∫ x, κ x • filledProjection F e (W x)‖ ^ 2 = 2 * A ∧
      ‖∫ x, κ x • (W x - filledProjection F e (W x))‖ ^ 2 ≤ c * ((∫ x, κ x ^ 2) - A) := by
  classical
  let H₂ := Lp ℝ 2 (volume : Measure R3)
  let v : ℕ → H₂ := fun i =>
    if h : X.occupation i ≠ 0 then (X.memLp i h).toLp (X.orbital i) else 0
  have hv (i : ℕ) (hi : X.occupation i ≠ 0) : v i =ᵐ[volume] X.orbital i := by
    simp only [v, dite_eq_left hi]
    exact (X.memLp i hi).coeFn_toLp
  have horth (i j : ℕ) (hi : X.occupation i ≠ 0) (hj : X.occupation j ≠ 0) :
      ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := by
    rw [inner_eq_integral_of_ae (hv i hi) (hv j hj), X.orthonormal i j hi hj]
  have hF0 (i : ℕ) (hi : i ∈ F) : X.occupation i ≠ 0 := by
    rw [(hF i).1 hi]
    norm_num
  obtain ⟨δ, hδ, hgap⟩ := exists_form_gap X.occupation_nonneg X.occupation_le_two
    X.trace.summable hF horth
  refine ⟨max 0 (2 - δ), le_max_left _ _, max_lt (by norm_num) (by linarith), ?_⟩
  intro κ hκ
  let p : H₂ := hκ.toLp κ
  let P := filledProjection F e
  let R := ∫ x, κ x • W x
  have hp : p =ᵐ[volume] κ := hκ.coeFn_toLp
  have hpn : ‖p‖ ^ 2 = ∫ x, κ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae hp hp]
    simp [sq]
  have hvp (i : ℕ) (hi : X.occupation i ≠ 0) :
      ⟪v i, p⟫_ℝ = ∫ x, κ x * X.orbital i x := by
    rw [inner_eq_integral_of_ae (hv i hi) hp]
    rfl
  have hcoeff (i : ℕ) (hi : i ∈ F) :
      ⟪e i, R⟫_ℝ ^ 2 = 2 * ⟪v i, p⟫_ℝ ^ 2 := by
    have hint := L2Limit.integrable_smul hκ hW
    have heq : ⟪e i, R⟫_ℝ = √(X.occupation i) * ⟪v i, p⟫_ℝ := by
      rw [hvp i (hF0 i hi), ← integral_const_mul, ← integral_inner hint]
      refine integral_congr_ae (hcoord.mono fun x hx => ?_)
      dsimp only
      rw [real_inner_smul_right, hx i]
      ring
    rw [heq, mul_pow, Real.sq_sqrt (X.occupation_nonneg _), (hF i).1 hi]
  have hP : ‖P R‖ ^ 2 = 2 * ∑ i ∈ F, ⟪v i, p⟫_ℝ ^ 2 := by
    rw [filledProjection_norm_sq he, Finset.mul_sum]
    exact Finset.sum_congr rfl hcoeff
  have hRsp : ‖R‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 - δ * (‖p‖ ^ 2 - ∑ i ∈ F, ⟪v i, p⟫_ℝ ^ 2) := by
    have hs := hsum κ hκ
    have heq : ∑' i, X.occupation i * ⟪v i, p⟫_ℝ ^ 2 = ‖R‖ ^ 2 := by
      rw [← hs.tsum_eq]
      refine tsum_congr fun i => ?_
      by_cases hi : X.occupation i = 0
      · simp [hi]
      · rw [hvp i hi]
    rw [← heq]
    exact (hgap p).2
  have hB := sum_inner_sq_le horth hF0 p
  have hQ : ‖R - P R‖ ^ 2 ≤ max 0 (2 - δ) * (‖p‖ ^ 2 - ∑ i ∈ F, ⟪v i, p⟫_ℝ ^ 2) := by
    have hy := residual_response_le (w := v) (R := R) (x := p) he hcoeff
      (c := 2 - δ) (by convert hRsp using 1; ring)
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hB))
  have hInt (L : H →L[ℝ] H) : (∫ x, κ x • L (W x)) = L R := by
    rw [← L.integral_comp_comm (L2Limit.integrable_smul hκ hW)]
    exact integral_congr_ae (ae_of_all _ fun x => (L.map_smul (κ x) (W x)).symm)
  have hSplit : (∫ x, κ x • (W x - P (W x))) = R - P R :=
    hInt (ContinuousLinearMap.id ℝ H - P)
  dsimp only
  rw [hInt P, hSplit]
  have heq : ∑ i ∈ F, ⟪v i, p⟫_ℝ ^ 2 = ∑ i ∈ F, (∫ x, κ x * X.orbital i x) ^ 2 :=
    Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (hvp i (hF0 i hi))
  simp only [hpn, heq] at hB hP hQ
  exact ⟨sub_nonneg.mpr hB, hP, hQ⟩

/-- The factor obtained by multiplying just the unfilled part has a
quadratic cap excess for all real parameters. The energy trial rescales
the full factor using the same correction. -/
theorem exists_split_kernel_cap {N : ℝ} (X : DensityMatrix ℝ N) {W : R3 → H}
    {ρ u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (hu : IsRelativeVariation ρ u du) (hW : MemLp W 2 volume)
    (hF : ∀ i, i ∈ F ↔ X.occupation i = 2)
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (hcoord : ∀ᵐ x, ∀ i, ⟪e i, W x⟫_ℝ = √(X.occupation i) * X.orbital i x)
    (hsum : ∀ κ : R3 → ℝ, MemLp κ 2 volume → HasSum
      (fun i => X.occupation i * (∫ x, κ x * X.orbital i x) ^ 2) (‖∫ x, κ x • W x‖ ^ 2)) :
    ∃ C ≥ 0, ∀ (t : ℝ) (κ : R3 → ℝ), MemLp κ 2 volume →
      ‖∫ x, κ x • (filledProjection F e (W x) +
        (1 + t * u x) • (W x - filledProjection F e (W x)))‖ ^ 2 ≤
        2 * (1 + C * t ^ 2) * ∫ x, κ x ^ 2 := by
  let P := filledProjection F e
  let Q := ContinuousLinearMap.id ℝ H - P
  let L := (eLpNorm u ∞ volume).toReal
  obtain ⟨c, hc₀, hc, hR⟩ := exists_splitResponse_gap X hW hF he hcoord hsum
  refine ⟨c * L ^ 2 / (2 - c), by positivity, ?_⟩
  intro t κ hκ
  let κ' : R3 → ℝ := fun x => κ x * u x
  have hκ' : MemLp κ' 2 volume := by
    have heq : κ' = u • κ := by
      funext x
      simp [κ', mul_comm, smul_eq_mul]
    rw [heq]
    exact hu.bounded.smul hκ
  let A := ∑ i ∈ F, (∫ x, κ x * X.orbital i x) ^ 2
  let M := √(∫ x, κ x ^ 2)
  let a := √((∫ x, κ x ^ 2) - A)
  obtain ⟨ha, hfill, hunfill⟩ := hR κ hκ
  have hM : M ^ 2 = ∫ x, κ x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have ha' : a ^ 2 = (∫ x, κ x ^ 2) - A := Real.sq_sqrt ha
  have hiv : (∫ x, κ' x ^ 2) ≤ (L * M) ^ 2 := by
    rw [mul_pow, hM, ← integral_const_mul]
    refine integral_mono_ae hκ'.integrable_sq (hκ.integrable_sq.const_mul _) ?_
    filter_upwards [hu.abs_le] with x hx
    have hx' : u x ^ 2 ≤ L ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u x)) hx 2
    dsimp only [κ']
    rw [mul_pow, mul_comm (κ x ^ 2)]
    exact mul_le_mul_of_nonneg_right hx' (sq_nonneg _)
  have hV := (hR κ' hκ').2.2.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg (∫ x, κ' x * X.orbital i x))).trans hiv) hc₀)
  have hInt (B : H →L[ℝ] H) (η : R3 → ℝ) (hη : MemLp η 2 volume) :
      (∫ x, η x • B (W x)) = B (∫ x, η x • W x) := by
    rw [← B.integral_comp_comm (L2Limit.integrable_smul hη hW)]
    exact integral_congr_ae (ae_of_all _ fun x => (B.map_smul (η x) (W x)).symm)
  have ho : ∀ η : R3 → ℝ, MemLp η 2 volume →
      ⟪∫ x, κ x • P (W x), ∫ x, η x • Q (W x)⟫_ℝ = 0 := by
    intro η hη
    rw [hInt P κ hκ, hInt Q η hη]
    exact filledProjection_inner_residual he _ _
  have hh := unfilled_kernel_cap (t := t) (L := L) (M := M) (a := a)
    hc₀ hc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    (by rw [ha', hM]; ring)
    (L2Limit.integrable_smul hκ (P.comp_memLp' hW))
    (L2Limit.integrable_smul hκ (Q.comp_memLp' hW))
    (L2Limit.integrable_smul hκ' (Q.comp_memLp' hW))
    hfill (by rw [ha']; exact hunfill) hV (ho κ hκ) (ho κ' hκ')
  rw [hM] at hh
  exact hh

/-- Construct the mass-variable trials from the kinetic factor of the actual
matrix. The unfilled fraction is the total density minus the finite filled
density, divided by the total density. -/
theorem exists_unfilledTrials_of_densityFactor [TopologicalSpace.SeparableSpace H]
    {N T : ℝ} (X : DensityMatrix ℝ N) {ρ u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    {W : R3 → H} {G : Fin 3 → R3 → H}
    (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 < ρ x) (hu : IsRelativeVariation ρ u du)
    (hW : IsFactor W G ρ T) (hF : ∀ i, i ∈ F ↔ X.occupation i = 2)
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (hcoord : ∀ᵐ x, ∀ i, ⟪e i, W x⟫_ℝ = √(X.occupation i) * X.orbital i x)
    (hsum : ∀ κ : R3 → ℝ, MemLp κ 2 volume → HasSum
      (fun i => X.occupation i * (∫ x, κ x * X.orbital i x) ^ 2) (‖∫ x, κ x • W x‖ ^ 2)) :
    let P := filledProjection F e
    let U := fun x => W x - P (W x)
    let G₀ := fun a x => G a x - P (G a x)
    let J : Fin 3 → R3 → H := fun a x => u x • G₀ a x + du a x • U x
    let p := fun x => 1 - ∑ i ∈ F, 2 * (X.orbital i x ^ 2 / ρ x)
    Nonempty (HasUnfilledTrials ρ p u T (∑ a, ∫ x, ⟪G a x, J a x⟫_ℝ)
      (1 / 2 * ∑ a, ∫ x, ‖J a x‖ ^ 2)) := by
  dsimp only
  let P := filledProjection F e
  let Q := ContinuousLinearMap.id ℝ H - P
  let p := fun x => 1 - ∑ i ∈ F, 2 * (X.orbital i x ^ 2 / ρ x)
  have hden : ∀ᵐ x, ‖P (W x)‖ ^ 2 = ρ x * (1 - p x) ∧
      ‖Q (W x)‖ ^ 2 = ρ x * p x ∧ ⟪P (W x), Q (W x)⟫_ℝ = 0 := by
    filter_upwards [hW.density, hcoord] with x hx hc
    have hPx : ‖P (W x)‖ ^ 2 = ρ x * (1 - p x) := by
      rw [filledProjection_norm_sq he]
      dsimp only [p]
      rw [sub_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc i, mul_pow, Real.sq_sqrt (X.occupation_nonneg i), (hF i).1 hi]
      field_simp [(hρ₀ x).ne']
    have hpy := filledProjection_pythagoras he (W x)
    rw [hPx, hx] at hpy
    exact ⟨hPx, by change ‖W x - P (W x)‖ ^ 2 = _; linarith,
      filledProjection_inner_residual he _ _⟩
  have hdom : ∀ᵐ x, ‖Q (W x)‖ ^ 2 ≤ ρ x := by
    filter_upwards [hW.density] with x hx
    have hp := filledProjection_pythagoras he (W x)
    rw [hx] at hp
    change ‖W x - P (W x)‖ ^ 2 ≤ ρ x
    linarith [sq_nonneg ‖P (W x)‖]
  have hadd (y : H) : P y + Q y = y := by
    change P y + (y - P y) = y
    abel
  have hT : (1 / 2 * ∑ a, ∫ x, ‖P (G a x) + Q (G a x)‖ ^ 2) ≤ T := by
    simpa only [hadd] using hW.kinetic
  obtain ⟨C, hC, hcap⟩ := exists_split_kernel_cap X hu hW.gradient.memLp hF he hcoord hsum
  have htr := hasUnfilledTrials_of_split hC hρ hρ₀ hu (hW.gradient.clm P) (hW.gradient.clm Q)
    hdom hden hT (Filter.Eventually.of_forall hcap)
  simp only [hadd] at htr
  exact ⟨htr⟩

omit [CompleteSpace H] in
/-- The filled gradient drops out of the coefficient used in the supporting
functional. The remaining terms are the unfilled kinetic density and the
derivative of the squared norm of the unfilled factor. -/
theorem unfilled_factor_linear_eq
    (he : ∀ i ∈ F, ∀ j ∈ F, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (f g : H) (u d : ℝ) :
    let P := filledProjection F e
    let g₀ := g - P g
    let f₀ := f - P f
    ⟪g, u • g₀ + d • f₀⟫_ℝ = u * ‖g₀‖ ^ 2 + d * ⟪g₀, f₀⟫_ℝ := by
  dsimp only
  have horth (z : H) : ⟪g, z - filledProjection F e z⟫_ℝ =
      ⟪g - filledProjection F e g, z - filledProjection F e z⟫_ℝ := by
    rw [inner_sub_left, filledProjection_inner_residual he, sub_zero]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, horth g, horth f,
    real_inner_self_eq_norm_sq]

end MolecularGround.Fractional
