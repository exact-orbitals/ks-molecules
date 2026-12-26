module

public import MolecularGround.Analysis.DerivativeResolvent

/-!
# The equation for the derivative of an eigenfunction

Let `G` be an eigenfunction at the level `b` and `D = ζ · ∇G`. Then
`h D = b D - ∑ₐ Zₐ (ξ(y - Rₐ) / |y - Rₐ|³) G` (`IsInLevel.isWeakSolution_nullDerivative`). By
Hardy's inequality the last term is integrable near the nuclei.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

section Pole

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {u : R3 → F} {g : Fin 3 → R3 → F}

/-- A function in `H¹` against a test function and two poles. -/
lemma HasH1Gradient.integrable_poles (h : HasH1Gradient u g) {η : R3 → ℝ} (hη : IsTest η)
    (R : R3) : Integrable fun y => ‖‖y - R‖⁻¹ • η y‖ * ‖‖y - R‖⁻¹ • u y‖ :=
  (hη.hasH1Gradient.hardy isRelative_id R).1.norm.integrable_mul
    (h.hardy isRelative_id R).1.norm

/-- Integration by parts with the factor `1 / |y - R|`. -/
theorem HasH1Gradient.integral_pole (h : HasH1Gradient u g) {η : R3 → ℝ} (hη : IsTest η) (R : R3)
    (a : Fin 3) : ∫ y, (η y * ‖y - R‖⁻¹) • g a y =
      -∫ y, (partialDeriv a η y * ‖y - R‖⁻¹ - η y * ((y - R) a * ‖y - R‖⁻¹ ^ 3)) • u y := by
  set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set w : ℕ → R3 → ℝ := fun n y => (√(‖y - R‖ ^ 2 + ε n ^ 2))⁻¹ with hw
  have hpos : ∀ n (y : R3), 0 < ‖y - R‖ ^ 2 + ε n ^ 2 := fun n y => by
    have := hε n; positivity
  have hwc : ∀ n, ContDiff ℝ ∞ (w n) := fun n =>
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).sqrt
      fun y => (hpos n y).ne').inv fun y => (Real.sqrt_pos.2 (hpos n y)).ne'
  have hwd : ∀ n y, partialDeriv a (w n) y = -((y - R) a * w n y ^ 3) := fun n y => by
    have h1 : HasDerivAt (fun t : ℝ => (√(t + ε n ^ 2))⁻¹) _ (‖y - R‖ ^ 2) :=
      (((hasDerivAt_id _).add_const (ε n ^ 2)).sqrt (hpos n y).ne').fun_inv
        (Real.sqrt_pos.2 (hpos n y)).ne'
    rw [hw]
    beta_reduce
    rw [partialDeriv_comp_sq_norm_sub h1 a]
    have h2 := (Real.sqrt_pos.2 (hpos n y)).ne'
    simp only [id]
    field_simp
  have hw0 : ∀ n y, 0 ≤ w n y := fun n y => by simp only [hw]; positivity
  have hw1 : ∀ n y, y ≠ R → w n y ≤ ‖y - R‖⁻¹ := fun n y hy => by
    refine inv_anti₀ (norm_pos_iff.2 (sub_ne_zero.2 hy)) (Real.le_sqrt_of_sq_le ?_)
    linarith [sq_nonneg (ε n)]
  have hwl : ∀ y, y ≠ R → Tendsto (fun n => w n y) atTop (𝓝 ‖y - R‖⁻¹) := fun y hy => by
    have h1 : Tendsto (fun n => ‖y - R‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖y - R‖ ^ 2)) := by
      simpa using (hεl.pow 2).const_add (‖y - R‖ ^ 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rw [Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2.inv₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
  have hR : ∀ᵐ y : R3, y ≠ R := by simp [ae_iff]
  have hd : ∀ n y, partialDeriv a (fun y => η y * w n y) y =
      partialDeriv a η y * w n y - η y * ((y - R) a * w n y ^ 3) := fun n y => by
    rw [partialDeriv_mul (hη.smooth.differentiable (by simp) y)
      ((hwc n).differentiable (by simp) y), hwd]
    ring
  have key : ∀ n, ∫ y, (partialDeriv a η y * w n y - η y * ((y - R) a * w n y ^ 3)) • u y =
      -∫ y, (η y * w n y) • g a y := fun n => by
    simp only [← hd]
    exact h.weak _ ⟨hη.smooth.mul (hwc n), hη.compact.mul_right⟩ a
  have hηa := hη.partialDeriv a
  have l1 : Tendsto (fun n => ∫ y, (η y * w n y) • g a y) atTop
      (𝓝 (∫ y, (η y * ‖y - R‖⁻¹) • g a y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖‖y - R‖⁻¹ • η y‖ * ‖g a y‖) (fun n => ?_)
      ((hη.hasH1Gradient.hardy isRelative_id R).1.norm.integrable_mul (h.memLp_gradient a).norm)
      (fun n => ?_) ?_
    · exact (hη.smooth.continuous.mul (hwc n).continuous).aestronglyMeasurable.smul
        (h.memLp_gradient a).aestronglyMeasurable
    · filter_upwards [hR] with y hy
      rw [norm_smul, norm_mul, norm_smul, norm_inv ‖y - R‖, norm_norm, mul_comm ‖η y‖,
        Real.norm_of_nonneg (hw0 n y)]
      have := hw1 n y hy
      gcongr
    · filter_upwards [hR] with y hy
      exact ((hwl y hy).const_mul _).smul_const _
  have l2 : Tendsto (fun n => ∫ y, (partialDeriv a η y * w n y -
      η y * ((y - R) a * w n y ^ 3)) • u y) atTop (𝓝 (∫ y, (partialDeriv a η y * ‖y - R‖⁻¹ -
        η y * ((y - R) a * ‖y - R‖⁻¹ ^ 3)) • u y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖‖y - R‖⁻¹ • partialDeriv a η y‖ * ‖u y‖ +
        ‖‖y - R‖⁻¹ • η y‖ * ‖‖y - R‖⁻¹ • u y‖) (fun n => ?_)
      (((hηa.hasH1Gradient.hardy isRelative_id R).1.norm.integrable_mul h.memLp.norm).add
        (h.integrable_poles hη R)) (fun n => ?_) ?_
    · refine Continuous.aestronglyMeasurable ?_ |>.smul h.memLp.aestronglyMeasurable
      have h1 := hηa.smooth.continuous
      have h2 := hη.smooth.continuous
      have h3 := (hwc n).continuous
      fun_prop
    · filter_upwards [hR] with y hy
      have h1 := hw1 n y hy
      have h2 : ‖y - R‖ * ‖y - R‖⁻¹ = 1 :=
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
      rw [norm_smul]
      calc _ ≤ (‖partialDeriv a η y‖ * ‖y - R‖⁻¹ +
            ‖η y‖ * (‖y - R‖ * ‖y - R‖⁻¹ ^ 3)) * ‖u y‖ := by
            refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
            rw [norm_mul, norm_mul, norm_mul, norm_pow (w n y), Real.norm_of_nonneg (hw0 n y)]
            have h3 := hw0 n y
            have h4 := PiLp.norm_apply_le (y - R) a
            gcongr
        _ = (‖y - R‖⁻¹ * ‖partialDeriv a η y‖) * ‖u y‖ +
            ((‖y - R‖ * ‖y - R‖⁻¹) * ‖y - R‖⁻¹ * ‖η y‖) * (‖y - R‖⁻¹ * ‖u y‖) := by ring
        _ = _ := by rw [h2, one_mul]; simp only [norm_smul, norm_inv, norm_norm]
    · filter_upwards [hR] with y hy
      exact (((hwl y hy).const_mul _).sub
        ((((hwl y hy).pow 3).const_mul _).const_mul _)).smul_const _
  have h1 := tendsto_nhds_unique (l2.congr key) l1.neg
  rw [h1, neg_neg]

end Pole

variable {mol : Molecule} {b r Z : ℝ} {𝓕 : Frame} {G : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
  {V : R3 → ℝ}

/-- The derivative `∂_ζ ∑ₐ Zₐ / |y - Rₐ|` of the potential. -/
def potentialSlope (𝓕 : Frame) (mol : Molecule) (y : R3) : ℂ :=
  -∑ c, (mol.charge c : ℂ) * (𝓕.ξ (y - mol.position c) * (‖y - mol.position c‖⁻¹ ^ 3 : ℝ))

lemma Molecule.potential_eq_inv (mol : Molecule) (y : R3) :
    mol.potential y = ∑ c, mol.charge c * ‖y - mol.position c‖⁻¹ := by
  simp only [Molecule.potential, dist_eq_norm, div_eq_mul_inv]

lemma HasH1Gradient.integrable_cube (hg : HasH1Gradient G g) {η : R3 → ℝ} (hη : IsTest η) (c : R3)
    (a : Fin 3) : Integrable fun y => (η y * ((y - c) a * ‖y - c‖⁻¹ ^ 3)) • G y := by
  refine (hg.integrable_poles hη c).mono' ?_ ?_
  · have h1 := hη.smooth.continuous.measurable
    exact (by fun_prop : Measurable fun y => η y * ((y - c) a * ‖y - c‖⁻¹ ^ 3)
      ).aestronglyMeasurable.smul hg.memLp.aestronglyMeasurable
  · have hR : ∀ᵐ y : R3, y ≠ c := by simp [ae_iff]
    filter_upwards [hR] with y hy
    have h2 : ‖y - c‖ * ‖y - c‖⁻¹ = 1 :=
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
    rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_inv, norm_norm]
    calc _ ≤ ‖η y‖ * (‖y - c‖ * ‖y - c‖⁻¹ ^ 3) * ‖G y‖ := by
          have := PiLp.norm_apply_le (y - c) a
          gcongr
      _ = ((‖y - c‖ * ‖y - c‖⁻¹) * ‖y - c‖⁻¹ * ‖η y‖) * (‖y - c‖⁻¹ * ‖G y‖) := by ring
      _ = _ := by rw [h2, one_mul]; simp only [norm_smul, norm_inv, norm_norm]

/-- The equation for one partial derivative. -/
theorem IsInLevel.integral_gradient (hu : IsInLevel mol b G) (hg : HasH1Gradient G g)
    {η : R3 → ℝ} (hη : IsTest η) (a : Fin 3) :
    ∫ y, mol.oneElectron η y • g a y = b * (∫ y, η y • g a y) -
      ∑ c, (mol.charge c : ℂ) * ∫ y, (η y * ((y - mol.position c) a *
        ‖y - mol.position c‖⁻¹ ^ 3)) • G y := by
  obtain ⟨c₁, -, hc₁⟩ := exists_isShiftedInverse mol
  obtain ⟨B, hB⟩ := hc₁ c₁ le_rfl
  obtain ⟨g', hg'⟩ := hu.hasH2_of_inverse hB
  have hηa := hη.partialDeriv a
  have hηL : ∀ {f : R3 → ℝ}, IsTest f → MemLp f 2 volume := fun h => h.hasH1Gradient.memLp
  -- the terms with one pole
  have i1 : ∀ {f : R3 → ℝ} {v : R3 → ℂ}, IsTest f → MemLp v 2 volume → ∀ c : R3,
      Integrable fun y => (f y * ‖y - c‖⁻¹) • v y := fun {f v} hf hv c => by
    refine (L2Limit.integrable_smul (hf.hasH1Gradient.hardy isRelative_id c).1 hv).congr
      (ae_of_all _ fun y => ?_)
    simp only [ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm (f y)]
  have i2 := fun c => hg.integrable_cube hη c a
  have hpole : ∀ c : R3, ∫ y, (η y * ‖y - c‖⁻¹) • g a y =
      -((∫ y, (partialDeriv a η y * ‖y - c‖⁻¹) • G y) -
        ∫ y, (η y * ((y - c) a * ‖y - c‖⁻¹ ^ 3)) • G y) := fun c => by
    rw [hg.integral_pole hη c a, ← integral_sub (i1 hηa hg.memLp c) (i2 c)]
    simp only [sub_smul]
  have hpot : ∀ {f : R3 → ℝ} {v : R3 → ℂ}, IsTest f → MemLp v 2 volume →
      Integrable (fun y => (mol.potential y * f y) • v y) ∧
      ∫ y, (mol.potential y * f y) • v y =
        ∑ c, (mol.charge c : ℂ) * ∫ y, (f y * ‖y - mol.position c‖⁻¹) • v y := fun {f v} hf hv => by
    have e1 : ∀ y, (mol.potential y * f y) • v y =
        ∑ c, (mol.charge c : ℂ) * ((f y * ‖y - mol.position c‖⁻¹) • v y) := fun y => by
      rw [mol.potential_eq_inv, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Complex.real_smul]; push_cast; ring
    simp only [e1]
    refine ⟨integrable_finsetSum _ fun c _ => (i1 hf hv _).const_mul _, ?_⟩
    rw [integral_finsetSum _ fun c _ => (i1 hf hv _).const_mul _]
    simp only [integral_const_mul]
  obtain ⟨j1, h1⟩ := hpot hη (hg.memLp_gradient a)
  obtain ⟨j2, h2⟩ := hpot hηa hg.memLp
  have j3 := L2Limit.integrable_smul (hηL hη.laplacian) (hg.memLp_gradient a)
  have j4 := L2Limit.integrable_smul (hηL hηa) hg.memLp
  have h3 := HasH2Laplacian.integral_laplacian_smul ⟨hg, hg'.memLp_laplacian, hg'.weak⟩ hη a
  have h4 : ∫ y, partialDeriv a η y • (-2 * (mol.potential y + b)) • G y =
      (-2 : ℂ) * (∫ y, (mol.potential y * partialDeriv a η y) • G y) +
        (-2 * b : ℂ) * ∫ y, partialDeriv a η y • G y := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j2.const_mul _)
      (j4.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.real_smul]; push_cast; ring
  have h5 : ∫ y, mol.oneElectron η y • g a y =
      (-(1 / 2) : ℂ) * (∫ y, Δ η y • g a y) - ∫ y, (mol.potential y * η y) • g a y := by
    rw [← integral_const_mul, ← integral_sub (j3.const_mul _) j1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Molecule.oneElectron, Complex.real_smul]; push_cast; ring
  rw [h5, h3, h4, h1, h2, hg.weak η hη a]
  simp only [hpole, mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

/-- **The equation for the derivative along `ζ`.** -/
theorem IsInLevel.isWeakSolution_nullDerivative (hu : IsInLevel mol b G)
    (hg : HasH1Gradient G g) : IsWeakSolution mol b (nullDerivative 𝓕 g)
      fun y => potentialSlope 𝓕 mol y * G y := fun η hη => by
  have hop : MemLp (mol.oneElectron η) 2 volume := by simpa using hη.oneElectron_memLp mol 0
  have hηL : MemLp η 2 volume := hη.hasH1Gradient.memLp
  have j1 := fun a => (L2Limit.integrable_smul hop (hg.memLp_gradient a)).const_mul (𝓕.ζ a)
  have j2 := fun a => (L2Limit.integrable_smul hηL (hg.memLp_gradient a)).const_mul (b * 𝓕.ζ a : ℂ)
  have j3 := fun c a => (hg.integrable_cube hη (mol.position c) a).const_mul
    (mol.charge c * 𝓕.ζ a : ℂ)
  have e1 : ∀ y, mol.oneElectron η y • nullDerivative 𝓕 g y =
      ∑ a, 𝓕.ζ a * mol.oneElectron η y • g a y := fun y => by
    rw [nullDerivative, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Complex.real_smul]; ring
  have e2 : ∀ y, η y • (potentialSlope 𝓕 mol y * G y + (b : ℂ) • nullDerivative 𝓕 g y) =
      (∑ a, (b * 𝓕.ζ a : ℂ) * η y • g a y) - ∑ c, ∑ a, (mol.charge c * 𝓕.ζ a : ℂ) *
        ((η y * ((y - mol.position c) a * ‖y - mol.position c‖⁻¹ ^ 3)) • G y) := fun y => by
    rw [potentialSlope, nullDerivative]
    simp only [Frame.ξ, linearForm, Complex.real_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      neg_mul, mul_add, mul_neg]
    rw [neg_add_eq_sub]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
  simp only [e1, e2]
  rw [integral_finsetSum _ fun a _ => j1 a, integral_sub (integrable_finsetSum _ fun a _ => j2 a)
    (integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => j3 c a),
    integral_finsetSum _ fun a _ => j2 a,
    integral_finsetSum _ fun c _ => integrable_finsetSum _ fun a _ => j3 c a]
  simp only [integral_finsetSum _ fun a _ => j3 _ a, integral_const_mul,
    hu.integral_gradient hg hη, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

end MolecularGround
