module

public import MolecularGround.Analysis.DecayScale
public import MolecularGround.Analysis.Multipoles
public import MolecularGround.Analysis.Slices

/-!
# Bounds for averages

An average over the positions `X` of the electrons that leave, against a test function `ζ` and a
singular factor `V(X, y)`, is bounded by the function itself, by the Cauchy–Schwarz inequality in
`X`. The integral of `ζ² V²` is bounded with the derivatives of `ζ` by Hardy's inequality. So no
derivative of the wave function is needed.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Pointwise

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

lemma eLpNorm_two_sq {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    {f : α → F} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  simpa using h

lemma eLpNorm_two_sq_eq_ofReal {α F : Type*} [MeasureSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : α → F} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← toReal_eLpNorm_sq hf, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

lemma ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! h'
  exact absurd h (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero h'))

namespace Division

variable (e : Division n m q)

lemma aestronglyMeasurable_average {ζ : Config m → ℝ} {w : Config n → ℂ} (hζ : Continuous ζ)
    (hw : AEStronglyMeasurable w volume) : AEStronglyMeasurable (e.average ζ w) volume :=
  ((hζ.comp continuous_fst).aestronglyMeasurable.smul
    (e.aestronglyMeasurable_join hw)).prod_swap.integral_prod_right'

/-- **Cauchy–Schwarz for averages.** -/
lemma eLpNorm_average_le {ζ : Config m → ℝ} {V : Config n → ℝ} {u : Config n → ℂ}
    {G : Config q → ℝ} {A : Set (Config m)} (hu : AEStronglyMeasurable u volume)
    (hV : AEStronglyMeasurable V volume) (hζ : Continuous ζ) (hA : MeasurableSet A)
    (hζA : ∀ X ∉ A, ζ X = 0) (hG0 : ∀ y, 0 ≤ G y) (hGc : Continuous G)
    (hG : ∀ᵐ y, eLpNorm (fun X => ζ X * V (e.join X y)) 2 volume ≤ ENNReal.ofReal (G y)) :
    eLpNorm (e.average ζ fun x => V x • u x) 2 volume ≤
      eLpNorm (fun x => G (e.staying x) • u x) 2 (volume.restrict {x | e.leaving x ∈ A}) := by
  have h1 : ∀ᵐ y, ‖e.average ζ (fun x => V x • u x) y‖ₑ ^ 2 ≤
      ∫⁻ X, A.indicator (fun X => ‖G y • u (e.join X y)‖ₑ ^ 2) X := by
    filter_upwards [(e.aestronglyMeasurable_join hu).prodMk_right,
      (e.aestronglyMeasurable_join hV).prodMk_right, hG] with y hy hy' hGy
    have h2 : e.average ζ (fun x => V x • u x) y =
        ∫ X, (ζ X * V (e.join X y)) • A.indicator (fun X => u (e.join X y)) X := by
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      by_cases hX : X ∈ A
      · simp only [Set.indicator_of_mem hX, mul_smul]
      · simp only [hζA X hX, zero_smul, zero_mul]
    have h3 : ‖e.average ζ (fun x => V x • u x) y‖ₑ ≤
        ENNReal.ofReal (G y) * eLpNorm (A.indicator fun X => u (e.join X y)) 2 volume := by
      rw [h2]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (le_of_eq (eLpNorm_one_eq_lintegral_eNorm ((hζ.aestronglyMeasurable.mul hy').smul
        (hy.indicator hA))).symm).trans ?_
      refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        (hζ.aestronglyMeasurable.mul hy') (hy.indicator hA)).trans ?_
      gcongr
      exact hGy
    refine (pow_le_pow_left' h3 2).trans (le_of_eq ?_)
    rw [mul_pow, eLpNorm_two_sq (hy.indicator hA), ← lintegral_const_mul']
    · refine lintegral_congr fun X => ?_
      by_cases hX : X ∈ A
      · simp only [Set.indicator_of_mem hX, eNorm_smul, mul_pow, Real.eNorm_of_nonneg (hG0 y)]
      · simp only [Set.indicator_of_notMem hX, eNorm_zero]
        simp
    · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hS : MeasurableSet {x : Config n | e.leaving x ∈ A} := e.continuous_leaving.measurable hA
  have hw : AEStronglyMeasurable (fun x => G (e.staying x) • u x) volume :=
    (hGc.comp e.continuous_staying).aestronglyMeasurable.smul hu
  have h2 : AEMeasurable (fun x : Config n => {x | e.leaving x ∈ A}.indicator
      (fun x => ‖G (e.staying x) • u x‖ₑ ^ 2) x) volume :=
    (hw.eNorm.pow_const 2).indicator hS
  refine ennreal_le_of_sq_le ?_
  have h3 : AEStronglyMeasurable (e.average ζ fun x => V x • u x) volume :=
    e.aestronglyMeasurable_average hζ (hV.smul hu)
  rw [eLpNorm_two_sq h3, eLpNorm_two_sq hw.restrict,
    ← lintegral_indicator hS, ← e.measurePreserving_join.map_eq,
    lintegral_map' (by rwa [e.measurePreserving_join.map_eq])
      e.measurePreserving_join.aemeasurable, Measure.volume_eq_prod, lintegral_prod_symm]
  · refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
    refine lintegral_congr fun y => lintegral_congr fun X => ?_
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem (by
        change e.leaving _ ∈ A
        rwa [leaving_join]), staying_join]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (by
        change e.leaving _ ∉ A
        rwa [leaving_join])]
  · exact h2.comp_quasiMeasurePreserving e.measurePreserving_join.quasiMeasurePreserving

end Division

/-! ## Test functions and singularities -/

section Singular

variable {ζ : Config m → ℝ}

/-- Hardy's inequality for a test function of the electrons that leave. -/
lemma eLpNorm_mul_inv_le (hζ : IsTest ζ) (i : Fin m) (c : R3) :
    eLpNorm (fun X => ζ X * (1 / ‖pos X i - c‖)) 2 volume ≤
      2 * ∑ p, eLpNorm (partialDeriv p ζ) 2 volume := by
  obtain ⟨h1, h2⟩ := hζ.hasH1Gradient.hardy_nucleus i c
  have h3 : eLpNorm (fun X => ζ X * (1 / ‖pos X i - c‖)) 2 volume =
      eLpNorm (fun X => ‖pos X i - c‖⁻¹ • ζ X) 2 volume :=
    eLpNorm_congr_ae (ae_of_all _ fun X => by simp only [smul_eq_mul, one_div, mul_comm])
  rw [h3]
  refine ennreal_le_of_sq_le ?_
  rw [eLpNorm_two_sq_eq_ofReal h1]
  refine (ENNReal.ofReal_le_ofReal h2).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity,
    mul_pow]
  have h4 : ENNReal.ofReal 4 = 2 ^ 2 := by norm_num
  rw [h4]
  gcongr
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← eLpNorm_two_sq_eq_ofReal (hζ.partialDeriv p).hasH1Gradient.memLp, sq]
  gcongr
  exact Finset.single_le_sum (f := fun p => eLpNorm (partialDeriv p ζ) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ p)

/-- The singularities of the Coulomb energy against a test function. -/
lemma eLpNorm_mul_singular_le (mol : Molecule) (q : ℕ) : ∃ C : NNReal, ∀ (ζ : Config m → ℝ),
    IsTest ζ → ∀ y : Config q, eLpNorm (fun X => ζ X * mol.singular X y) 2 volume ≤
      C * (eLpNorm ζ 2 volume + 2 * ∑ p, eLpNorm (partialDeriv p ζ) 2 volume) := by
  refine ⟨1 + ∑ _i : Fin m, (∑ _j : Fin q, 1 + ∑ _a : Fin mol.numNuclei, 1), fun ζ hζ y => ?_⟩
  set B := eLpNorm ζ 2 volume + 2 * ∑ p, eLpNorm (partialDeriv p ζ) 2 volume with hB
  have hm : ∀ (i : Fin m) (c : R3), AEStronglyMeasurable
      (fun X => ζ X * (1 + 1 / ‖pos X i - c‖)) volume := fun i c => by
    have h1 : Measurable fun X : Config m => 1 + 1 / ‖pos X i - c‖ := by
      have := (continuous_pos (n := m) i).measurable
      fun_prop
    exact hζ.smooth.continuous.aestronglyMeasurable.mul h1.aestronglyMeasurable
  have h1 : ∀ (i : Fin m) (c : R3),
      eLpNorm (fun X => ζ X * (1 + 1 / ‖pos X i - c‖)) 2 volume ≤ B := fun i c => by
    refine (eLpNorm_congr_ae (ae_of_all _ fun X => ?_)).trans_le
      ((eLpNorm_add_le (f := ζ) (g := fun X => ζ X * (1 / ‖pos X i - c‖)) (by norm_num)).trans
        (add_le_add le_rfl (eLpNorm_mul_inv_le hζ i c)))
    simp only [Pi.add_apply]
    ring
  have h2 : (fun X => ζ X * mol.singular X y) = ζ + ∑ i : Fin m,
      ((∑ j, fun X => ζ X * (1 + 1 / ‖pos X i - pos y j‖)) +
        ∑ a, fun X => ζ X * (1 + 1 / ‖pos X i - mol.position a‖)) := by
    ext X
    simp only [Molecule.singular, Finset.sum_apply, Pi.add_apply, Finset.mul_sum, mul_add, mul_one]
  rw [h2]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  push_cast
  rw [add_mul, one_mul]
  refine add_le_add le_self_add ((eLpNorm_sum_le (by norm_num)).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (eLpNorm_add_le (by norm_num)).trans ?_
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  exact add_le_add
    ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun j _ => by simpa using h1 i _))
    ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun a _ => by simpa using h1 i _))

end Singular

/-! ## Dilated test functions -/

section Dilate

variable {𝒞 K : Set (Config m)}

/-- The norm in `L²` of a dilated test function. -/
lemma eLpNorm_dilate_le (h : IsOpenCone 𝒞) (hK : IsCompact K) (b : OpenTest 𝒞) {M : ℝ}
    (hb : ∀ x ∉ K, b x = 0) (hM : ∀ x, ‖b x‖ ≤ M) {l : ℝ} (hl : 0 ≤ l) :
    eLpNorm (OpenTest.dilate h l b) 2 volume ≤ ENNReal.ofReal M * volume K ^ (1 / 2 : ℝ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set d : ℝ := (Fintype.card (Fin m × Fin 3) : ℝ) with hd
  have h1 : ∀ x, ‖OpenTest.dilate h l b x‖ ≤
      ‖(Real.exp l • K).indicator (fun _ => Real.exp (-(d * l)) * M) x‖ := by
    intro x
    rw [OpenTest.dilate_apply]
    by_cases hx : x ∈ Real.exp l • K
    · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, Real.norm_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx, hb, mul_zero]
      refine fun h2 => hx ⟨_, h2, ?_⟩
      simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine (eLpNorm_mono (OpenTest.smooth _).continuous.aestronglyMeasurable h1).trans ?_
  rw [eLpNorm_indicator_const (hK.smul _).measurableSet.nullMeasurableSet (by norm_num)
    (by norm_num),
    Measure.addHaar_smul, Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
  gcongr
  have h2 : |Real.exp l ^ Module.finrank ℝ (Config m)| = Real.exp (d * l) := by
    rw [abs_of_pos (by positivity), finrank_euclideanSpace, ← Real.exp_nat_mul]
  have h3 : ENNReal.ofReal (Real.exp (d * l)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (d * l)) := by
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
      (ENNReal.rpow_one _)
    exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  rw [h2]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- The singularities of the Coulomb energy against a dilated test function. -/
lemma exists_dilate_singular_le (mol : Molecule) (q : ℕ) (h : IsOpenCone 𝒞) (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → DerivBound 1 M a →
      ∀ l ≥ 0, ∀ y : Config q, eLpNorm (fun X => OpenTest.dilate h l a X * mol.singular X y) 2
        volume ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨C, hC⟩ := eLpNorm_mul_singular_le (m := m) mol q
  set v := volume K ^ (1 / 2 : ℝ) with hv
  have hv' : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  set d := Fintype.card (Fin m × Fin 3) with hd
  refine ⟨C * ((1 + 2 * d) * v.toReal), by positivity, fun a M ha hM l hl y => ?_⟩
  have hM0 := hM.nonneg
  have h1 := eLpNorm_dilate_le h hK a ha hM.norm_le hl
  have h2 : ∀ p, eLpNorm (partialDeriv p (OpenTest.dilate h l a)) 2 volume ≤
      ENNReal.ofReal M * v := fun p => by
    have h3 := eLpNorm_dilate_le h hK (OpenTest.deriv 𝒞 p a)
      (partialDeriv_eq_zero_of_notMem hK.isClosed ha p) (hM.2 p).norm_le hl
    refine le_trans (eLpNorm_mono (OpenTest.smooth
      (OpenTest.deriv 𝒞 p (OpenTest.dilate h l a))).continuous.aestronglyMeasurable
      fun x => ?_) h3
    have h4 := congrArg (fun b : OpenTest 𝒞 => b x) (OpenTest.deriv_dilate h l a p)
    simp only [OpenTest.deriv_apply] at h4
    rw [h4]
    change ‖Real.exp (-l) * _‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  refine (hC _ (OpenTest.isTest _) y).trans ?_
  calc (C : ℝ≥0∞) * (eLpNorm (OpenTest.dilate h l a) 2 volume +
        2 * ∑ p, eLpNorm (partialDeriv p (OpenTest.dilate h l a)) 2 volume)
      ≤ C * (ENNReal.ofReal M * v + 2 * ∑ _p : Fin m × Fin 3, ENNReal.ofReal M * v) := by
        gcongr with p
        exact h2 p
    _ = ENNReal.ofReal (C * ((1 + 2 * d) * v.toReal) * M) := by
        rw [Finset.sum_const, Finset.card_univ, ← hd, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hv', ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
        simp only [nsmul_eq_mul, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        ring

end Dilate

/-! ## The size of the averages -/

/-- Over the directions in a compact set `K`, the function `u` is `e^{-D|X|}` up to a power of `|X|`
and with an exponential weight in the electrons that stay. Here `|X|` is about `e^l`. -/
def HasPolynomialBound (e : Division n m q) (D : ℝ) (K : Set (Config m)) (u : Config n → ℂ)
    (w B C : ℝ) : Prop :=
  ∀ l ≥ 0, eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) • u x) 2
    (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K}) ≤ ENNReal.ofReal (C * Real.exp (B * l))

/-- **Bound for averages** with the weight `e^{D|X|} |X|^γ` and a factor `V`. The bound for `V` may
contain a power of `|y|` and the singularities of the Coulomb energy. -/
theorem exists_expNorm_average_le (mol : Molecule) (e : Division n m q) {𝒞 K : Set (Config m)}
    {γ : Config m → ℝ} (h : IsConeExponent 𝒞 γ) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {D w B C₀ : ℝ}
    (hw : 0 < w) {u : Config n → ℂ} (hu : AEStronglyMeasurable u volume)
    (hB : HasPolynomialBound e D K u w B C₀) : ∃ Γ, 0 ≤ Γ ∧ ∀ p : ℕ, ∃ C, 0 ≤ C ∧
      ∀ (V : Config n → ℝ) (A l : ℝ), AEStronglyMeasurable V volume → 0 ≤ A → 0 ≤ l →
        (∀ X ∈ K, ∀ y, |V (e.join (Real.exp l • X) y)| ≤
          A * (1 + ‖y‖) ^ p * mol.singular (Real.exp l • X) y) →
        ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → DerivBound 1 M a →
          expNorm (w / 2) (e.average (OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D)
            (OpenTest.dilate h.cone l a)) fun x => V x • u x) ≤
              ENNReal.ofReal (C * A * M * Real.exp ((B + Γ) * l)) := by
  -- the exponent and the weight on `K`
  obtain ⟨Γ, hΓ⟩ := hK.exists_bound_of_continuousOn (h.smooth.continuousOn.mono hK𝒞)
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn_logPower.continuousOn.mono hK𝒞)
  obtain ⟨C₁, hC₁, h1⟩ := exists_dilate_singular_le mol q h.cone hK
  refine ⟨max Γ 0, le_max_right _ _, fun p => ?_⟩
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp p (κ := w / 2) (half_pos hw)
  refine ⟨Real.exp P * C₁ * (C₂ * Real.exp w) * max C₀ 0, by positivity,
    fun V A l hV hA hl hVb a M ha hM => ?_⟩
  have hM0 := hM.nonneg
  set ζ : OpenTest 𝒞 := OpenTest.mul h.cone.isOpen (h.contDiffOn_expansionWeight D)
    (OpenTest.dilate h.cone l a) with hζ
  have hN : Continuous fun y : Config q => Real.exp (w / 2 * quarticNorm y) :=
    continuous_expWeight _
  let V' : Config n → ℝ := fun x => Real.exp (w / 2 * quarticNorm (e.staying x)) * V x *
    Real.exp (-(D * ‖e.leaving x‖))
  let u' : Config n → ℂ := fun x => Real.exp (D * ‖e.leaving x‖) • u x
  have hcl := e.continuous_leaving
  have hcs := e.continuous_staying
  have hV' : AEStronglyMeasurable V' volume :=
    ((hN.comp hcs).aestronglyMeasurable.mul hV).mul
      (by fun_prop : Continuous fun x => Real.exp (-(D * ‖e.leaving x‖))).aestronglyMeasurable
  have hu' : AEStronglyMeasurable u' volume :=
    (by fun_prop : Continuous fun x => Real.exp (D * ‖e.leaving x‖)).aestronglyMeasurable.smul hu
  have h3 : (fun y => Real.exp (w / 2 * quarticNorm y) • e.average ζ (fun x => V x • u x) y) =
      e.average ζ fun x => V' x • u' x := by
    ext y
    rw [← e.average_smul_staying ζ fun y => Real.exp (w / 2 * quarticNorm y)]
    refine congrArg (e.average ζ · y) (funext fun x => ?_)
    simp only [V', u', smul_smul]
    congr 1
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one]
  let S : Set (Config m) := {X | Real.exp (-l) • X ∈ K}
  have hS : MeasurableSet S := (continuous_const_smul _).measurable hK.measurableSet
  let G : Config q → ℝ := fun y => Real.exp (Γ * l + P) * A * (1 + ‖y‖) ^ p *
    Real.exp (w / 2 * quarticNorm y) * (C₁ * M)
  rw [expNorm, h3]
  refine (e.eLpNorm_average_le (G := G) (A := S) hu' hV' (OpenTest.smooth _).continuous hS
    (fun X hX => ?_) (fun y => by positivity) (by fun_prop) ?_).trans ?_
  · have h4 : OpenTest.dilate h.cone l a X = 0 := by
      rw [OpenTest.dilate_apply, ha _ hX, mul_zero]
    rw [hζ, OpenTest.mul_apply, h4, mul_zero]
  · filter_upwards [(e.aestronglyMeasurable_join hV').prodMk_right] with y hy
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := Real.exp (Γ * l + P) * A * (1 + ‖y‖) ^ p *
      Real.exp (w / 2 * quarticNorm y)) (g := fun X => OpenTest.dilate h.cone l a X *
      mol.singular X y) ?_ (ae_of_all _ fun X => ?_) 2).trans ?_
    · exact (OpenTest.smooth _).continuous.aestronglyMeasurable.mul hy
    · by_cases hX : X ∈ S
      · have h4 : Real.exp l • Real.exp (-l) • X = X := by
          rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
        have h5 := hVb _ hX y
        rw [h4] at h5
        have h6 : logPower γ X ≤ Γ * l + P := by
          have h7 := h.logPower_exp_smul l _ (hK𝒞 hX)
          rw [h4, zero_mul, Real.exp_zero, one_mul] at h7
          have h8 := (Real.le_norm_self _).trans (hP _ hX)
          have h9 := mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hΓ _ hX)) hl
          linarith
        have h7 : 0 ≤ mol.singular X y := by
          unfold Molecule.singular
          positivity
        have h8 : ζ X * V' (e.join X y) = Real.exp (logPower γ X) *
            Real.exp (w / 2 * quarticNorm y) * (OpenTest.dilate h.cone l a X * V (e.join X y)) := by
          simp only [hζ, OpenTest.mul_apply, V', expansionWeight, e.leaving_join, e.staying_join,
            Real.exp_add, Real.exp_neg]
          field_simp
        rw [h8, norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg h7,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (logPower γ X) * Real.exp (w / 2 * quarticNorm y) *
              (‖OpenTest.dilate h.cone l a X‖ * ‖V (e.join X y)‖)
            ≤ Real.exp (Γ * l + P) * Real.exp (w / 2 * quarticNorm y) *
              (‖OpenTest.dilate h.cone l a X‖ * (A * (1 + ‖y‖) ^ p * mol.singular X y)) := by
                gcongr
                exact h5
          _ = _ := by ring
      · have h4 : OpenTest.dilate h.cone l a X = 0 := by
          rw [OpenTest.dilate_apply, ha _ hX, mul_zero]
        rw [hζ, OpenTest.mul_apply, h4, mul_zero, zero_mul, norm_zero]
        positivity
    · refine (mul_le_mul_right (h1 a M ha hM l hl y) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
  · have h4 : ∀ x, ‖G (e.staying x) • u' x‖ ≤
        (Real.exp (Γ * l + P) * A * (C₁ * M) * (C₂ * Real.exp w)) *
          ‖Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) • u x‖ := fun x => by
      set t := ‖e.staying x‖ with ht
      have ht0 : 0 ≤ t := norm_nonneg _
      have h5 := h2 (1 + t) (by positivity)
      have h6 : Real.exp (w / 2 * quarticNorm (e.staying x)) ≤ Real.exp (w / 2 * (1 + t)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (quarticNorm_le _) (by positivity))
      have h7 : (1 + t) ^ p * Real.exp (w / 2 * quarticNorm (e.staying x)) ≤
          C₂ * Real.exp w * Real.exp (w * t) := by
        refine (mul_le_mul h5 h6 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      simp only [u', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (show 0 ≤ G (e.staying x) by positivity)]
      rw [Real.exp_add (D * ‖e.leaving x‖)]
      calc G (e.staying x) * (Real.exp (D * ‖e.leaving x‖) * ‖u x‖)
          = Real.exp (Γ * l + P) * A * (C₁ * M) * (Real.exp (D * ‖e.leaving x‖) * ‖u x‖) *
            ((1 + t) ^ p * Real.exp (w / 2 * quarticNorm (e.staying x))) := by
              simp only [G]; ring
        _ ≤ Real.exp (Γ * l + P) * A * (C₁ * M) * (Real.exp (D * ‖e.leaving x‖) * ‖u x‖) *
            (C₂ * Real.exp w * Real.exp (w * t)) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ h4) 2).trans ?_
    · exact ((by fun_prop : Continuous fun x => G (e.staying x)).aestronglyMeasurable.smul
        hu').restrict
    refine (mul_le_mul_right (hB l hl) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : Real.exp (Γ * l) ≤ Real.exp (max Γ 0 * l) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
    calc Real.exp (Γ * l + P) * A * (C₁ * M) * (C₂ * Real.exp w) * (C₀ * Real.exp (B * l))
        ≤ Real.exp (Γ * l + P) * A * (C₁ * M) * (C₂ * Real.exp w) *
          (max C₀ 0 * Real.exp (B * l)) := by gcongr; exact le_max_left _ _
      _ = Real.exp P * C₁ * (C₂ * Real.exp w) * max C₀ 0 * A * M * Real.exp (B * l) *
          Real.exp (Γ * l) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp P * C₁ * (C₂ * Real.exp w) * max C₀ 0 * A * M * Real.exp (B * l) *
          Real.exp (max Γ 0 * l) := by gcongr
      _ = _ := by rw [add_mul, Real.exp_add]; ring

end MolecularGround
