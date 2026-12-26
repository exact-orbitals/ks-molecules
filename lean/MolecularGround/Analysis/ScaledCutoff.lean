module

public import MolecularGround.Analysis.ConeWeight
public import MolecularGround.Analysis.CutoffGradient
public import MolecularGround.Analysis.PatchSource
public import MolecularGround.Analysis.ConeTests
public import MolecularGround.Analysis.LeavingRotations

/-!
# Cutoffs on a large scale

For a test function `Φ` that is zero near `X = 0`, the cutoff `Φ(e^{-l} x)` changes the equation of
`u` only by a term of the order `e^{-l}`, with the weight `e^{D|X|}` (`exists_scaled_cutoff`).
-/

open MeasureTheory Filter Topology Laplacian
open scoped ContDiff ENNReal NNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The norm of a function that is zero outside a set. -/
lemma eLpNorm_le_mul_restrict {f g : Config n → ℂ} {T : Set (Config n)} (hT : MeasurableSet T)
    (hf : AEStronglyMeasurable f volume) {c : ℝ} (h1 : ∀ x ∈ T, ‖f x‖ ≤ c * ‖g x‖)
    (h0 : ∀ x ∉ T, f x = 0) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal c * eLpNorm g 2 (volume.restrict T) := by
  have h2 : T.indicator f = f := by
    funext x
    by_cases hx : x ∈ T
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, h0 x hx]
  rw [← h2, eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.restrict ?_ 2
  filter_upwards [ae_restrict_mem hT] with x hx using h1 x hx

lemma contDiffOn_expLeaving (e : Division n m q) (D : ℝ) :
    ContDiffOn ℝ ∞ (fun x : Config n => Real.exp (D * ‖e.leaving x‖)) {x | e.leaving x ≠ 0} :=
  fun x hx => ((contDiffAt_const.mul ((contDiffAt_norm ℝ (show e.leavingL x ≠ 0 from hx)).comp x
    e.leavingL.contDiff.contDiffAt)).exp).contDiffWithinAt

/-- The derivatives of the weight. -/
lemma abs_partialDeriv_expLeaving_le (e : Division n m q) (D : ℝ) (i : Fin n × Fin 3)
    {x : Config n} (hx : e.leaving x ≠ 0) :
    |partialDeriv i (fun x => Real.exp (D * ‖e.leaving x‖)) x| ≤
      |D| * Real.exp (D * ‖e.leaving x‖) := by
  have h1 : HasFDerivAt (fun x : Config n => ‖e.leaving x‖)
      ((fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)).comp e.leavingL) x :=
    (((contDiffAt_norm ℝ hx).differentiableAt (n := ∞) (by simp)).hasFDerivAt).comp x
      e.leavingL.hasFDerivAt
  rw [partialDeriv, ((h1.const_mul D).exp).fderiv]
  have h2 : |fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)
      (e.leaving (EuclideanSpace.single i 1))| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h3 : ‖fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := Config m))
        (x₀ := e.leaving x)
    have h4 : ‖e.leaving (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
      (norm_leaving_le e _).trans (by simp)
    exact (mul_le_mul h3 h4 (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  change |Real.exp (D * ‖e.leaving x‖) • (D • fderiv ℝ (fun X : Config m => ‖X‖) (e.leaving x)
    (e.leaving (EuclideanSpace.single i 1)))| ≤ _
  rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg D) h2) (Real.exp_pos _).le

/-- **A cutoff on the scale `e^l`.** -/
theorem exists_scaled_cutoff (mol : Molecule) (e : Division n m q) (E D : ℝ) {Φ : Config n → ℝ}
    (hΦ : IsTest Φ) (h0 : ∀ x ∈ tsupport Φ, e.leaving x ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ l ≥ 0,
      ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) (lu : Config n → ℂ),
        HasH2Laplacian u g lu → ∀ M, 0 ≤ M →
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • u x) 2
          (volume.restrict {x | Real.exp (-l) • x ∈ tsupport Φ}) ≤ ENNReal.ofReal M →
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • mol.shifted E u lu x) 2
          (volume.restrict {x | Real.exp (-l) • x ∈ tsupport Φ}) ≤ ENNReal.ofReal M →
        ∃ gv lv, HasH2Laplacian (fun x => Φ (Real.exp (-l) • x) • u x) gv lv ∧
          eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) •
            (mol.shifted E (fun x => Φ (Real.exp (-l) • x) • u x) lv x -
              Φ (Real.exp (-l) • x) • mol.shifted E u lu x)) 2 volume ≤
                ENNReal.ofReal (C * Real.exp (-l) * M) := by
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_smul_gradient_le mol n E
  -- Bounds for the derivatives.
  obtain ⟨M₀, hM₀⟩ := OpenTest.exists_derivBound 2
    (⟨Φ, hΦ, Set.subset_univ _⟩ : OpenTest (Set.univ : Set (Config n)))
  have hM0 : 0 ≤ M₀ := hM₀.nonneg
  have b0 : ∀ x, |Φ x| ≤ M₀ := fun x => hM₀.1.1 x
  have b1 : ∀ i x, |partialDeriv i Φ x| ≤ M₀ := fun i x => (hM₀.2 i).1 x
  have b2 : ∀ i j x, |partialDeriv j (partialDeriv i Φ) x| ≤ M₀ := fun i j x => (hM₀.2 i).2 j x
  set N : ℝ := (Fintype.card (Fin n × Fin 3) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have b3 : ∀ x, |Δ Φ x| ≤ N * M₀ := fun x => by
    rw [laplacian_eq_sum_partialDeriv hΦ.smooth]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b2 i i x).trans ?_)
    simp [hN]
  have t1 : ∀ i, ∀ x ∉ tsupport Φ, partialDeriv i Φ x = 0 := fun i =>
    fun x hx => partialDeriv_eq_zero_of_notMem_tsupport hx i
  have t2 : ∀ x ∉ tsupport Φ, Δ Φ x = 0 := fun x hx =>
    laplacian_eq_zero_of_notMem_tsupport hx
  refine ⟨N * (C₀ * (M₀ * (1 + |D|) + M₀)) + N * M₀, by positivity,
    fun l hl u g lu h M hM hu hf => ?_⟩
  set r := Real.exp (-l) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set T : Set (Config n) := {x | r • x ∈ tsupport Φ} with hT
  have hTc : IsClosed T := (isClosed_tsupport Φ).preimage (continuous_const_smul r)
  have hT𝒞 : T ⊆ {x | e.leaving x ≠ 0} := fun x hx h1 => h0 _ hx (by
    change e.leavingL (r • x) = 0
    rw [map_smul, e.leavingL_apply, h1, smul_zero])
  have h𝒞 : IsOpen {x : Config n | e.leaving x ≠ 0} :=
    isOpen_compl_singleton.preimage e.continuous_leaving
  have hs : ContDiff ℝ ∞ fun x => Φ (r • x) := contDiff_comp_smul hΦ.smooth r
  have d1 : ∀ i x, partialDeriv i (fun x => Φ (r • x)) x = r * partialDeriv i Φ (r • x) :=
    fun i x => congrFun (partialDeriv_comp_smul_fun r Φ i) x
  have d2 : ∀ x, Δ (fun x => Φ (r • x)) x = r ^ 2 * Δ Φ (r • x) := fun x =>
    congrFun (laplacian_comp_smul hΦ.smooth r) x
  have hrM : ∀ {a B : ℝ}, |a| ≤ B → |r * a| ≤ B := fun {a B} ha => by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_left (abs_nonneg a) hr1).trans ha
  have hv := h.smul_of_bounded hs (C := M₀ + N * M₀)
    (fun x => (b0 _).trans (le_add_of_nonneg_right (by positivity)))
    (fun i x => by
      rw [d1]
      exact (hrM (b1 i _)).trans (le_add_of_nonneg_right (by positivity)))
    (fun x => by
      rw [d2, pow_two, mul_assoc]
      exact (hrM (hrM (b3 _))).trans (le_add_of_nonneg_left hM0))
  refine ⟨_, _, hv, ?_⟩
  -- The gradient under the cutoff.
  set W : Config n → ℝ := fun x => Real.exp (D * ‖e.leaving x‖) with hW
  have hW0 : ∀ x, 0 < W x := fun x => Real.exp_pos _
  have mW : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)
  let a : Fin n × Fin 3 → Config n → ℝ := fun i x => W x • partialDeriv i Φ (r • x)
  have ha0 : ∀ i, ∀ x ∉ T, partialDeriv i Φ (r • x) = 0 := fun i x hx => t1 i _ hx
  have hsi : ∀ i, ContDiff ℝ ∞ fun x => partialDeriv i Φ (r • x) := fun i =>
    contDiff_comp_smul (contDiff_partialDeriv hΦ.smooth i) r
  have ha : ∀ i, ContDiff ℝ ∞ (a i) := fun i =>
    contDiff_smul_of_support h𝒞 (contDiffOn_expLeaving e D) hTc hT𝒞 (hsi i) (ha0 i)
  let s : Config n → ℝ := T.indicator fun x => M₀ * (1 + |D|) * W x
  have hs1 : ∀ i x, |a i x| ≤ s x := fun i x => by
    by_cases hx : x ∈ T
    · change |W x * partialDeriv i Φ (r • x)| ≤ T.indicator _ x
      rw [Set.indicator_of_mem hx, abs_mul, abs_of_pos (hW0 x), mul_comm]
      refine mul_le_mul_of_nonneg_right ((b1 i _).trans ?_) (hW0 x).le
      nlinarith [abs_nonneg D]
    · change |W x * partialDeriv i Φ (r • x)| ≤ T.indicator _ x
      rw [Set.indicator_of_notMem hx, ha0 i x hx, mul_zero, abs_zero]
  have hs2 : ∀ i j x, |partialDeriv j (a i) x| ≤ s x := fun i j x => by
    have h1 : partialDeriv j (a i) x = _ := partialDeriv_smul_of_support h𝒞
      (contDiffOn_expLeaving e D) hTc hT𝒞 (hsi i) (ha0 i) j x
    rw [h1]
    by_cases hx : x ∈ T
    · change _ ≤ T.indicator _ x
      rw [Set.indicator_of_mem hx, partialDeriv_comp_smul_fun]
      refine (abs_add_le _ _).trans ?_
      rw [smul_eq_mul, smul_eq_mul, abs_mul (Real.exp _), abs_mul (partialDeriv j _ x),
        abs_of_pos (Real.exp_pos _)]
      have h2 := mul_le_mul_of_nonneg_left (hrM (b2 i j (r • x))) (hW0 x).le
      have h3 := mul_le_mul (abs_partialDeriv_expLeaving_le e D j (hT𝒞 hx)) (b1 i (r • x))
        (abs_nonneg _) (by positivity)
      refine (add_le_add h2 h3).trans (le_of_eq ?_)
      simp only [hW]
      ring
    · change _ ≤ T.indicator _ x
      rw [Set.indicator_of_notMem hx, ha0 i x hx, smul_zero, add_zero,
        partialDeriv_eq_zero_of_notMem hTc (ha0 i) j x hx, smul_zero, abs_zero]
  have mu : AEStronglyMeasurable u volume := h.hasH1Gradient.memLp.aestronglyMeasurable
  have ms : AEStronglyMeasurable (fun x => s x • u x) volume :=
    ((continuous_const.mul mW).measurable.indicator hTc.measurableSet).aestronglyMeasurable.smul mu
  have hsu : eLpNorm (fun x => s x • u x) 2 volume ≤ ENNReal.ofReal (M₀ * (1 + |D|) * M) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm_le_mul_restrict (g := fun x => W x • u x) hTc.measurableSet ms
      (fun x hx => ?_) fun x hx => ?_).trans (mul_le_mul_right hu _)
    · have h1 : s x = M₀ * (1 + |D|) * W x := Set.indicator_of_mem hx _
      rw [h1, mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    · have h1 : s x = 0 := Set.indicator_of_notMem hx _
      rw [h1, zero_smul]
  have mf : AEStronglyMeasurable (mol.shifted E u lu) volume :=
    h.memLp_shifted.aestronglyMeasurable
  have haf : ∀ i, eLpNorm (fun x => a i x • mol.shifted E u lu x) 2 volume ≤
      ENNReal.ofReal (M₀ * M) := fun i => by
    rw [ENNReal.ofReal_mul hM0]
    refine (eLpNorm_le_mul_restrict (g := fun x => W x • mol.shifted E u lu x) hTc.measurableSet
      ((ha i).continuous.aestronglyMeasurable.smul mf) (fun x hx => ?_) fun x hx => ?_).trans
        (mul_le_mul_right hf _)
    · change ‖(W x * partialDeriv i Φ (r • x)) • mol.shifted E u lu x‖ ≤ _
      rw [mul_comm (W x), mul_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (b1 i _) (norm_nonneg _)
    · change (W x * partialDeriv i Φ (r • x)) • mol.shifted E u lu x = 0
      rw [ha0 i x hx, mul_zero, zero_smul]
  have hag : ∀ i, eLpNorm (fun x => r • (a i x • g i x)) 2 volume ≤
      ENNReal.ofReal (r * (C₀ * (M₀ * (1 + |D|) * M + M₀ * M))) := fun i => by
    have h1 := (hC₀ u lu g h (a i) s (ha i) (hs1 i) (hs2 i) i).trans
      (mul_le_mul_right (add_le_add hsu (haf i)) _)
    have h2 : eLpNorm (fun x => r • (a i x • g i x)) 2 volume =
        ENNReal.ofReal r * eLpNorm (fun x => a i x • g i x) 2 volume := by
      rw [show (fun x => r • (a i x • g i x)) = r • fun x => a i x • g i x from rfl,
        eLpNorm_const_smul, Real.eNorm_eq_ofReal hr0.le]
    rw [h2, ENNReal.ofReal_mul hr0.le, ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_right h1 _
  have mg : ∀ i, AEStronglyMeasurable (fun x => r • (a i x • g i x)) volume := fun i =>
    ((ha i).continuous.aestronglyMeasurable.smul
      (h.hasH1Gradient.memLp_gradient i).aestronglyMeasurable).const_smul r
  have ml : AEStronglyMeasurable (fun x => (1 / 2 * (r ^ 2 * Δ Φ (r • x)) * W x) • u x) volume :=
    (((continuous_const.mul (continuous_const.mul ((contDiff_laplacian hΦ.smooth).continuous.comp
      (continuous_const_smul r)))).mul mW).aestronglyMeasurable).smul mu
  have hlu : eLpNorm (fun x => (1 / 2 * (r ^ 2 * Δ Φ (r • x)) * W x) • u x) 2 volume ≤
      ENNReal.ofReal (r * (N * M₀) * M) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (eLpNorm_le_mul_restrict (g := fun x => W x • u x) hTc.measurableSet ml
      (fun x hx => ?_) fun x hx => ?_).trans (mul_le_mul_right hu _)
    · rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < 1 / 2), abs_of_pos (by positivity : 0 < r ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left (b3 (r • x)) hr0.le
      have h2 := abs_nonneg (Δ Φ (r • x))
      nlinarith [mul_nonneg hr0.le h2, mul_le_mul_of_nonneg_right hr1 (mul_nonneg hr0.le h2)]
    · rw [t2 _ hx, mul_zero, mul_zero, zero_mul, zero_smul]
  have key : (fun x => W x • (mol.shifted E (fun x => Φ (r • x) • u x) (fun x => Φ (r • x) • lu x +
      (2 : ℝ) • ∑ i, partialDeriv i (fun x => Φ (r • x)) x • g i x + Δ (fun x => Φ (r • x)) x • u x)
        x - Φ (r • x) • mol.shifted E u lu x)) = fun x => -((∑ i, r • (a i x • g i x)) +
          (1 / 2 * (r ^ 2 * Δ Φ (r • x)) * W x) • u x) := by
    funext x
    have h1 : ∑ i, r • (a i x • g i x) =
        W x • ∑ i, partialDeriv i (fun x => Φ (r • x)) x • g i x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d1]
      change r • ((W x * partialDeriv i Φ (r • x)) • g i x) = _
      rw [smul_smul, smul_smul]
      ring_nf
    rw [h1, ← d2, Molecule.shifted, Molecule.shifted]
    module
  rw [key, show (fun x => -((∑ i, r • (a i x • g i x)) + (1 / 2 * (r ^ 2 * Δ Φ (r • x)) * W x) •
    u x)) = -fun x => ((∑ i, r • (a i x • g i x)) + (1 / 2 * (r ^ 2 * Δ Φ (r • x)) * W x) • u x)
      from rfl, eLpNorm_neg]
  refine (eLpNorm_add_le one_le_two).trans ?_
  have h1 : eLpNorm (fun x => ∑ i, r • (a i x • g i x)) 2 volume ≤
      ENNReal.ofReal (N * (r * (C₀ * (M₀ * (1 + |D|) * M + M₀ * M)))) := by
    rw [show (fun x => ∑ i, r • (a i x • g i x)) = ∑ i, fun x => r • (a i x • g i x) from
      funext fun x => by simp only [Finset.sum_apply]]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun i _ => hag i).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hN, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    rfl
  refine (add_le_add h1 hlu).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **A solution under a cutoff on the scale `e^l`.** -/
theorem exists_scaled_solution (mol : Molecule) (e : Division n m q) (E D : ℝ) {Φ : Config n → ℝ}
    (hΦ : IsTest Φ) (h0 : ∀ x ∈ tsupport Φ, e.leaving x ≠ 0) : ∃ C, 0 ≤ C ∧ ∀ l ≥ 0,
      ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ) (lu : Config n → ℂ),
        HasH2Laplacian u g lu → ∀ M, 0 ≤ M →
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • u x) 2
          (volume.restrict {x | Real.exp (-l) • x ∈ tsupport Φ}) ≤ ENNReal.ofReal M →
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • mol.shifted E u lu x) 2
          (volume.restrict {x | Real.exp (-l) • x ∈ tsupport Φ}) ≤
            ENNReal.ofReal (Real.exp (-l) * M) →
        ∃ gv lv, HasH2Laplacian (fun x => Φ (Real.exp (-l) • x) • u x) gv lv ∧
          eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) • Φ (Real.exp (-l) • x) • u x) 2 volume ≤
            ENNReal.ofReal (C * M) ∧
          eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖) •
            mol.shifted E (fun x => Φ (Real.exp (-l) • x) • u x) lv x) 2 volume ≤
              ENNReal.ofReal (C * (Real.exp (-l) * M)) := by
  obtain ⟨CS, hCS, hscale⟩ := exists_scaled_cutoff mol e E D hΦ h0
  obtain ⟨MΦ, hMΦ⟩ := OpenTest.exists_derivBound 0
    (⟨Φ, hΦ, Set.subset_univ _⟩ : OpenTest (Set.univ : Set (Config n)))
  have hMΦ0 : 0 ≤ MΦ := hMΦ.nonneg
  have hΦb : ∀ x, |Φ x| ≤ MΦ := hMΦ
  refine ⟨CS + MΦ, by positivity, fun l hl u g lu hu M hM hWu hWf => ?_⟩
  have hr1 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨gv, lv, hv, hvs⟩ := hscale l hl u g lu hu M hM hWu
    (hWf.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hM hr1)))
  set W : Config n → ℝ := fun x => Real.exp (D * ‖e.leaving x‖) with hW
  set T : Set (Config n) := {x | Real.exp (-l) • x ∈ tsupport Φ} with hT
  have mW : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)
  have mΦ : Continuous fun x : Config n => Φ (Real.exp (-l) • x) :=
    hΦ.smooth.continuous.comp (continuous_const_smul _)
  have hTm : MeasurableSet T :=
    ((isClosed_tsupport Φ).preimage (continuous_const_smul (Real.exp (-l)))).measurableSet
  have hcut : ∀ {f : Config n → ℂ} {M : ℝ}, AEStronglyMeasurable f volume → 0 ≤ M →
      eLpNorm (fun x => W x • f x) 2 (volume.restrict T) ≤ ENNReal.ofReal M →
      eLpNorm (fun x => W x • Φ (Real.exp (-l) • x) • f x) 2 volume ≤
        ENNReal.ofReal (MΦ * M) := fun {f M} hf hM h1 => by
    have h2 : AEStronglyMeasurable (fun x => W x • Φ (Real.exp (-l) • x) • f x) volume :=
      mW.aestronglyMeasurable.smul (mΦ.aestronglyMeasurable.smul hf)
    rw [ENNReal.ofReal_mul hMΦ0]
    refine (eLpNorm_le_mul_restrict (g := fun x => W x • f x) hTm h2 (fun x _ => ?_)
      fun x hx => ?_).trans (mul_le_mul_right h1 _)
    · rw [smul_comm, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hΦb _) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport (show Real.exp (-l) • x ∉ tsupport Φ from hx),
        zero_smul, smul_zero]
  refine ⟨gv, lv, hv, ?_, ?_⟩
  · refine (hcut hu.hasH1Gradient.memLp.aestronglyMeasurable hM hWu).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCS) hM
  · set v : Config n → ℂ := fun x => Φ (Real.exp (-l) • x) • u x with hvdef
    have h1 : (fun x => W x • mol.shifted E v lv x) =
        (fun x => W x • (mol.shifted E v lv x - Φ (Real.exp (-l) • x) • mol.shifted E u lu x)) +
          fun x => W x • Φ (Real.exp (-l) • x) • mol.shifted E u lu x := by
      funext x
      rw [Pi.add_apply, ← smul_add, sub_add_cancel]
    rw [h1]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add hvs (hcut
      hu.memLp_shifted.aestronglyMeasurable (by positivity) hWf)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end MolecularGround
