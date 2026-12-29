module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Fractional.SectorCompactCore
public import MolecularGround.Analysis.FormDensity
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Form bounds for the potential classes used in the fractional trimer. -/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private lemma l2Limit_comp_oneConfig {u : ℕ → Config 1 → ℂ} {f : Config 1 → ℂ}
    (h : L2Limit Set.univ u f) :
    L2Limit Set.univ (fun k x => u k (oneConfig x)) (fun x => f (oneConfig x)) := by
  refine L2Limit.of_integral_sq_sub (fun k => (h.memLp k).comp_measurePreserving oneConfig.measurePreserving)
    (h.memLp_limit.comp_measurePreserving oneConfig.measurePreserving) (h.tendsto_integral_sq_sub.congr ?_)
  intro k
  exact (oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding
    (fun y => ‖u k y - f y‖ ^ 2)).symm

private lemma partialDeriv_comp_oneConfig_complex {u : Config 1 → ℂ}
    (hu : ContDiff ℝ ∞ u) (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => u (oneConfig y)) x = partialDeriv (0, i) u (oneConfig x) := by
  have h := ((hu.differentiable (by simp) (oneConfig x)).hasFDerivAt.comp x
    oneConfig.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  change partialDeriv i (u ∘ oneConfig) x = _
  rw [partialDeriv, h.fderiv, partialDeriv]
  change fderiv ℝ u (oneConfig x) (oneConfig (EuclideanSpace.single i 1)) = _
  rw [EuclideanSpace.piLpCongrLeft_single]
  rfl

private lemma exists_R3_smoothCompact_H1_approx {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (h : HasH1Gradient f g) :
    ∃ u : ℕ → R3 → ℂ, (∀ k, IsTest (u k)) ∧ L2Limit Set.univ u f ∧
      ∀ a, L2Limit Set.univ (fun k => partialDeriv a (u k)) (g a) := by
  let h₁ := h.reindex oneCoord.symm
  have hh : HasH1Gradient (fun x : Config 1 => f (oneConfig.symm x))
      (fun p x => g p.2 (oneConfig.symm x)) := by
    have he (p : Fin 1 × Fin 3) : oneCoord.symm p = p.2 := rfl
    simpa only [oneConfig, LinearIsometryEquiv.piLpCongrLeft_symm, he] using h₁
  let mol : Molecule := ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun a => a.elim0⟩
  let s : State mol 1 := State.of (fun _ x => f (oneConfig.symm x))
    (fun _ p x => g p.2 (oneConfig.symm x)) (fun _ => hh)
    (fun π _ => ae_of_all _ fun x => by
      rw [Subsingleton.elim π 1]
      simp [permute, Equiv.Perm.sign_one])
  obtain ⟨v, hv, _, hvL, hvD⟩ := State.exists_smoothCompact_l2Limit s
  let σ : Spins 1 := fun _ => 0
  refine ⟨fun k x => v k σ (oneConfig x), fun k => ⟨(hv k σ).smooth.comp oneConfig.contDiff,
    (hv k σ).compact.comp_homeomorph oneConfig.toHomeomorph⟩, ?_, fun a => ?_⟩
  · simpa only [s, State.of, LinearIsometryEquiv.symm_apply_apply] using
      l2Limit_comp_oneConfig (hvL σ)
  · have hder (k) : partialDeriv a (fun x => v k σ (oneConfig x)) =
        fun x => partialDeriv (0, a) (v k σ) (oneConfig x) :=
      funext (partialDeriv_comp_oneConfig_complex (hv k σ).smooth a)
    simpa only [hder, s, State.of, LinearIsometryEquiv.symm_apply_apply] using
      l2Limit_comp_oneConfig (hvD σ (0, a))

private lemma norm_fderiv_complex_le_sum (u : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ u x‖ ≤ ∑ i, ‖partialDeriv i u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have h : fderiv ℝ u x v = ∑ i, v i • partialDeriv i u x := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [partialDeriv]
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

private lemma norm_fderiv_complex_sq_le (u : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ u x‖ ^ 2 ≤ 3 * ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_complex_le_sum u x) 2).trans ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖partialDeriv 0 u x‖ - ‖partialDeriv 1 u x‖),
    sq_nonneg (‖partialDeriv 0 u x‖ - ‖partialDeriv 2 u x‖),
    sq_nonneg (‖partialDeriv 1 u x‖ - ‖partialDeriv 2 u x‖)]

/-- The endpoint three-dimensional Sobolev estimate on the complex test core. -/
theorem exists_sobolevSix_test_bound :
    ∃ C > (0 : ℝ), ∀ {u : R3 → ℂ}, IsTest u →
      (eLpNorm u 6 volume).toReal ^ 2 ≤ C * ∫ x, ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
  let S := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R3) 2
  refine ⟨3 * (S : ℝ) ^ 2 + 1, by positivity, fun {u} hu => ?_⟩
  have hdim : Module.finrank ℝ R3 = 3 := by simp [finrank_euclideanSpace]
  have hSix : eLpNorm u 6 volume ≤ (S : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by
    apply eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0))
      (hu.smooth.of_le (by simp)) hu.compact (by norm_num)
    · rw [hdim]; decide
    · rw [hdim]; norm_num
  have hmeas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
  have hDp : MemLp (fderiv ℝ u) 2 volume := by
    refine (memLp_finsetSum Finset.univ fun i _ =>
      ((hu.partialDeriv i).memLp).norm).mono hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (partialDeriv i u x))]
    exact norm_fderiv_complex_le_sum u x
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hDp.eLpNorm_ne_top) hSix
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hle
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  have hDpSq := toReal_eLpNorm_sq hDp.norm
  simp only [eLpNorm_norm _ hmeas, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hDpSq
  rw [mul_pow, hDpSq] at hsq
  have hint : (∫ x, ‖fderiv ℝ u x‖ ^ 2) ≤ 3 * ∫ x, ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (hDp.integrable_norm_pow two_ne_zero)
      ((integrable_finsetSum _ fun i _ => (hu.hasH1Gradient.memLp_gradient i).integrable_norm_pow two_ne_zero).const_mul _)
      (norm_fderiv_complex_sq_le u)
  refine hsq.trans ((mul_le_mul_of_nonneg_left hint (sq_nonneg _)).trans ?_)
  have hnonneg : 0 ≤ ∫ x, ∑ i, ‖partialDeriv i u x‖ ^ 2 := by positivity
  nlinarith only [hnonneg]


/-- A bound for the absolute potential on the smooth test core extends
to all complex Sobolev functions, including integrability of the form. -/
theorem potential_form_bound_of_test_bound {v : R3 → ℝ} (hv : AEStronglyMeasurable v volume)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hTest : ∀ {u : R3 → ℂ}, IsTest u →
      Integrable (fun x => |v x| * ‖u x‖ ^ 2) ∧
      (∫ x, |v x| * ‖u x‖ ^ 2) ≤ ε * (∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) +
        C * (∫ x, ‖u x‖ ^ 2))
    {f : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hf : HasH1Gradient f g) :
    Integrable (fun x => |v x| * ‖f x‖ ^ 2) ∧
      (∫ x, |v x| * ‖f x‖ ^ 2) ≤ ε * (∫ x, ∑ a, ‖g a x‖ ^ 2) + C * (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨u, hu, huL, huD⟩ := exists_R3_smoothCompact_H1_approx hf
  obtain ⟨φ, hφ, hφae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero huL.tendsto).exists_seq_tendsto_ae
  have hva : AEStronglyMeasurable (fun x => |v x|) volume := by
    simpa only [Real.norm_eq_abs] using hv.norm
  let G (k : ℕ) (x : R3) := |v x| * ‖u (φ k) x‖ ^ 2
  let F (x : R3) := |v x| * ‖f x‖ ^ 2
  let A (k : ℕ) := ε * (∫ x, ∑ a, ‖partialDeriv a (u (φ k)) x‖ ^ 2) + C * (∫ x, ‖u (φ k) x‖ ^ 2)
  let B := ε * (∫ x, ∑ a, ‖g a x‖ ^ 2) + C * (∫ x, ‖f x‖ ^ 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hLim : Tendsto A atTop (𝓝 B) := by
    have hd := (tendsto_finsetSum Finset.univ fun a _ => (huD a).tendsto_integral_sq).comp
      hφ.tendsto_atTop
    have hd' : Tendsto (fun k => ∫ x, ∑ a, ‖partialDeriv a (u (φ k)) x‖ ^ 2) atTop
        (𝓝 (∫ x, ∑ a, ‖g a x‖ ^ 2)) := by
      simp_rw [integral_finsetSum _ fun a _ => (hf.memLp_gradient a).integrable_norm_pow two_ne_zero]
      refine hd.congr fun k => ?_
      rw [integral_finsetSum _ fun a _ => ((hu (φ k)).hasH1Gradient.memLp_gradient a).integrable_norm_pow two_ne_zero]
      rfl
    exact (hd'.const_mul ε).add ((huL.tendsto_integral_sq.comp hφ.tendsto_atTop).const_mul C)
  have hpoint : ∀ᵐ x, Tendsto (fun k => ENNReal.ofReal (G k x)) atTop (𝓝 (ENNReal.ofReal (F x))) :=
    hφae.mono fun x hx => ENNReal.tendsto_ofReal ((hx.norm.pow 2).const_mul |v x|)
  have hG (k : ℕ) : AEStronglyMeasurable (G k) volume :=
    hva.mul (((hu (φ k)).smooth.continuous.norm.pow 2).aestronglyMeasurable)
  have hnG (k : ℕ) : 0 ≤ᵐ[volume] G k := ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hnF : 0 ≤ᵐ[volume] F := ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hineq : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, liminf (fun k => ENNReal.ofReal (G k x)) atTop :=
        lintegral_congr_ae (hpoint.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (G k x)) atTop :=
        lintegral_liminf_le' (fun k => (hG k).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun k => ENNReal.ofReal (A k)) atTop := by
        refine Filter.liminf_le_liminf (.of_forall fun k => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hTest (hu (φ k))).1 (hnG k)]
        exact ENNReal.ofReal_le_ofReal (hTest (hu (φ k))).2
      _ = _ := (ENNReal.tendsto_ofReal hLim).liminf_eq
  have hF : Integrable F :=
    ⟨hva.mul (hf.memLp.aestronglyMeasurable.norm.pow 2),
      (hasFiniteIntegral_iff_ofReal hnF).mpr (hineq.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hF, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
  rw [ENNReal.toReal_ofReal hB, ← ofReal_integral_eq_lintegral_ofReal hF hnF,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnF)] at hreal
  exact hreal


private lemma exists_small_Lieb_tail {w : R3 → ℝ} (hw : MemLp w (3 / 2 : ℝ≥0∞) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ t : R3 → ℝ, ∃ M ≥ (0 : ℝ), MemLp t (3 / 2 : ℝ≥0∞) volume ∧
      (eLpNorm t (3 / 2 : ℝ≥0∞) volume).toReal < η ∧ ∀ᵐ x, |w x| ≤ |t x| + M := by
  let W := hw.aestronglyMeasurable.mk w
  have hWm : StronglyMeasurable W := hw.aestronglyMeasurable.stronglyMeasurable_mk
  have hWe : w =ᵐ[volume] W := hw.aestronglyMeasurable.ae_eq_mk
  have hW := hw.ae_eq hWe
  let t (k : ℕ) := ({x | (k : ℝ) < ‖W x‖} : Set R3).indicator W
  have ht (k : ℕ) : MemLp (t k) (3 / 2 : ℝ≥0∞) volume :=
    hW.indicator ((measurableSet_lt measurable_const hWm.measurable.norm).nullMeasurableSet)
  have hin (k : ℕ) (x : R3) (hx : (k : ℝ) < ‖W x‖) : t k x = W x :=
    Set.indicator_of_mem hx W
  have hout (k : ℕ) (x : R3) (hx : ¬ (k : ℝ) < ‖W x‖) : t k x = 0 :=
    Set.indicator_of_notMem hx W
  have hnorm (k : ℕ) :
      (eLpNorm (t k) (3 / 2 : ℝ≥0∞) volume).toReal =
        (∫ x, ‖t k x‖ ^ (3 / 2 : ℝ)) ^ ((3 / 2 : ℝ)⁻¹) := by
    have h := lpNorm_eq_integral_norm_rpow_toReal (p := (3 / 2 : ℝ≥0∞))
      (by norm_num) (by finiteness) (ht k).aestronglyMeasurable
    simpa [lpNorm, ENNReal.toReal_div] using h
  have hT : Tendsto (fun k => ∫ x, ‖t k x‖ ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have hI : Integrable (fun x => ‖W x‖ ^ (3 / 2 : ℝ)) := by
      simpa [ENNReal.toReal_div] using hW.integrable_norm_rpow (by norm_num) (by finiteness)
    have h0 : Tendsto (fun k => ∫ x, ‖t k x‖ ^ (3 / 2 : ℝ)) atTop (𝓝 (∫ _ : R3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖W x‖ ^ (3 / 2 : ℝ))
        (fun k => ((ht k).aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable)
        hI (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases hx : (k : ℝ) < ‖W x‖
        · rw [hin k x hx]
        · rw [hout k x hx, norm_zero, Real.zero_rpow (by norm_num)]
          positivity
      · refine tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
          ‖W x‖).mono fun k hk => ?_)
        change (0 : ℝ) = ‖t k x‖ ^ (3 / 2 : ℝ)
        rw [hout k x (not_lt_of_ge hk), norm_zero, Real.zero_rpow (by norm_num)]
    simpa using h0
  have hLp : Tendsto (fun k => (eLpNorm (t k) (3 / 2 : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    simp_rw [hnorm]
    simpa using hT.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ ((3 / 2 : ℝ)⁻¹)))
  obtain ⟨k, hk⟩ := (hLp.eventually (gt_mem_nhds hη)).exists
  refine ⟨t k, k, by positivity, ht k, hk, hWe.mono fun x hx => ?_⟩
  rw [hx, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  by_cases h : (k : ℝ) < ‖W x‖
  · rw [hin k x h]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [hout k x h, norm_zero, zero_add]
    exact le_of_not_gt h

private lemma abs_Lieb_tail_test_bound {t : R3 → ℝ} (ht : MemLp t (3 / 2 : ℝ≥0∞) volume)
    {u : R3 → ℂ} (hu : IsTest u) :
    Integrable (fun x => |t x| * ‖u x‖ ^ 2) ∧
      (∫ x, |t x| * ‖u x‖ ^ 2) ≤
        (eLpNorm t (3 / 2 : ℝ≥0∞) volume).toReal * (eLpNorm u 6 volume).toReal ^ 2 := by
  let a (x : R3) := ‖u x‖ ^ 2
  have haS : HasCompactSupport a :=
    hu.compact.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hac : Continuous a := hu.smooth.continuous.norm.pow 2
  have ha : MemLp a 3 volume := hac.memLp_of_hasCompactSupport haS
  have hb : MemLp (fun x => ‖t x‖) (3 / 2 : ℝ≥0∞) volume := ht.norm
  have hHolder : ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 := ⟨by
    rw [ENNReal.inv_div, ← one_div (3 : ℝ≥0∞)]
    rw [← ENNReal.add_div, inv_one]
    · have h : (2 + 1 : ℝ≥0∞) = 3 := by norm_num
      rw [h, ENNReal.div_self (by norm_num) (by finiteness)]
    · exact Or.inl (by finiteness)
    · exact Or.inl (by norm_num)⟩
  have hi : Integrable (fun x => |t x| * ‖u x‖ ^ 2) := by
    change Integrable ((fun x => |t x|) * a) volume
    simpa only [Real.norm_eq_abs] using hb.integrable_mul ha
  have h := eLpNorm_smul_le_mul_eLpNorm (p := (3 / 2 : ℝ≥0∞)) (q := 3) (r := 1)
    hb.aestronglyMeasurable ha.aestronglyMeasurable
  have hr : eLpNorm a 3 volume = eLpNorm u 6 volume ^ 2 := by
    simpa [a, Real.rpow_natCast, ENNReal.rpow_natCast, show (3 : ℝ≥0∞) * 2 = 6 by norm_num] using
      (eLpNorm_norm_rpow (p := 3) (q := 2) u hu.smooth.continuous.aestronglyMeasurable (by norm_num))
  have hfin := ENNReal.mul_ne_top hb.eLpNorm_ne_top ha.eLpNorm_ne_top
  have hle := ENNReal.toReal_mono hfin h
  rw [eLpNorm_norm _ ht.aestronglyMeasurable, hr, ENNReal.toReal_mul, ENNReal.toReal_pow] at hle
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hb.aestronglyMeasurable.smul ha.aestronglyMeasurable)] at hle
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity) hi.aestronglyMeasurable]
  convert hle using 2
  refine lintegral_congr fun x => ?_
  change ENNReal.ofReal (|t x| * ‖u x‖ ^ 2) = ‖‖t x‖ * ‖u x‖ ^ 2‖ₑ
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]

/-- Lieb's `L³⁄² + L∞` class is absolutely infinitesimally form bounded. -/
theorem InLiebClass.inInfinitesimalClass {v : R3 → ℝ} (hv : InLiebClass v) :
    InInfinitesimalClass v := by
  obtain ⟨w, z, hw, hz, he⟩ := hv
  have hvm := (hw.aestronglyMeasurable.add hz.aestronglyMeasurable).congr he.symm
  refine ⟨hvm, fun ε hε => ?_⟩
  obtain ⟨S, hS, hSob⟩ := exists_sobolevSix_test_bound
  obtain ⟨t, M, hM, ht, htSmall, htail⟩ := exists_small_Lieb_tail hw (η := ε / S) (div_pos hε hS)
  let B := lpNorm z ∞ volume
  have hB : 0 ≤ B := lpNorm_nonneg
  have hbound : ∀ᵐ x, |v x| ≤ |t x| + (M + B) := by
    filter_upwards [he, htail, ae_le_lpNorm_exponent_top hz] with x h1 h2 h3
    rw [Pi.add_apply] at h1
    rw [Real.norm_eq_abs] at h3
    rw [h1]
    linarith [abs_add_le (w x) (z x)]
  refine ⟨M + B, fun f g hf => potential_form_bound_of_test_bound hvm hε.le (by positivity)
    (fun {u} hu => ?_) hf⟩
  obtain ⟨htI, htE⟩ := abs_Lieb_tail_test_bound ht hu
  have hI := (hu.memLp.integrable_norm_pow two_ne_zero).const_mul (M + B)
  have hAe : ∀ᵐ x, |v x| * ‖u x‖ ^ 2 ≤ |t x| * ‖u x‖ ^ 2 + (M + B) * ‖u x‖ ^ 2 :=
    hbound.mono fun x hx => by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hva : AEStronglyMeasurable (fun x => |v x|) volume := by
    simpa only [Real.norm_eq_abs] using hvm.norm
  have hvi : Integrable (fun x => |v x| * ‖u x‖ ^ 2) := by
    refine (htI.add hI).mono' (hva.mul (hu.smooth.continuous.norm.pow 2).aestronglyMeasurable)
      (hAe.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx
  refine ⟨hvi, ?_⟩
  have hle := integral_mono_ae hvi (htI.add hI) hAe
  simp only [Pi.add_apply] at hle
  rw [integral_add htI hI, integral_const_mul] at hle
  have htE' := htE.trans (mul_le_mul_of_nonneg_left (hSob hu) ENNReal.toReal_nonneg)
  have hsmall : (eLpNorm t (3 / 2 : ℝ≥0∞) volume).toReal * S ≤ ε :=
    (le_div_iff₀ hS).mp htSmall.le
  have hG : 0 ≤ ∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2 := by positivity
  have hc := mul_le_mul_of_nonneg_right hsmall hG
  rw [mul_assoc] at hc
  linarith


/-- A radius with small Kato integral works at every center, including
for potentials specified by almost-everywhere representatives. -/
theorem InGlobalKatoClass.exists_uniformLocalKatoBound {v : R3 → ℝ} (hv : InGlobalKatoClass v)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ a : R3,
      (∫⁻ x in Metric.ball a δ, ENNReal.ofReal (|v x| / dist a x)) ≤ ENNReal.ofReal η := by
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h1 := hv.2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨δ, hδ, hh⟩ := (h0.and h1).exists
  exact ⟨δ, hδ, fun a => (le_iSup
    (fun a => ∫⁻ x in Metric.ball a δ, ENNReal.ofReal (|v x| / dist a x)) a).trans hh.le⟩

/-- A uniform local Newton bound controls the absolute potential mass in
each ball, with one factor of its radius. -/
theorem lintegral_abs_ball_le_kato {v : R3 → ℝ} (hv : AEStronglyMeasurable v volume)
    {δ : ℝ} (hδ : 0 < δ) (a : R3) :
    (∫⁻ x in Metric.ball a δ, ENNReal.ofReal |v x|) ≤
      ENNReal.ofReal δ * (∫⁻ x in Metric.ball a δ, ENNReal.ofReal (|v x| / dist a x)) := by
  have hd : Measurable (fun x : R3 => dist a x) := by fun_prop
  have hm : AEMeasurable (fun x => ENNReal.ofReal (|v x| / dist a x)) volume := by
    simpa only [Real.norm_eq_abs, Pi.div_apply] using
      ((hv.norm.aemeasurable.div hd.aemeasurable).ennreal_ofReal)
  rw [← lintegral_const_mul'' _ hm.restrict]
  refine lintegral_mono_ae ?_
  have hne : ∀ᵐ x : R3, x ≠ a := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with x hx hxa
  rw [← ENNReal.ofReal_mul hδ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : 0 < dist a x := dist_pos.mpr hxa.symm
  rw [← mul_div_assoc, le_div_iff₀ hd]
  rw [Metric.mem_ball, dist_comm] at hx
  simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left hx.le (abs_nonneg (v x))


def katoReferenceKernel (x : R3) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (- (‖x‖ / 2)))

private lemma katoReferenceKernel_integral_lt_top : (∫⁻ x, katoReferenceKernel x) < (∞ : ℝ≥0∞) := by
  have hdecay : Integrable (fun x : R3 => (1 + ‖x‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := volume) (by norm_num [finrank_euclideanSpace])
  have h : Integrable (fun x : R3 => Real.exp (- (‖x‖ / 2))) volume := by
    refine (hdecay.const_mul ((8 : ℝ) ^ 4)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    let r := ‖x‖
    have hr : 0 ≤ r := norm_nonneg _
    have h0 : (1 + r / 2 / 4) ^ (4 : ℕ) ≤ Real.exp (r / 2) :=
      Real.one_add_div_pow_le_exp (m := 4) (by linarith)
    have h1 : (1 + r) ^ (4 : ℕ) ≤ (8 : ℝ) ^ 4 * Real.exp (r / 2) := by
      calc
        _ ≤ (8 * (1 + r / 2 / 4)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h0 (by positivity)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg,
      Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by simpa using h1)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Real.exp_nonneg _)).mp h.2

private lemma lintegral_katoReferenceKernel_translate (a : R3) :
    (∫⁻ z, katoReferenceKernel (z - a)) = ∫⁻ z, katoReferenceKernel z :=
  lintegral_sub_right_eq_self _ _

def katoScreenedKernel (k : ℝ) (d : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-k * d) / d)

/-- The uniform Yukawa integral of the absolute potential, without the
normalizing factor (1/(4pi)) of the three-dimensional resolvent. -/
def screenedKatoIntegral (v : R3 → ℝ) (k : ℝ) (a : R3) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal |v y| * katoScreenedKernel k (dist a y)


/-- Averaging over balls bounds the screened tail using only the uniform
local mass. The exponential factor tends to zero uniformly in the center. -/
theorem screenedKatoTail_ballAverage {V : R3 → ℝ≥0∞} (hV : Measurable V)
    {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0∞}
    (hMass : ∀ z, (∫⁻ y in Metric.ball z (δ / 2), V y) ≤ M)
    {k : ℝ} (hk : 1 ≤ k) (x : R3) :
    (∫⁻ y in {y | δ ≤ dist x y}, V y * katoScreenedKernel k (dist x y)) *
      (volume : Measure R3) (Metric.ball 0 (δ / 2)) ≤
      ENNReal.ofReal (Real.exp (-k * δ / 4) / δ) *
        (M * ∫⁻ z, katoReferenceKernel z) := by
  classical
  let B := (volume : Measure R3) (Metric.ball 0 (δ / 2))
  let q := ENNReal.ofReal (Real.exp (-k * δ / 4) / δ)
  let K (z : R3) := katoReferenceKernel (z - x)
  let F := ({y | δ ≤ dist x y} : Set R3).indicator
    (fun y => V y * katoScreenedKernel k (dist x y))
  let P (y z : R3) : ℝ≥0∞ := if dist z y < δ / 2 then V y * K z else 0
  have hK : Measurable K := by unfold K katoReferenceKernel; fun_prop
  have hF : Measurable F := by
    refine Measurable.indicator ?_ (measurableSet_le measurable_const (by fun_prop))
    unfold katoScreenedKernel
    fun_prop
  have hP : Measurable (Function.uncurry P) := by
    change Measurable (fun p : R3 × R3 => if dist p.2 p.1 < δ / 2 then V p.1 * K p.2 else 0)
    exact (((hV.comp measurable_fst).mul (hK.comp measurable_snd)).ite
      (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const) measurable_const)
  have hle (y z : R3) (hy : δ ≤ dist x y) (hz : z ∈ Metric.ball y (δ / 2)) :
      katoScreenedKernel k (dist x y) ≤ q * K z := by
    let r := dist x y
    let s := ‖z - x‖
    have hr : 0 < r := hδ.trans_le hy
    have hs : s ≤ r + δ / 2 := by
      change ‖z - x‖ ≤ dist x y + δ / 2
      rw [← dist_eq_norm]
      linarith [dist_triangle z y x, dist_comm y x, Metric.mem_ball.mp hz]
    have hks : s / 2 ≤ k * (r - δ / 4) :=
      (show s / 2 ≤ r - δ / 4 by linarith).trans (le_mul_of_one_le_left (by linarith) hk)
    have hexp : Real.exp (-k * r) ≤ Real.exp (-k * δ / 4) * Real.exp (-(s / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [show k * (r - δ / 4) = k * r - k * δ / 4 by ring]
    unfold katoScreenedKernel q K katoReferenceKernel
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.exp (-k * r) / r ≤ Real.exp (-k * r) / δ :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) hδ hy
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hexp hδ.le
  have hpoint (y : R3) : F y * B ≤ q * ∫⁻ z, P y z := by
    calc
      _ = ∫⁻ z in Metric.ball y (δ / 2), F y := by
        rw [setLIntegral_const, Measure.addHaar_ball_center]
      _ ≤ ∫⁻ z in Metric.ball y (δ / 2), q * (V y * K z) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
        by_cases hy : δ ≤ dist x y
        · rw [show F y = V y * katoScreenedKernel k (dist x y) from Set.indicator_of_mem hy _]
          rw [mul_left_comm]
          gcongr
          exact hle y z hy hz
        · rw [show F y = 0 from Set.indicator_of_notMem hy _]
          exact bot_le
      _ = _ := by
        rw [lintegral_const_mul q (f := fun z => V y * K z) (measurable_const.mul hK)]
        congr 1
        rw [← lintegral_indicator measurableSet_ball]
        exact lintegral_congr fun z => by simp [P, Set.indicator_apply, Metric.mem_ball]
  have hswap : (∫⁻ y, ∫⁻ z, P y z) = ∫⁻ z, ∫⁻ y, P y z :=
    lintegral_lintegral_swap hP.aemeasurable
  have hinner (z : R3) : (∫⁻ y, P y z) ≤ M * K z := by
    calc
      _ = ∫⁻ y in Metric.ball z (δ / 2), V y * K z := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun y => ?_
        rw [Set.indicator_apply]
        change (if dist z y < δ / 2 then V y * K z else 0) =
          (if dist y z < δ / 2 then V y * K z else 0)
        rw [dist_comm z y]
      _ ≤ _ := by
        rw [lintegral_mul_const _ hV]
        gcongr
        exact hMass z
  have hMeasInt : Measurable (fun y => ∫⁻ z, P y z) := hP.lintegral_prod_right'
  rw [← lintegral_indicator (measurableSet_le measurable_const (by fun_prop))]
  change (∫⁻ y, F y) * B ≤ q * (M * ∫⁻ z, katoReferenceKernel z)
  rw [← lintegral_mul_const _ hF]
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_const_mul _ hMeasInt, hswap]
  have hbound : (∫⁻ z, ∫⁻ y, P y z) ≤ M * ∫⁻ z, katoReferenceKernel z := by
    refine (lintegral_mono hinner).trans_eq ?_
    rw [lintegral_const_mul _ hK, lintegral_katoReferenceKernel_translate]
  gcongr


/-- Global Kato smallness gives uniformly small screened Coulomb integrals
at sufficiently large screening. -/
theorem InGlobalKatoClass.exists_smallScreenedIntegral {v : R3 → ℝ} (hv : InGlobalKatoClass v)
    {η : ℝ} (hη : 0 < η) :
    ∃ k ≥ (1 : ℝ), ∀ a, screenedKatoIntegral v k a ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨δ, hδ, hN⟩ := hv.exists_uniformLocalKatoBound (half_pos hη)
  let w := hv.1.mk v
  have hwm : StronglyMeasurable w := hv.1.stronglyMeasurable_mk
  have he : v =ᵐ[volume] w := hv.1.ae_eq_mk
  let V (y : R3) := ENNReal.ofReal |w y|
  have hV : Measurable V := hwm.measurable.abs.ennreal_ofReal
  let B := (volume : Measure R3) (Metric.ball 0 (δ / 2))
  let M := ENNReal.ofReal δ * ENNReal.ofReal (η / 2)
  let J := ∫⁻ z, katoReferenceKernel z
  have hM : M ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hJ : J ≠ (∞ : ℝ≥0∞) := katoReferenceKernel_integral_lt_top.ne
  have hB : 0 < B := Metric.measure_ball_pos volume 0 (half_pos hδ)
  have hBtop : B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  have hT : Tendsto (fun k : ℝ => ENNReal.ofReal (Real.exp (-k * δ / 4) / δ) * (M * J))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun k : ℝ => Real.exp (-k * δ / 4)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (show -(δ / 4) < 0 by linarith))).congr ?_
      intro k
      change Real.exp (-(δ / 4) * k) = Real.exp (-k * δ / 4)
      congr 1
      ring
    have he₀ := ENNReal.tendsto_ofReal (hexp.div_const δ)
    simp only [zero_div, ENNReal.ofReal_zero] at he₀
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const he₀ (by
      exact Or.inr (ENNReal.mul_ne_top hM hJ))
  have htgt : 0 < ENNReal.ofReal (η / 2) * B :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hη)).ne' hB.ne'
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hT.eventually (gt_mem_nhds htgt))).exists
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hnear (a : R3) :
      (∫⁻ y in Metric.ball a δ, ENNReal.ofReal (|w y| / dist a y)) ≤ ENNReal.ofReal (η / 2) := by
    refine le_trans (le_of_eq ?_) (hN a)
    exact lintegral_congr_ae ((ae_restrict_of_ae he).mono fun y hy => by
      change ENNReal.ofReal (|w y| / dist a y) = ENNReal.ofReal (|v y| / dist a y)
      rw [hy])
  have hmass (a : R3) : (∫⁻ y in Metric.ball a (δ / 2), V y) ≤ M := by
    refine (lintegral_mono_set (Metric.ball_subset_ball (half_le_self hδ.le))).trans ?_
    exact (lintegral_abs_ball_le_kato hwm.aestronglyMeasurable hδ a).trans
      (show ENNReal.ofReal δ * _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (η / 2) from by
        gcongr
        exact hnear a)
  refine ⟨k, hk, fun a => ?_⟩
  have hchange : screenedKatoIntegral v k a = ∫⁻ y, V y * katoScreenedKernel k (dist a y) :=
    lintegral_congr_ae (he.mono fun y hy => by dsimp only [V]; rw [hy])
  have hfar : (∫⁻ y in (Metric.ball a δ)ᶜ, V y * katoScreenedKernel k (dist a y)) ≤
        ENNReal.ofReal (η / 2) := by
    have hset : (Metric.ball a δ)ᶜ = {y | δ ≤ dist a y} := by
      ext y
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_comm y a, not_lt]
      rfl
    rw [hset]
    refine (ENNReal.mul_le_mul_iff_right hB.ne' hBtop).1 ?_
    have h := (screenedKatoTail_ballAverage hV hδ hmass hk a).trans hk'.le
    change _ * B ≤ _ * B at h
    simpa only [mul_comm B] using h
  have hnear' : (∫⁻ y in Metric.ball a δ, V y * katoScreenedKernel k (dist a y)) ≤
        ENNReal.ofReal (η / 2) := by
    refine (lintegral_mono fun y => ?_).trans (hnear a)
    unfold V katoScreenedKernel
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ?_) dist_nonneg
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk0) dist_nonneg)
  rw [hchange, ← lintegral_add_compl _ measurableSet_ball]
  refine (add_le_add hnear' hfar).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
  congr 1
  ring

/-- The screened resolvent test estimate suffices for the full Sobolev form
bound. The analytic input here is the screened-kernel to test-form inequality. -/
theorem InGlobalKatoClass.inInfinitesimalClass_of_screenedTestBound {v : R3 → ℝ}
    (hv : InGlobalKatoClass v)
    (screenedTestBound : ∀ k ≥ (1 : ℝ), ∀ η > (0 : ℝ),
      (∀ a, screenedKatoIntegral v k a ≤ ENNReal.ofReal η) →
      ∀ {u : R3 → ℂ}, IsTest u →
        Integrable (fun x => |v x| * ‖u x‖ ^ 2) ∧
        (∫ x, |v x| * ‖u x‖ ^ 2) ≤
          η * (∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + η * k ^ 2 * (∫ x, ‖u x‖ ^ 2)) :
    InInfinitesimalClass v := by
  refine ⟨hv.1, fun ε hε => ?_⟩
  obtain ⟨k, hk, hsmall⟩ := hv.exists_smallScreenedIntegral hε
  exact ⟨ε * k ^ 2, fun _ _ hf =>
    potential_form_bound_of_test_bound hv.1 hε.le (by positivity)
      (screenedTestBound k hk ε hε hsmall) hf⟩


/-- The symmetric Schur estimate on the weighted measure space. This is the
nonnegative kernel estimate used for the screened resolvent. -/
theorem symmetricKernel_quadratic_le_of_rows {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {K : X → X → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hsym : ∀ x y, K x y = K y x)
    {M : ℝ≥0∞} (hRow : ∀ x, (∫⁻ y, K x y ∂μ) ≤ M)
    {f : X → ℝ} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, K x y * ENNReal.ofReal (f x * f y) ∂μ ∂μ) ≤
      M * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  let g (x : X) := ENNReal.ofReal (f x ^ 2 / 2)
  have hg : Measurable g := (hf.pow_const 2 |>.div_const 2).ennreal_ofReal
  have hFirst : Measurable (Function.uncurry (fun x y => K x y * g x)) :=
    hK.mul (hg.comp measurable_fst)
  have hSecond : Measurable (Function.uncurry (fun x y => K x y * g y)) :=
    hK.mul (hg.comp measurable_snd)
  have hfirst : (∫⁻ x, ∫⁻ y, K x y * g x ∂μ ∂μ) ≤ M * ∫⁻ x, g x ∂μ := by
    rw [← lintegral_const_mul _ hg]
    refine lintegral_mono fun x => ?_
    have hx : Measurable (K x) := hK.comp measurable_prodMk_left
    rw [lintegral_mul_const _ hx]
    gcongr
    exact hRow x
  have hsecond : (∫⁻ x, ∫⁻ y, K x y * g y ∂μ ∂μ) =
      ∫⁻ x, ∫⁻ y, K x y * g x ∂μ ∂μ := by
    rw [lintegral_lintegral_swap hSecond.aemeasurable]
    exact lintegral_congr fun x => lintegral_congr fun y => by rw [hsym]
  have hsplit (x : X) :
      (∫⁻ y, K x y * (g x + g y) ∂μ) =
        (∫⁻ y, K x y * g x ∂μ) + ∫⁻ y, K x y * g y ∂μ := by
    simp_rw [mul_add]
    have hx : Measurable (fun y => K x y * g x) :=
      (hK.comp measurable_prodMk_left).mul measurable_const
    exact lintegral_add_left hx (fun y => K x y * g y)
  have hgg : (∫⁻ x, g x ∂μ) + (∫⁻ x, g x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
    rw [← lintegral_add_left hg]
    refine lintegral_congr fun x => ?_
    dsimp only [g]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, K x y * (g x + g y) ∂μ ∂μ := by
      refine lintegral_mono fun x => lintegral_mono fun y => ?_
      gcongr
      dsimp only [g]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f x - f y)])
    _ = (∫⁻ x, ∫⁻ y, K x y * g x ∂μ ∂μ) +
          ∫⁻ x, ∫⁻ y, K x y * g y ∂μ ∂μ := by
      simp_rw [hsplit]
      have hm : Measurable (fun x => ∫⁻ y, K x y * g x ∂μ) := hFirst.lintegral_prod_right'
      exact lintegral_add_left hm (fun x => ∫⁻ y, K x y * g y ∂μ)
    _ ≤ _ := by
      rw [hsecond, ← hgg, mul_add]
      exact add_le_add hfirst hfirst


/-- A global Kato potential is locally integrable in absolute value. -/
theorem InGlobalKatoClass.locallyIntegrable_abs {v : R3 → ℝ} (hv : InGlobalKatoClass v) :
    LocallyIntegrable (fun x => |v x|) volume := by
  obtain ⟨δ, hδ, h⟩ := hv.exists_uniformLocalKatoBound (η := 1) one_pos
  have hm : AEStronglyMeasurable (fun x => |v x|) volume := by
    simpa only [Real.norm_eq_abs] using hv.1.norm
  intro a
  refine ⟨Metric.ball a δ, Metric.ball_mem_nhds a hδ, hm.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => abs_nonneg _)]
  refine ((lintegral_abs_ball_le_kato hv.1 hδ a).trans
    (mul_le_mul_right (h a) (ENNReal.ofReal δ))).trans_lt ?_
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- The free screened resolvent duality estimate before applying the
weighted Schur bound. The kernel here omits (1/(4pi)), so the estimate
is weaker than the identity-normalized resolvent estimate. -/
def ScreenedFreeFormDuality (v : R3 → ℝ) : Prop :=
  let μ := (volume : Measure R3).withDensity (fun x => ENNReal.ofReal |v x|)
  ∀ k ≥ (1 : ℝ), ∀ {u : R3 → ℂ}, IsTest u →
    (∫ x, |v x| * ‖u x‖ ^ 2) ^ 2 ≤
      ((∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + k ^ 2 * (∫ x, ‖u x‖ ^ 2)) *
        (∫⁻ x, ∫⁻ y, katoScreenedKernel k (dist x y) *
          ENNReal.ofReal (‖u x‖ * ‖u y‖) ∂μ ∂μ).toReal

/-- The uniform Yukawa integral and the weighted Schur bound yield the exact
Kato class implication from the free screened resolvent duality estimate. -/
theorem InGlobalKatoClass.inInfinitesimalClass_of_screenedDuality {v : R3 → ℝ}
    (hv : InGlobalKatoClass v) (hDual : ScreenedFreeFormDuality v) : InInfinitesimalClass v := by
  apply hv.inInfinitesimalClass_of_screenedTestBound
  intro k hk η hη hrow u hu
  let V (x : R3) := ENNReal.ofReal |v x|
  let μ := (volume : Measure R3).withDensity V
  let I := ∫ x, |v x| * ‖u x‖ ^ 2
  let E := (∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + k ^ 2 * (∫ x, ‖u x‖ ^ 2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hI₀ : 0 ≤ I := integral_nonneg fun x => by positivity
  have hU : Continuous (fun x => ‖u x‖ ^ 2) := hu.smooth.continuous.norm.pow 2
  have hUs : HasCompactSupport (fun x => ‖u x‖ ^ 2) :=
    hu.compact.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hI : Integrable (fun x => |v x| * ‖u x‖ ^ 2) :=
    integrable_mul_of_bounded hv.locallyIntegrable_abs (hU.memLp_of_hasCompactSupport hUs) hUs
  have hV : AEMeasurable V volume := by
    simpa only [V, Real.norm_eq_abs] using hv.1.norm.aemeasurable.ennreal_ofReal
  have hkM : Measurable (Function.uncurry fun x y : R3 => katoScreenedKernel k (dist x y)) := by
    unfold Function.uncurry katoScreenedKernel
    fun_prop
  have hs (x y : R3) : katoScreenedKernel k (dist x y) = katoScreenedKernel k (dist y x) := by
    rw [dist_comm]
  have hrow' (a : R3) : (∫⁻ y, katoScreenedKernel k (dist a y) ∂μ) ≤ ENNReal.ofReal η := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hV (by unfold katoScreenedKernel; fun_prop)]
    exact hrow a
  have hm : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) = ENNReal.ofReal I := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hV hU.measurable.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    change ENNReal.ofReal |v x| * ENNReal.ofReal (‖u x‖ ^ 2) =
      ENNReal.ofReal (|v x| * ‖u x‖ ^ 2)
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hSchur := symmetricKernel_quadratic_le_of_rows μ hkM hs hrow' hu.smooth.continuous.norm.measurable
  rw [hm] at hSchur
  have hSchur' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hSchur
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le, ENNReal.toReal_ofReal hI₀] at hSchur'
  have hq := (hDual k hk hu).trans (mul_le_mul_of_nonneg_left hSchur' hE)
  change I ^ 2 ≤ E * (η * I) at hq
  refine ⟨hI, ?_⟩
  change I ≤ η * (∫ x, ∑ a, ‖partialDeriv a u x‖ ^ 2) + η * k ^ 2 * ∫ x, ‖u x‖ ^ 2
  have hform : I ≤ η * E := by
    rcases hI₀.eq_or_lt with h0 | hp
    · rw [← h0]; exact mul_nonneg hη.le hE
    · apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [hq]
  convert hform using 1
  dsimp only [E]
  ring

end MolecularGround.Fractional
