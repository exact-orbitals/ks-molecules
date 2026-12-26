module

public import MolecularGround.Analysis.BoundStates
public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.ExteriorWeight
public import MolecularGround.Analysis.LocalH1
public import MolecularGround.Recenter

/-!
# The reduced inverse of one electron

For `L < 0` the inverse `v` of `h - L` off the eigenfunctions comes from the inverse of `h + c`
(`exists_inverse_off_kernel`). The exponential weight of `f` passes to `v`
(`exists_weighted_bound`), and a cutoff in a unit ball gives the bound at every point.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-! ## The bound at a point -/

lemma toReal_eLpNorm_add_le {f g : R3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (eLpNorm (fun y => f y + g y) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal + (eLpNorm g 2 volume).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

lemma toReal_eLpNorm_sum_le {a e : R3 → ℂ} {b : Fin 3 → R3 → ℂ} {D : ℝ}
    (ha : MemLp a 2 volume ∧ (eLpNorm a 2 volume).toReal ≤ D)
    (hb : ∀ i, MemLp (b i) 2 volume ∧ (eLpNorm (b i) 2 volume).toReal ≤ D)
    (he : MemLp e 2 volume ∧ (eLpNorm e 2 volume).toReal ≤ D) :
    (eLpNorm (fun y => a y + (2 : ℝ) • ∑ i, b i y + e y) 2 volume).toReal ≤ 8 * D := by
  have m1 : MemLp (fun y => b 0 y + b 1 y) 2 volume := (hb 0).1.add (hb 1).1
  have m2 : MemLp (fun y => b 0 y + b 1 y + b 2 y) 2 volume := m1.add (hb 2).1
  have m3 : MemLp (fun y => b 0 y + b 1 y + b 2 y + (b 0 y + b 1 y + b 2 y)) 2 volume := m2.add m2
  have m4 : MemLp (fun y => a y + (b 0 y + b 1 y + b 2 y + (b 0 y + b 1 y + b 2 y))) 2 volume :=
    ha.1.add m3
  simp only [two_smul, Fin.sum_univ_three]
  linarith [toReal_eLpNorm_add_le (hb 0).1 (hb 1).1, toReal_eLpNorm_add_le m1 (hb 2).1,
    toReal_eLpNorm_add_le m2 m2, toReal_eLpNorm_add_le ha.1 m3, toReal_eLpNorm_add_le m4 he.1,
    ha.2, (hb 0).2, (hb 1).2, (hb 2).2, he.2]

/-- A bounded function with support in the unit ball about `y` picks out the weight at `y`. -/
lemma eLpNorm_local_le {t M : ℝ} (ht : 0 ≤ t) {b : R3 → ℝ} (hb : ∀ z, |b z| ≤ M)
    (hb1 : ∀ z, 1 ≤ ‖z‖ → b z = 0) {f : R3 → ℂ}
    (hf : MemLp (fun z => Real.exp (t * ‖z‖) • f z) 2 volume) (hbm : Continuous b)
    (hfm : AEStronglyMeasurable f volume) (y : R3) :
    MemLp (fun z => b (z + -y) • f z) 2 volume ∧
      (eLpNorm (fun z => b (z + -y) • f z) 2 volume).toReal ≤
        M * Real.exp t * Real.exp (-(t * ‖y‖)) *
          (eLpNorm (fun z => Real.exp (t * ‖z‖) • f z) 2 volume).toReal := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have h1 : ∀ z, ‖b (z + -y) • f z‖ ≤
      M * Real.exp t * Real.exp (-(t * ‖y‖)) * ‖Real.exp (t * ‖z‖) • f z‖ := fun z => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt 1 ‖z + -y‖ with h | h
    · rw [hb1 _ h, abs_zero]
      positivity
    · rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine (hb _).trans (le_mul_of_one_le_right hM (Real.one_le_exp ?_))
      have h2 : ‖y‖ ≤ ‖z‖ + 1 := by
        have h3 := norm_sub_norm_le y z
        rw [← sub_eq_add_neg, norm_sub_rev] at h
        linarith
      nlinarith
  have h2 : AEStronglyMeasurable (fun z => b (z + -y) • f z) volume :=
    (hbm.comp (continuous_id.add continuous_const)).aestronglyMeasurable.smul hfm
  refine ⟨hf.of_le_mul h2 (ae_of_all _ h1), ?_⟩
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h2 (ae_of_all _ h1) 2)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3

lemma eventuallyEq_partialDeriv {f : R3 → ℝ} {z : R3} (h : f =ᶠ[𝓝 z] 0) (i : Fin 3) :
    partialDeriv i f =ᶠ[𝓝 z] 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp [partialDeriv, hx]

/-- **The bound at a point** for a continuous function in `H²` with an exponential weight. -/
theorem exists_pointwise_bound {t : ℝ} (ht : 0 ≤ t) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, HasH2Laplacian u g l → Continuous u →
      ∀ D, (∀ f, (f = u ∨ (∃ i, f = g i) ∨ f = l) →
        MemLp (fun y => Real.exp (t * ‖y‖) • f y) 2 volume ∧
          (eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume).toReal ≤ D) →
      ∀ y, Real.exp (t * ‖y‖) * ‖u y‖ ≤ C * D := by
  obtain ⟨ζ, hζ, hs, h01, V, -, h0V, hV⟩ := exists_cutoff_eq_one (Ω := Metric.ball 0 1)
    Metric.isOpen_ball (isCompact_singleton (x := (0 : R3))) (by simp)
  -- one bound for the cutoff and its derivatives
  have hbd : ∀ {b : R3 → ℝ}, IsTest b → ∃ M, ∀ z, |b z| ≤ M := fun hb =>
    hb.smooth.continuous.bounded_above_of_compact_support hb.compact
  obtain ⟨M₀, h0⟩ := hbd hζ
  choose M₁ h1 using fun i => hbd (hζ.partialDeriv i)
  obtain ⟨M₂, h2⟩ := hbd hζ.laplacian
  have p0 : 0 ≤ M₀ := (abs_nonneg _).trans (h0 0)
  have p1 : ∀ i, 0 ≤ M₁ i := fun i => (abs_nonneg _).trans (h1 i 0)
  have p2 : 0 ≤ M₂ := (abs_nonneg _).trans (h2 0)
  have p3 := fun i => Finset.single_le_sum (fun i _ => p1 i) (Finset.mem_univ i)
  have p4 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p1 i
  set M := M₀ + ∑ i, M₁ i + M₂
  replace h0 : ∀ z, |ζ z| ≤ M := fun z => (h0 z).trans (by linarith)
  replace h1 : ∀ i z, |partialDeriv i ζ z| ≤ M := fun i z => (h1 i z).trans (by linarith [p3 i])
  replace h2 : ∀ z, |Δ ζ z| ≤ M := fun z => (h2 z).trans (by linarith)
  -- outside the unit ball all of them vanish
  have z0 : ∀ z : R3, 1 ≤ ‖z‖ → ζ =ᶠ[𝓝 z] 0 := fun z hz =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => by
      have := mem_ball_zero_iff.1 (hs h)
      linarith
  have z1 := fun i z hz => eventuallyEq_partialDeriv (z0 z hz) i
  have z2 : ∀ z : R3, 1 ≤ ‖z‖ → Δ ζ z = 0 := fun z hz => by
    rw [laplacian_eq_sum_partialDeriv hζ.smooth]
    exact Finset.sum_eq_zero fun i _ => (eventuallyEq_partialDeriv (z1 i z hz) i).eq_of_nhds
  obtain ⟨K, hK, hrep⟩ := exists_continuous_representative_bound
  refine ⟨K * (9 * M * Real.exp t), by positivity,
    fun {u l g} hu huc D hD y => ?_⟩
  have hH := hu.hasH1Gradient
  set c := M * Real.exp t * Real.exp (-(t * ‖y‖))
  have hc : 0 ≤ c := by positivity
  have hloc := fun {b : R3 → ℝ} (hb : IsTest b) (hM : ∀ z, |b z| ≤ M)
      (hz : ∀ z, 1 ≤ ‖z‖ → b z = 0) {f : R3 → ℂ} (hf : f = u ∨ (∃ i, f = g i) ∨ f = l)
      (hfm : MemLp f 2 volume) =>
    let h := eLpNorm_local_le ht hM hz (hD f hf).1 hb.smooth.continuous hfm.aestronglyMeasurable y
    And.intro h.1 (h.2.trans (mul_le_mul_of_nonneg_left (hD f hf).2 hc))
  have hw := hu.smul_test (hζ.translate (-y))
  have e1 : ∀ i z, partialDeriv i (fun x => ζ (x + -y)) z = partialDeriv i ζ (z + -y) :=
    fun i z => by simp [partialDeriv, fderiv_comp_add_right]
  simp only [e1, laplacian_translate] at hw
  obtain ⟨w, hwc, hwu, hwb⟩ := hrep hw
  have hwu' : w = fun x => ζ (x + -y) • u x := (hwc.ae_eq_iff_eq volume
    (((hζ.translate (-y)).smooth.continuous).smul huc)).1 hwu
  have h3 := hwb y
  simp only [hwu', add_neg_cancel, hV 0 (h0V rfl), one_smul] at h3
  have h4 := toReal_eLpNorm_sum_le
    (hloc hζ h0 (fun z hz => (z0 z hz).eq_of_nhds) (.inr (.inr rfl)) hu.memLp_laplacian)
    (fun i => hloc (hζ.partialDeriv i) (h1 i) (fun z hz => (z1 i z hz).eq_of_nhds)
      (.inr (.inl ⟨i, rfl⟩)) (hH.memLp_gradient i))
    (hloc hζ.laplacian h2 z2 (.inl rfl) hH.memLp)
  have a2 := (hloc hζ h0 (fun z hz => (z0 z hz).eq_of_nhds) (.inl rfl) hH.memLp).2
  have h5 := h3.trans (mul_le_mul_of_nonneg_left (add_le_add a2 h4) hK)
  calc _ ≤ Real.exp (t * ‖y‖) * (K * (c * D + 8 * (c * D))) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = Real.exp (t * ‖y‖) * Real.exp (-(t * ‖y‖)) *
          (K * (9 * M * Real.exp t) * D) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ## The solution in `L²` -/

/-- For `f` orthogonal to all eigenfunctions at `L < 0` the equation `(h - L) u = f` has a solution
`u` with the same property, and its norm is bounded by the norm of `f`. -/
theorem exists_solution_orthogonal (hLC : LocalCompactness) (mol : Molecule) {L : ℝ} (hL : L < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℂ 2 (volume : Measure R3),
      (∀ u, IsBoundState mol L u → ∫ y, inner ℂ (u y) (f y) = 0) →
      ∃ (v l : R3 → ℂ) (g : Fin 3 → R3 → ℂ), Continuous v ∧ HasH2Laplacian v g l ∧
        mol.residual L v l =ᵐ[volume] f ∧
        (∀ η : R3 → ℝ, IsTest η →
          ∫ y, (mol.oneElectron η y - L * η y) • v y = ∫ y, η y • f y) ∧
        (∀ u, IsBoundState mol L u → ∫ y, inner ℂ (u y) (v y) = 0) ∧
        ∫ y, ‖v y‖ ^ 2 ≤ C * ∫ y, ‖f y‖ ^ 2 := by
  obtain ⟨c₀, -, hc₀⟩ := exists_isShiftedInverse mol
  obtain ⟨B, hB⟩ := hc₀ (max c₀ (1 - L)) (le_max_left _ _)
  have hκ : 0 < max c₀ (1 - L) + L := by linarith [le_max_right c₀ (1 - L)]
  generalize max c₀ (1 - L) = c at hB hκ
  have hS := hB.isPositive.isSymmetric
  set A : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 (volume : Measure R3) :=
    ContinuousLinearMap.id ℂ _ - ((c + L : ℝ) : ℂ) • B with hAdef
  have hA : ∀ v, A v = v - ((c + L : ℝ) : ℂ) • B v := fun v => rfl
  have hAS : A.IsSymmetric := fun x y => by
    have h1 : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hS x y
    simp only [ContinuousLinearMap.coe_coe, hA, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, h1]
  have hker : ∀ v, v ∈ A.ker ↔ v = ((c + L : ℝ) : ℂ) • B v := fun v => sub_eq_zero
  obtain ⟨m, hm, hinv⟩ := exists_inverse_off_kernel hAS fun v h1 h2 =>
    hB.exists_tendsto hL hLC h1 h2
  refine ⟨(‖B‖ * m) ^ 2, by positivity, fun f hf => ?_⟩
  -- the orthogonal complement of the kernel in terms of eigenfunctions
  have hinner : ∀ {u : R3 → ℂ} (hu : MemLp u 2 volume) (v : Lp ℂ 2 (volume : Measure R3)),
      ⟪hu.toLp, v⟫_ℂ = ∫ y, inner ℂ (u y) (v y) := fun hu v => by
    rw [L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hfK : f ∈ A.kerᗮ := fun k hk => by
    rcases eq_or_ne k 0 with rfl | h0
    · exact inner_zero_left _
    · obtain ⟨u, hu, huk⟩ := hB.exists_isBoundState h0 ((hker k).1 hk)
      have h1 : hu.memLp.toLp = k := Lp.ext (hu.memLp.coeFn_toLp.trans huk)
      rw [← h1, hinner, hf u hu]
  obtain ⟨w, hw, hwf, hwm⟩ := hinv f hfK
  rw [hA] at hwf
  have hwf' : ∀ᵐ y, w y - (c + L) • B w y = f y := by
    rw [← hwf]
    filter_upwards [Lp.coeFn_sub w (((c + L : ℝ) : ℂ) • B w),
      Lp.coeFn_smul ((c + L : ℝ) : ℂ) (B w)] with y h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, Complex.coe_smul]
  obtain ⟨g, l, hg, hr⟩ := hB.exists_hasH2Laplacian w
  obtain ⟨v, hvc, hv⟩ := hg.exists_continuous_representative
  have hvL : MemLp v 2 volume := (memLp_congr_ae hv).2 (Lp.memLp _)
  refine ⟨v, l, g, hvc, ⟨hg.hasH1Gradient.congr_ae hv, hg.memLp_laplacian, fun η hη => ?_⟩, ?_,
    fun η hη => ?_, fun u hu => ?_, ?_⟩
  · rw [← hg.weak η hη]
    exact integral_congr_ae (hv.mono fun y hy => by simp only [hy])
  · filter_upwards [hv, hwf'] with y h1 h2
    rw [← h2, ← hr L y, Molecule.residual, Molecule.residual, h1]
  · refine (integral_congr_ae (hv.mono fun y hy => ?_)).trans
      ((hB.weak_equation L w hη).trans (integral_congr_ae (hwf'.mono fun y hy => ?_)))
    · simp only [hy]
    · simp only [hy]
  · have h1 := hu.eq_smul hB
    have h2 : ⟪hu.memLp.toLp, w⟫_ℂ = 0 := hw _ ((hker _).2 h1)
    have h3 : ⟪hu.memLp.toLp, B w⟫_ℂ = 0 := by
      have h4 : ⟪B hu.memLp.toLp, w⟫_ℂ = ⟪hu.memLp.toLp, B w⟫_ℂ := hS _ _
      rw [h1, inner_smul_left, h4, mul_eq_zero, Complex.conj_ofReal,
        Complex.ofReal_eq_zero] at h2
      exact h2.resolve_left hκ.ne'
    rw [hinner] at h3
    rw [← h3]
    exact integral_congr_ae (hv.mono fun y hy => by simp only [hy])
  · have h1 : ∫ y, ‖v y‖ ^ 2 = ‖B w‖ ^ 2 := by
      rw [sq_norm_Lp]
      exact integral_congr_ae (hv.mono fun y hy => by simp only [hy])
    rw [h1, ← sq_norm_Lp, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left hwm (norm_nonneg _))) 2

/-- **The reduced inverse of one electron.** -/
theorem reducedInverse (hLC : LocalCompactness) : ReducedInverse := by
  intro mol L t hL ht htL
  have h : t ^ 2 / 2 < -L := by
    have h1 := (Real.lt_sqrt ht).1 htL
    linarith
  obtain ⟨C₁, hC₁, h1⟩ := exists_solution_orthogonal hLC mol hL
  obtain ⟨C₂, hC₂, h2⟩ := exists_weighted_bound mol ht h
  obtain ⟨C₃, hC₃, h3⟩ := exists_pointwise_bound ht
  set N : ℝ := √(C₂ * (1 + C₁))
  refine ⟨Real.toNNReal ((1 + C₃) * N), fun f hf horth => ?_⟩
  have hle : ∀ y, ‖f y‖ ≤ ‖Real.exp (t * ‖y‖) • f y‖ := fun y => by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  have hfm : AEStronglyMeasurable f volume := by
    have h4 := (by fun_prop : Continuous fun y : R3 =>
      Real.exp (-(t * ‖y‖))).aestronglyMeasurable (μ := volume) |>.smul hf.aestronglyMeasurable
    refine h4.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.smul_apply', smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hfL : MemLp f 2 volume := hf.mono hfm (ae_of_all _ hle)
  have hfe := hfL.coeFn_toLp
  obtain ⟨v, l, g, hvc, hv, hr, hweak, hvo, hvb⟩ := h1 hfL.toLp fun u hu => by
    rw [← horth u hu]
    exact integral_congr_ae (hfe.mono fun y hy => by simp only [hy])
  replace hr := hr.trans hfe
  have hr' : (fun y => Real.exp (t * ‖y‖) • mol.residual L v l y) =ᵐ[volume]
      fun y => Real.exp (t * ‖y‖) • f y := hr.mono fun y hy => by simp only [hy]
  have h4 := h2 hv ((memLp_congr_ae hr').2 hf)
  set S : ℝ := (eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume).toReal with hS
  have h5 : ∫ y, ‖v y‖ ^ 2 ≤ C₁ * S ^ 2 := by
    refine hvb.trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    rw [hS, toReal_eLpNorm_sq hf]
    refine (integral_congr_ae (hfe.mono fun y hy => by simp only [hy])).trans_le
      (integral_mono (hfL.integrable_norm_pow two_ne_zero) (hf.integrable_norm_pow two_ne_zero)
        fun y => pow_le_pow_left₀ (norm_nonneg _) (hle y) 2)
  have h6 : ∫ y, ‖Real.exp (t * ‖y‖) • mol.residual L v l y‖ ^ 2 = S ^ 2 := by
    rw [hS, toReal_eLpNorm_sq hf]
    exact integral_congr_ae (hr'.mono fun y hy => by simp only at hy; simp only [hy])
  have h7 : ∀ F, (F = v ∨ (∃ i, F = g i) ∨ F = l) →
      MemLp (fun y => Real.exp (t * ‖y‖) • F y) 2 volume ∧
        (eLpNorm (fun y => Real.exp (t * ‖y‖) • F y) 2 volume).toReal ≤ N * S := fun F hF => by
    obtain ⟨h8, h9⟩ := h4 F hF
    refine ⟨h8, le_of_sq_le_sq ?_ (by positivity)⟩
    rw [toReal_eLpNorm_sq h8, mul_pow, Real.sq_sqrt (by positivity)]
    rw [h6] at h9
    refine h9.trans ((mul_le_mul_of_nonneg_left (add_le_add_right h5 _) hC₂).trans_eq ?_)
    ring
  have hN : 0 ≤ N * S := by positivity
  have hS' : ENNReal.ofReal S = eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume :=
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top
  have h8 : ∀ {r : ℝ}, r ≤ (1 + C₃) * N * S → ENNReal.ofReal r ≤
      (Real.toNNReal ((1 + C₃) * N) : ENNReal) *
        eLpNorm (fun y => Real.exp (t * ‖y‖) • f y) 2 volume := fun hr => by
    rw [← hS']
    refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
    exact ENNReal.ofReal_mul (by positivity)
  refine ⟨v, hvc, ⟨(h7 v (.inl rfl)).1, g, l, hv, (h7 l (.inr (.inr rfl))).1⟩, fun η hη => ?_, hvo,
    ?_, fun y => h8 ?_⟩
  · rw [hweak η hη]
    exact integral_congr_ae (hfe.mono fun y hy => by simp only [hy])
  · rw [← ENNReal.ofReal_toReal (h7 v (.inl rfl)).1.eLpNorm_ne_top]
    exact h8 ((h7 v (.inl rfl)).2.trans (by nlinarith [mul_nonneg hC₃ hN]))
  · refine (h3 hv hvc (N * S) h7 y).trans ?_
    nlinarith

end MolecularGround
