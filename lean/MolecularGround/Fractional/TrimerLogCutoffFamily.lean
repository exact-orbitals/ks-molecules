module

public import MolecularGround.Fractional.TrimerLogCutoffProfile
public import MolecularGround.Fractional.TrimerLogStripMass
public import MolecularGround.Fractional.TrimerLogCrossingSmooth

/-! The actual annular log crossing tests and the physical strip
estimates needed to obtain the terminal contradiction. -/

open Filter MeasureTheory Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Fixed-geometry input for the strip cutoff family. Roots are local
to each slice. The thin-interval bound is the upper projected slope
times the displacement. -/
structure LogAnnularStripData (D : ℝ) (Ω : Set R3) (H B : R3 → ℝ) where
  l : ℝ
  u : ℝ
  z₀ : ℝ
  z₁ : ℝ
  l_inner : ℝ
  u_inner : ℝ
  z₀_inner : ℝ
  z₁_inner : ℝ
  outer_x : l ≤ u
  outer_z : z₀ ≤ z₁
  inner_x : l_inner ≤ u_inner
  inner_z : z₀_inner < z₁_inner
  inner_x_sub : Icc l_inner u_inner ⊆ Ioo l u
  inner_z_sub : Icc z₀_inner z₁_inner ⊆ Ioo z₀ z₁
  ref_in_chart : chartBox (Ioo (1 / 2) 3) (Ioo z₀ z₁) (Ioo l u) ⊆ chartSource D
  northMin : ℝ
  northMin_pos : 0 < northMin
  slope : ℝ
  slope_pos : 0 < slope
  displacement : ℝ
  displacement_pos : 0 < displacement
  strip : ℝ
  strip_nonneg : 0 ≤ strip
  gradient : ℝ
  gradient_nonneg : 0 ≤ gradient
  outer_tail : ∀ᶠ n : ℕ in atTop,
    let U := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc z₀ z₁) (Icc l u)
    U ⊆ chartSource D ∧ (∀ p ∈ U, northMin ≤ north D p) ∧ crossingChart D '' U ⊆ Ω ∧
    (∫ x in crossingChart D '' U, ∑ i, partialDeriv i B x ^ 2) ≤ gradient * (n : ℝ) ^ 2
  root_tail : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc ((n : ℝ) / 2) (3 * n), ∀ ζ ∈ Icc z₀ z₁,
    let b := fun ξ => B (crossingChart D (chartPoint r ξ ζ))
    DifferentiableOn ℝ b (interior (Icc l u)) ∧
      (∀ x ∈ interior (Icc l u), slope ≤ deriv b x) ∧ ∃ root ∈ Icc l u, b root = 0
  doubling_tail : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (n : ℝ) (2 * n), ∀ ζ ∈ Icc z₀_inner z₁_inner,
    ∃ a b : ℝ, l_inner ≤ a ∧ a < b ∧ b ≤ u_inner ∧
      2 * H (crossingChart D (chartPoint r a ζ)) ≤ H (crossingChart D (chartPoint r b ζ)) ∧
      b - a ≤ displacement / r ^ 2 ∧
      ∀ ξ ∈ Icc a b, |B (crossingChart D (chartPoint r ξ ζ))| ≤ strip / r ^ 2

private theorem chartBox_mono {A Z X A' Z' X' : Set ℝ}
    (hA : A ⊆ A') (hZ : Z ⊆ Z') (hX : X ⊆ X') :
    chartBox A Z X ⊆ chartBox A' Z' X' :=
  Set.image_mono (Set.prod_mono hA (Set.prod_mono hZ hX))

/-- Smooth, compact annular strip tests realize the three logarithmic
crossing rates. The constants on mass and on cubic energy are independent
of strip width. -/
theorem LogAnnularStripData.logCutoffs {D : ℝ} {Ω : Set R3} {H B v : R3 → ℝ}
    (d : LogAnnularStripData D Ω H B) (hD : 0 < D) (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hEq : ∀ x ∈ Ω, Δ H x = 2 * v x * H x) (hB : ContDiffOn ℝ ∞ B Ω) :
    Nonempty (LogCrossingCutoffs Ω H) := by
  classical
  obtain ⟨θ, C, hC, hθ⟩ := exists_annularBumps hD d.inner_x_sub d.inner_z_sub d.ref_in_chart
  obtain ⟨L, hL, hKin⟩ := logStripCutoff_kinetic_bound
  let lower := (d.northMin / D) * ((d.z₁_inner - d.z₀_inner) * (Real.log 2 ^ 2 / d.displacement))
  let vol := (215 / 12 : ℝ) * (d.z₁ - d.z₀) / (D * d.northMin * d.slope)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLower : 0 < lower := by
    dsimp [lower]
    exact mul_pos (div_pos d.northMin_pos hD)
      (mul_pos (sub_pos.mpr d.inner_z) (div_pos (pow_pos hLog 2) d.displacement_pos))
  have hVol : 0 ≤ vol := by
    dsimp [vol]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr d.outer_z))
      (mul_nonneg (mul_nonneg hD.le d.northMin_pos.le) d.slope_pos.le)
  refine ⟨⟨lower, hLower, vol, hVol, fun η hη => ?_⟩⟩
  let χ (n : ℕ) := logStripCutoff (θ n) B η
  let f (n : ℕ) := if IsTest (χ n) ∧ tsupport (χ n) ⊆ Ω then χ n else 0
  let K := 2 * C + 2 * (L / η) ^ 2 * d.gradient
  have hK : 0 ≤ K := by
    have := d.gradient_nonneg
    dsimp [K]
    positivity
  refine ⟨f, K, hK, fun n => ?_, ?_⟩
  · by_cases hn : IsTest (χ n) ∧ tsupport (χ n) ⊆ Ω
    · simp [f, hn]
    · simp only [f, ite_eq_right hn, tsupport_zero, empty_subset, and_true]
      refine ⟨contDiff_const, ?_⟩
      rw [HasCompactSupport, tsupport_zero]
      exact isCompact_empty
  have hEtaTail : ∀ᶠ n : ℕ in atTop, 2 * d.strip / η < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (⌈2 * d.strip / η⌉₊)] with n hn
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  filter_upwards [eventually_gt_atTop (1 : ℕ), d.outer_tail, d.root_tail, d.doubling_tail, hEtaTail]
    with n hn hOuter hRoots hDoubles hnη
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_succ 0).trans hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
  let U := chartBox (Icc ((n : ℝ) / 2) (3 * n)) (Icc d.z₀ d.z₁) (Icc d.l d.u)
  let T := chartBox (Icc (n : ℝ) (2 * n)) (Icc d.z₀_inner d.z₁_inner) (Icc d.l_inner d.u_inner)
  obtain ⟨hUSrc, hUNorth, hUΩ, hUB⟩ := hOuter
  have hUC : IsCompact (crossingChart D '' U) :=
    (chartBox_compact isCompact_Icc isCompact_Icc isCompact_Icc).image (crossingChart_continuous D)
  have hTsub : T ⊆ U := chartBox_mono
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x hx => Ioo_subset_Icc_self (d.inner_z_sub hx))
    (fun x hx => Ioo_subset_Icc_self (d.inner_x_sub hx))
  obtain ⟨hθT, hθS, hθB, ⟨V, _, hOneIn, hOne⟩, hθQ⟩ := hθ n hnR
  have hθU : tsupport (θ n) ⊆ crossingChart D '' U :=
    hθS.trans (image_mono (chartBox_mono Ioo_subset_Icc_self Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hχ := isTest_logStripCutoff hΩ hθT (hθU.trans hUΩ) hB η
  have hf : f n = χ n := ite_eq_left hχ
  rw [hf]
  have hχQ : ∀ x, χ n x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (hθB x).1 (logStripProfile_mem _).1,
      (mul_le_mul_of_nonneg_right (hθB x).2 (logStripProfile_mem _).1).trans
        (by simpa only [one_mul] using (logStripProfile_mem (B x / η)).2)⟩
  have hχStrip : ∀ x, η ≤ |B x| → χ n x = 0 := by
    intro x hx
    by_contra! hn
    exact (not_lt_of_ge hx) ((logStripCutoff_support hη hn).2)
  have hχU : Function.support (χ n) ⊆ crossingChart D '' U :=
    (fun _ hx => hθU (subset_tsupport _ (logStripCutoff_support hη hx).1))
  have hMass := annularLogStripMass hD d.northMin_pos hnR d.outer_x d.outer_z d.slope_pos hη
    hB.continuousOn hχ.1 hχQ hχStrip ⟨hUSrc, hUNorth, hUΩ, hχU⟩ hRoots
  have hBI : IntegrableOn (fun x => ∑ i, partialDeriv i B x ^ 2) (crossingChart D '' U) := by
    refine ContinuousOn.integrableOn_compact hUC ?_
    exact (continuousOn_finsetSum _ fun i _ => (contDiffOn_partialDeriv hΩ hB i).continuousOn.pow 2).mono hUΩ
  have hKin' := hKin hΩ hUC.measurableSet hη hθT hθU hUΩ hθB hB hBI
  have hθK : kinetic (θ n) = C * (n : ℝ) := hθQ
  have hKin'' : kinetic (χ n) ≤ K * (n : ℝ) ^ 2 := by
    rw [hθK] at hKin'
    have hLin : 2 * (C * (n : ℝ)) ≤ 2 * (C * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) hC) (by norm_num)
    calc
      _ ≤ _ := hKin'
      _ ≤ 2 * (C * (n : ℝ) ^ 2) + 2 * (L / η) ^ 2 * (d.gradient * (n : ℝ) ^ 2) :=
        add_le_add hLin (mul_le_mul_of_nonneg_left hUB (by positivity))
      _ = _ := by dsimp [K]; ring
  have hCubic := annularLogEnergy_of_smooth_doubling hD d.northMin_pos hnR d.inner_x
    d.inner_z.le d.displacement_pos hΩ hH hHP hEq hχ.1 hχ.2
    ⟨hTsub.trans hUSrc, fun p hp => hUNorth p (hTsub hp), (image_mono hTsub).trans hUΩ⟩
  refine ⟨hCubic (fun r hr ζ hz => ?_), hKin'', hMass⟩
  obtain ⟨a, b, ha, hab, hb, hDouble, hWidth, hStrip⟩ := hDoubles r hr ζ hz
  refine ⟨a, b, ha, hab, hb, hDouble, hWidth, fun ξ hξ => ?_⟩
  have hp : chartPoint r ξ ζ ∈ T :=
    chartPoint_mem_box.mpr ⟨hr, hz, Icc_subset_Icc ha hb hξ⟩
  have hθOne := hOne _ (hOneIn (mem_image_of_mem _ hp))
  have hCompare : d.strip / r ^ 2 ≤ η / 2 := by
    have hrPos : 0 < r := hnR.trans_le hr.1
    have hr1 : 1 ≤ r := hn1.trans hr.1
    have hηr := (div_lt_iff₀ hη).1 (hnη.trans_le hr.1)
    have hmul : r ≤ r ^ 2 := by nlinarith
    apply (div_le_iff₀ (sq_pos_of_pos hrPos)).2
    nlinarith [mul_le_mul_of_nonneg_right hmul hη.le]
  exact logStripCutoff_eq_one hη hθOne ((hStrip ξ hξ).trans hCompare)

/-- The physical strip bounds and the local odd equation are enough for
the logarithmic cutoff contradiction at the fixed geometry. -/
theorem LogAnnularStripData.not_inInfinitesimalClass {D : ℝ} {Ω : Set R3} {H B v : R3 → ℝ}
    (d : LogAnnularStripData D Ω H B) (hD : 0 < D) (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHP : ∀ x ∈ Ω, 0 < H x)
    (hEq : ∀ x ∈ Ω, Δ H x = 2 * v x * H x) (hB : ContDiffOn ℝ ∞ B Ω) :
    ¬ InInfinitesimalClass v :=
  (Classical.choice (d.logCutoffs hD hΩ hH hHP hEq hB)).not_inInfinitesimalClass hΩ hH hHP hEq

end MolecularGround.Fractional.ReciprocalCrossing
