module

public import MolecularGround.Analysis.ContinuumContourPositiveRegular
public import MolecularGround.Analysis.ContinuumMovingPlateauCoverage
public import MolecularGround.Analysis.ContinuumSheetExponentialEnvelope

/-!
# The continued solution on real rays

Near a positive energy, the solution on a contour with a small final angle `α` is a function in
`L²`. A lens turns this contour back to the real axis on a shell. So the continued solution on the
real space is at most a polynomial in `|x|` times `exp (C α |x|)`, where `C` does not depend on `α`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- For every small angle there is a contour with this final angle, reached at the radius `2 R`,
that is regular at the positive energy `b`. -/
theorem Molecule.exists_profile_isUnit (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ)
    (hCpot : 0 ≤ Cpot)
    (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v, ‖W v‖ ^ 2 ≤ Cpot * ∑ i : Fin 3, ‖continuumPhysicalH1Jet (some i) v‖ ^ 2)
    {R : ℝ} (hR : 0 < R) (hN : ∀ i, Real.exp (1 / 4) * (4 * ‖mol.position i‖ + 1) ≤ R)
    (hQ : ∀ i, 4 * ‖mol.position i‖ + 1 ≤ R) {b : ℝ} (hb : 0 < b) :
    ∃ α₁ > 0, α₁ ≤ 1 ∧ ∀ α, 0 < α → α ≤ α₁ → ∃ p : ContinuumSheetProfile R, p.a = α ∧
      (∀ r ≥ 2 * R, p.θ r = α) ∧ IsUnit (p.operator mol W hR hQ b) := by
  obtain ⟨M, hM, hMd⟩ := smoothTransition_deriv_bound
  refine ⟨1 / (2 * (M + 1)), by positivity, ?_, fun α hα hα₁ => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  have hα1 : α * (2 * (M + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hα₁
  have hα' : α ≤ 1 := by nlinarith [mul_nonneg hα.le hM]
  have hRR : R < 2 * R := by linarith
  have hrange := continuumFixedRamp_range_pos (a := R) (b := 2 * R) hα.le
  have hslope (r : ℝ) : |r * deriv (continuumFixedRamp R (2 * R) α) r| ≤ 1 := by
    rcases le_or_gt r R with hr | hr
    · simp [continuumFixedRamp_deriv_left hRR hr]
    rcases le_or_gt (2 * R) r with hr' | hr'
    · simp [continuumFixedRamp_deriv_right hRR hr']
    have h := continuumFixedRamp_deriv_bound (c := α) hRR hMd r
    rw [abs_of_pos hα, show 2 * R - R = R by ring] at h
    rw [abs_mul, abs_of_pos (hR.trans hr)]
    calc r * |deriv (continuumFixedRamp R (2 * R) α) r| ≤ 2 * R * (α * M / R) :=
          mul_le_mul hr'.le h (abs_nonneg _) (by positivity)
      _ = 2 * (α * M) := by field_simp
      _ ≤ 1 := by nlinarith
  have habs (r : ℝ) : |continuumFixedRamp R (2 * R) α r| ≤ 1 := by
    rw [abs_of_nonneg (hrange r).1]
    exact (hrange r).2.trans hα'
  refine ⟨⟨continuumFixedRamp R (2 * R) α, 2 * R, α, 1, 1, hRR.le, hα.le,
    by linarith [Real.pi_gt_three], zero_le_one, zero_le_one, continuumFixedRamp_smooth _ _ _,
    hrange, habs, hslope, fun r hr => continuumFixedRamp_left hRR hr,
    fun r hr => continuumFixedRamp_right hRR hr⟩, rfl,
    fun r hr => continuumFixedRamp_right hRR hr, ?_⟩
  exact (mol.continuumContour_positive_regular hLC hn W Cpot hCpot hW hWkin _
    (continuumFixedRamp_smooth _ _ _) R (2 * R) (1 / 4) 1 α 1 b hR hRR.le (by norm_num) le_rfl
    (by norm_num) hb hα (by linarith [Real.pi_gt_three]) hN
    (fun r hr => continuumFixedRamp_left hRR hr) (fun r hr => continuumFixedRamp_right hRR hr)
    habs hslope one_pos (by linarith [Real.pi_gt_three])).1

/-- The bound for the solution on a contour that is real up to the radius `L`, by the solution on a
contour with the same final angle that is reached at the radius `2 R`. -/
theorem Molecule.exists_norm_solution_le (mol : Molecule) :
    ∃ K C : ℝ, 1 < K ∧ 0 < C ∧ ∀ (_ : LocalCompactness)
      (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (_ : 0 ≤ Cpot)
      (_ : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x)
      (_ : ∀ v, ‖W v‖ ^ 2 ≤ Cpot * ∑ i : Fin 3, ‖continuumPhysicalH1Jet (some i) v‖ ^ 2)
      {R : ℝ} (hR : 0 < R) (_ : ∀ i, Real.exp (1 / 4) * (4 * ‖mol.position i‖ + 1) ≤ R)
      (hQ : ∀ i, 4 * ‖mol.position i‖ + 1 ≤ R) (p q : ContinuumSheetProfile R)
      (_ : ∀ r ≥ 2 * R, p.θ r = p.a) (_ : q.a = p.a) (L : ℝ) (_ : ∀ r < L, q.θ r = 0)
      (g : ContinuumL2) (_ : ∀ᵐ x : R3, R < ‖x‖ → g x = 0) (z : ℂ) (_ : p.valid mol W hR hQ z),
      ∀ᵐ x : R3, K * (2 * R + 1) ≤ ‖x‖ → ‖x‖ < L →
        ‖q.solution mol W hR hQ g (Complex.exp z) x‖ ≤
          C * ((2 + √(Real.exp z.re)) * (1 + 2 * ‖x‖)) ^ 2 *
            Real.exp (C * p.a * ((2 + √(Real.exp z.re)) * (1 + 2 * ‖x‖))) *
            ‖p.solution mol W hR hQ g (Complex.exp z)‖ := by
  obtain ⟨K, hK, h⟩ := continuumContour_admissible_lens_bound
  obtain ⟨C, hC, hlens⟩ := h mol
  refine ⟨K, C, hK, hC, fun hLC W Cpot hCpot hW hWkin R hR hN hQ p q hp hqa L hqL g hg z hz => ?_⟩
  have hK0 : 0 < K := one_pos.trans hK
  set c := 2 + √(Real.exp z.re) with hc
  have hc0 : 0 < c := by positivity
  set N := ‖p.solution mol W hR hQ g (Complex.exp z)‖
  -- The bound near one radius `ρ`.
  have hloc (ρ : ℝ) (hρ : K * (2 * R + 1) ≤ ρ) : ∃ l u : ℝ, l < ρ ∧ ρ < u ∧ ∀ᵐ x : R3,
      ‖x‖ ∈ Ioc l u → ‖x‖ < L → ‖q.solution mol W hR hQ g (Complex.exp z) x‖ ≤
        C * (c * (1 + 2 * ‖x‖)) ^ 2 * Real.exp (C * p.a * (c * (1 + 2 * ‖x‖))) * N := by
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
    have hρK : 2 * R + 1 ≤ ρ / K := (le_div_iff₀ hK0).2 (by linarith)
    obtain ⟨s, l, u, t, hsK, htK, hs, hsl, hlρ, hρu, hut, ht⟩ :=
      continuumLensInterval_exists K ρ hK hρ0
    have hflat (r : ℝ) (hr : r ∈ Ioo (ρ / K) (K * ρ)) :
        p.θ r = p.a ∧ r * deriv p.θ r = 0 := by
      refine ⟨hp r (by linarith [hr.1]), ?_⟩
      rw [continuumDeriv_flat_right p.θ p.smooth (2 * R) p.a r hp (by linarith [hr.1]), mul_zero]
    have hgΩ : ∀ᵐ x : R3, x ∈ continuumAnnulus (ρ / K) (K * ρ) → g x = 0 := by
      filter_upwards [hg] with x hx hxΩ
      exact hx (by linarith [hxΩ.1])
    have hU := hz.2.2
    rw [continuumSheetExp_decompose] at hU
    obtain ⟨T, B, hT, hB, hθ, hτ, hθB, hleft, hright, hmid, hunit, hbound⟩ :=
      hlens hLC W Cpot hCpot hW hWkin p.θ p.smooth R p.T p.B (2 * R) p.a hR p.hT p.hB
        (by linarith) p.angle_bound p.slope_bound p.left hp hN (Real.exp z.re) z.im ρ p.a (-p.a)
        s l u t (Real.exp_pos _) hz.1 hz.2.1 (by nlinarith)
        (by rw [abs_neg, abs_of_nonneg p.ha]; exact p.haπ.le)
        (fun i => by linarith [hQ i]) (by linarith) hsK htK hs hsl (hlρ.trans hρu).le hut ht
        hflat g hgΩ hU
    have hrange (r : ℝ) : 0 ≤ continuumLensProfile p.θ (-p.a) s l u t r ∧
        continuumLensProfile p.θ (-p.a) s l u t r ≤ p.a := by
      by_cases hr : r ∈ Ioc s t
      · obtain ⟨h₁, h₂⟩ := continuumLensBump_range s l u t r
        rw [continuumLensProfile, (hflat r ⟨hsK.trans hr.1, hr.2.trans_lt htK⟩).1]
        constructor <;> nlinarith [p.ha]
      · rw [continuumLensProfile_outside _ _ _ _ _ _ hsl hut r hr]
        exact p.range r
    let p' : ContinuumSheetProfile R := ⟨_, max (2 * R) t, p.a, B, T, by
      linarith [le_max_left (2 * R) t], p.ha, p.haπ, hB, hT, hθ, hrange, hθB, hτ, hleft, hright⟩
    have hEq := (p'.compare q mol hLC W Cpot hCpot hW hWkin hR hN (Real.exp z.re) z.im
      (Real.exp_pos _) hz.1 hz.2.1 (by rw [hqa]; exact hz.1) (by rw [hqa]; exact hz.2.1) g hg
      hunit).2
    rw [continuumSlopeWeightedSource_eq_inner _ hθ R T hT hτ hleft g hg,
      continuumSlopeWeightedSource_eq_inner _ p.smooth R p.T p.hT p.slope_bound p.left g hg,
      ← continuumSheetExp_decompose] at hbound
    rw [← continuumSheetExp_decompose] at hEq
    set D := 1 + √ρ + √‖Complex.exp z‖ * ρ with hD
    set G := C * D ^ 2 * Real.exp (C * |-p.a| * D) *
      l2NormOn (continuumAnnulus (ρ / K) (K * ρ)) (p.solution mol W hR hQ g (Complex.exp z))
    have hback := continuumLens_ae_cartesian_restrict
      (fun x => ‖p'.solution mol W hR hQ g (Complex.exp z) x‖ ≤ G) (Ioc s t) measurableSet_Ioc
      (fun r hr => (by positivity : 0 < ρ / 2).trans (hs.trans hr.1))
      (measurableSet_le (((Lp.stronglyMeasurable (p'.solution mol W hR hQ g
        (Complex.exp z))).measurable.comp (measurable_snd.smul
        (measurable_subtype_coe.comp measurable_fst))).norm) measurable_const) hbound
    refine ⟨l, u, hlρ, hρu, ?_⟩
    filter_upwards [hback, hEq] with x hx hxq hxl hxL
    have hxs : ‖x‖ ∈ Ioc s t := ⟨hsl.trans hxl.1, hxl.2.trans hut.le⟩
    have hθ0 : p'.θ ‖x‖ = q.θ ‖x‖ := by
      rw [hqL _ hxL]
      exact (hmid _ ⟨hxl.1.le, hxl.2⟩).trans (add_neg_cancel _)
    rw [← hxq hθ0]
    refine (hx hxs).trans ?_
    have hDc : D ≤ c * (1 + 2 * ‖x‖) := by
      have hsqrt : √ρ ≤ 1 + ρ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      have hρx : ρ ≤ 2 * ‖x‖ := by linarith [hxs.1]
      rw [hD, Complex.norm_exp, hc]
      nlinarith [Real.sqrt_nonneg (Real.exp z.re),
        mul_le_mul_of_nonneg_left hρx (Real.sqrt_nonneg (Real.exp z.re))]
    have hD0 : 0 ≤ D := by positivity
    have hN' : l2NormOn (continuumAnnulus (ρ / K) (K * ρ))
        (p.solution mol W hR hQ g (Complex.exp z)) ≤ N :=
      ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have ha := p.ha
    simp only [G, abs_neg, abs_of_nonneg ha]
    gcongr
    exact l2NormOn_nonneg _ _
  -- The exceptional set is locally a null set.
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨hx1, -⟩ := not_forall.1 hx
  obtain ⟨l, u, hl, hu, h⟩ := hloc ‖x‖ hx1
  refine ⟨_, mem_nhdsWithin.2 ⟨_, isOpen_Ioo.preimage continuous_norm, ⟨hl, hu⟩, ?_⟩, ae_iff.1 h⟩
  exact fun y hy hy' => hy.2 fun _ hL => hy' ⟨hy.1.1, hy.1.2.le⟩ hL

/-- For a small final angle the bound of `exists_norm_solution_le` grows more slowly than
`exp (κ r / 2)`. -/
theorem exists_lens_growth_le {C c κ : ℝ} (hC : 0 < C) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ α₂ > 0, ∃ M, 0 ≤ M ∧ ∀ α c' r, 0 ≤ α → α ≤ α₂ → 0 ≤ c' → c' ≤ c → 0 ≤ r →
      C * (c' * (1 + 2 * r)) ^ 2 * Real.exp (C * α * (c' * (1 + 2 * r))) ≤
        M * Real.exp (κ * r / 2) := by
  refine ⟨κ / (8 * (C * c)), by positivity,
    4 * C * c ^ 2 * (max 1 (12 / κ)) ^ 3 * Real.exp (κ / 8), by positivity,
    fun α c' r hα hα₂ hc' hcc hr => ?_⟩
  have h1 : C * α * (c' * (1 + 2 * r)) ≤ κ / 8 + κ * r / 4 := by
    have h2 : α * (8 * (C * c)) ≤ κ := (le_div_iff₀ (by positivity)).1 hα₂
    calc C * α * (c' * (1 + 2 * r)) ≤ C * α * (c * (1 + 2 * r)) := by gcongr
      _ = α * (8 * (C * c)) * ((1 + 2 * r) / 8) := by ring
      _ ≤ κ * ((1 + 2 * r) / 8) := by gcongr
      _ = κ / 8 + κ * r / 4 := by ring
  have h3 : (c' * (1 + 2 * r)) ^ 2 ≤ 4 * c ^ 2 * (1 + r) ^ 3 := by
    calc (c' * (1 + 2 * r)) ^ 2 ≤ (c * (2 * (1 + r))) ^ 2 := by gcongr; linarith
      _ = 4 * c ^ 2 * (1 + r) ^ 2 := by ring
      _ ≤ 4 * c ^ 2 * (1 + r) ^ 3 := by gcongr <;> linarith
  calc C * (c' * (1 + 2 * r)) ^ 2 * Real.exp (C * α * (c' * (1 + 2 * r)))
      ≤ C * (4 * c ^ 2 * ((max 1 (12 / κ)) ^ 3 * Real.exp (κ * r / 4))) *
          Real.exp (κ / 8 + κ * r / 4) := by
        gcongr
        exact h3.trans (by gcongr; exact continuumSheetPoly_exp κ r hκ hr)
    _ = _ := by
        rw [Real.exp_add, show κ * r / 2 = κ * r / 4 + κ * r / 4 by ring, Real.exp_add]
        ring

end MolecularGround
