module

public import MolecularGround.Fractional.FockSublinearEnergy
public import MolecularGround.Proofs.LocalCompactness

/-!
# Finite-rank lower bounds for the one-body Coulomb form
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- Hardy's inequality absorbs any fixed fraction of the kinetic energy. The
rest of the attraction is bounded by a small constant and mass in a ball. -/
theorem exists_attraction_le_localMass (mol : Molecule) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ {f : R3 → ℂ} {df : Fin 3 → R3 → ℂ},
      HasH1Gradient f df →
      (∫ x, mol.potential x * ‖f x‖ ^ 2) ≤
        ε * (∑ a, ∫ x, ‖df a x‖ ^ 2) + η * (∫ x, ‖f x‖ ^ 2) +
          C * ∫ x in Metric.ball 0 R, ‖f x‖ ^ 2 := by
  let K : ℝ := 4 * (mol.numNuclei + 1)
  have hK : 0 < K := by positivity
  obtain ⟨C, R, hC, hV⟩ := exists_potential_le mol (div_pos hε hK) hη
  refine ⟨C, R, hC, fun {f df} h => ?_⟩
  have hsq := h.memLp.integrable_norm_pow two_ne_zero
  have hhardy (a : Fin mol.numNuclei) :
      MemLp (fun x => ‖x - mol.position a‖⁻¹ • f x) 2 volume ∧
      (∫ x, ‖‖x - mol.position a‖⁻¹ • f x‖ ^ 2) ≤ 4 * ∑ i, ∫ x, ‖df i x‖ ^ 2 := by
    simpa only [ContinuousLinearMap.id_apply, id_eq] using h.hardy isRelative_id (mol.position a)
  have iV : Integrable fun x => mol.potential x * ‖f x‖ ^ 2 := by
    have hi := integrable_finsetSum Finset.univ fun a _ =>
      (integrable_inner_of_memLp (hhardy a).1 h.memLp).const_mul (mol.charge a)
    refine hi.congr (ae_of_all _ fun x => ?_)
    simp only [Molecule.potential, Finset.sum_mul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, dist_eq_norm, div_eq_mul_inv, mul_assoc]
  let b := (Metric.ball (0 : R3) R).indicator fun x => ‖f x‖ ^ 2
  let w := fun x => ∑ a, ‖‖x - mol.position a‖⁻¹ • f x‖ ^ 2
  have iw : Integrable w :=
    integrable_finsetSum _ fun a _ => (hhardy a).1.integrable_norm_pow two_ne_zero
  have i1 := iw.const_mul (ε / K)
  have i2 := hsq.const_mul η
  have ib : Integrable b := hsq.indicator measurableSet_ball
  have i3 := ib.const_mul C
  have hle : (∫ x, mol.potential x * ‖f x‖ ^ 2) ≤
      ∫ x, ε / K * w x + η * ‖f x‖ ^ 2 + C * b x :=
    integral_mono iV ((i1.add i2).add i3) fun x => by
    change _ ≤ ε / K * w x + η * ‖f x‖ ^ 2 + C * b x
    refine (mul_le_mul_of_nonneg_right (hV x) (sq_nonneg _)).trans (le_of_eq ?_)
    have hb' : b x = if ‖x‖ < R then ‖f x‖ ^ 2 else 0 := by
      classical
      simp [b, indicator_apply, Metric.mem_ball, dist_zero_right]
    rw [hb']
    simp only [w, norm_smul, mul_pow, norm_inv, norm_norm, ← Finset.sum_mul]
    split_ifs <;> ring
  have hi12 : Integrable (fun x => ε / K * w x + η * ‖f x‖ ^ 2) := i1.add i2
  rw [integral_add hi12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul] at hle
  have hb : (∫ x, b x) = ∫ x in Metric.ball 0 R, ‖f x‖ ^ 2 :=
    integral_indicator measurableSet_ball
  rw [hb] at hle
  refine hle.trans (add_le_add_left (add_le_add_left ?_ _) _)
  have hw : (∫ x, w x) ≤ (mol.numNuclei : ℝ) * (4 * ∑ a, ∫ x, ‖df a x‖ ^ 2) := by
    unfold w
    rw [integral_finsetSum Finset.univ fun a _ =>
      (show Integrable (fun x => ‖‖x - mol.position a‖⁻¹ • f x‖ ^ 2) from
        (hhardy a).1.integrable_norm_pow two_ne_zero)]
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ
        (fun a => ∫ x, ‖‖x - mol.position a‖⁻¹ • f x‖ ^ 2) _
        (fun a _ => (hhardy a).2)
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  have hT : 0 ≤ ∑ a, ∫ x, ‖df a x‖ ^ 2 := by positivity
  dsimp [K]
  nlinarith [mul_nonneg hε.le hT]

private abbrev BallL2 (R : ℝ) := Lp ℂ 2 (volume.restrict (Metric.ball (0 : R3) R))

private def localUnitBall (R : ℝ) : Set (BallL2 R) :=
  {z | ∃ (f : R3 → ℂ) (df : Fin 3 → R3 → ℂ) (h : HasH1Gradient f df),
    eLpNorm f 2 volume ≤ 1 ∧ (∀ i, eLpNorm (df i) 2 volume ≤ 1) ∧
    z = (h.memLp.restrict (s := Metric.ball (0 : R3) R)).toLp f}

private theorem norm_le_one_of_localUnitBall {R : ℝ} {z : BallL2 R}
    (hz : z ∈ localUnitBall R) : ‖z‖ ≤ 1 := by
  obtain ⟨f, df, h, hf, hg, rfl⟩ := hz
  rw [Lp.norm_toLp, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf)

/-- The pinned local compactness theorem gives finite nets with centers in the
restricted Sobolev unit ball. -/
private theorem totallyBounded_localUnitBall (R : ℝ) :
    TotallyBounded (localUnitBall R) := by
  have hcompact : IsSeqCompact (closure (localUnitBall R)) := by
    intro y hy
    have happrox (n : ℕ) :
        ∃ z ∈ localUnitBall R, dist (y n) z < 1 / ((n : ℝ) + 1) := by
      exact Metric.mem_closure_iff.1 (hy n) _ (by positivity)
    choose z hz hd using happrox
    choose f df h hf hg hzf using hz
    obtain ⟨φ, u, hφ, hu, ht⟩ := localCompactness 3 f df 1 h (fun k => ⟨hf k, hg k⟩)
    let v : BallL2 R := (hu.restrict (s := Metric.ball (0 : R3) R)).toLp u
    have hlim : Tendsto (fun k => z (φ k)) atTop (𝓝 v) := by
      simp_rw [hzf]
      exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 (ht R)
    have hsmall : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat ).comp hφ.tendsto_atTop
    have hyl : Tendsto (fun k => y (φ k)) atTop (𝓝 v) := by
      apply Metric.tendsto_atTop.2
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hsmall (ε / 2) (by positivity)
      refine ⟨max N M, fun k hk => ?_⟩
      have h1 := hN k ((le_max_left _ _).trans hk)
      have h2 := hM k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact (dist_triangle _ (z (φ k)) _).trans_lt (by linarith [hd (φ k)])
    exact ⟨v, isClosed_closure.mem_of_tendsto hyl (Eventually.of_forall fun k => hy (φ k)),
      φ, hφ, hyl⟩
  exact hcompact.totallyBounded.subset subset_closure


private theorem exists_localUnitBall_estimate (R r : ℝ) (hr : 0 < r) :
    ∃ t : Finset (BallL2 R), (∀ w ∈ t, ‖w‖ ≤ 1) ∧
      ∀ z ∈ localUnitBall R, ‖z‖ ^ 2 ≤
        2 * r + (4 * r)⁻¹ * ∑ w ∈ t, ‖inner ℂ z w‖ ^ 2 := by
  classical
  obtain ⟨s, hs, hsfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (totallyBounded_localUnitBall R) r hr
  refine ⟨hsfin.toFinset, fun w hw => norm_le_one_of_localUnitBall (hs (by simpa using hw)),
    fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hcover hz)
  have hdist : ‖z - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hzw
  have hz1 := norm_le_one_of_localUnitBall hz
  have hinner : inner ℂ z z = inner ℂ z (z - w) + inner ℂ z w := by
    rw [inner_sub_right, sub_add_cancel]
  have hself : ‖inner ℂ z z‖ = ‖z‖ ^ 2 := by
    apply le_antisymm
    · simpa only [sq] using (norm_inner_le_norm (𝕜 := ℂ) z z)
    · have h := Complex.re_le_norm (inner ℂ z z)
      change RCLike.re (inner ℂ z z) ≤ _ at h
      rwa [inner_self_eq_norm_sq] at h
  have hnear : ‖inner ℂ z (z - w)‖ ≤ r :=
    (norm_inner_le_norm z (z - w)).trans
      ((mul_le_mul_of_nonneg_right hz1 (norm_nonneg _)).trans (by simpa using hdist.le))
  have htri := norm_add_le (inner ℂ z (z - w)) (inner ℂ z w)
  rw [← hinner, hself] at htri
  have hyoung : ‖inner ℂ z w‖ ≤ r + (4 * r)⁻¹ * ‖inner ℂ z w‖ ^ 2 := by
    have h : ‖inner ℂ z w‖ - r ≤ ‖inner ℂ z w‖ ^ 2 / (4 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * r)).2
      nlinarith [sq_nonneg (‖inner ℂ z w‖ - 2 * r)]
    rw [← div_eq_inv_mul]
    linarith
  have hw' : w ∈ hsfin.toFinset := by simpa using hw
  have hsum : ‖inner ℂ z w‖ ^ 2 ≤ ∑ p ∈ hsfin.toFinset, ‖inner ℂ z p‖ ^ 2 :=
    Finset.single_le_sum (f := fun p => ‖inner ℂ z p‖ ^ 2) (fun p _ => sq_nonneg _) hw'
  have hsum' := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (by positivity : 0 ≤ 4 * r))
  linarith

private def extendBall {R : ℝ} (w : BallL2 R) : R3 → ℂ :=
  (Metric.ball (0 : R3) R).indicator w

private theorem memLp_extendBall {R : ℝ} (w : BallL2 R) :
    MemLp (extendBall w) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 (Lp.memLp w)

private theorem integral_norm_sq_extendBall {R : ℝ} (w : BallL2 R) :
    (∫ x, ‖extendBall w x‖ ^ 2) = ‖w‖ ^ 2 := by
  rw [← toReal_eLpNorm_sq (memLp_extendBall w), extendBall,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet, Lp.norm_def]

private theorem inner_extendBall {R : ℝ} {f : R3 → ℂ} (hf : MemLp f 2 volume)
    (w : BallL2 R) : inner ℂ ((hf.restrict (s := Metric.ball (0 : R3) R)).toLp f) w =
    ∫ x, inner ℂ (f x) (extendBall w x) := by
  rw [inner_eq_integral_of_ae (MemLp.coeFn_toLp _) (.rfl : (w : R3 → ℂ) =ᵐ[_] w),
    ← integral_indicator measurableSet_ball]
  congr 1
  funext x
  by_cases hx : x ∈ Metric.ball (0 : R3) R <;> simp [extendBall, hx]

private theorem eLpNorm_le_one_of_integral_norm_sq {f : R3 → ℂ}
    (hf : MemLp f 2 volume) (h : (∫ x, ‖f x‖ ^ 2) ≤ 1) : eLpNorm f 2 volume ≤ 1 := by
  have hreal : (eLpNorm f 2 volume).toReal ≤ 1 := by
    have hsq := toReal_eLpNorm_sq hf
    exact le_of_sq_le_sq (hsq.trans_le (by simpa using h)) zero_le_one
  exact (ENNReal.toReal_le_toReal hf.eLpNorm_ne_top ENNReal.one_ne_top).1 (by simpa using hreal)


private theorem integral_norm_sq_smul {μ : Measure R3} (c : ℝ) (f : R3 → ℂ) :
    (∫ x, ‖c • f x‖ ^ 2 ∂μ) = c ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]

private theorem integral_inner_sq_smul (c : ℝ) (f g : R3 → ℂ) :
    ‖∫ x, inner ℂ (c • f x) (g x)‖ ^ 2 =
      c ^ 2 * ‖∫ x, inner ℂ (f x) (g x)‖ ^ 2 := by
  have hi (x : R3) : inner ℂ (c • f x) (g x) = c • inner ℂ (f x) (g x) := by
    change inner ℂ ((c : ℂ) * f x) (g x) = (c : ℂ) * inner ℂ (f x) (g x)
    rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal]
  simp only [hi, integral_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Given any positive error, local mass is bounded by that error times the
Sobolev norm squared plus a finite sum of bounded quadratic forms. -/
private theorem exists_localMass_le_finiteRank (R r : ℝ) (hr : 0 < r) :
    ∃ t : Finset (BallL2 R), (∀ w ∈ t, ‖w‖ ≤ 1) ∧
      ∀ {f : R3 → ℂ} {df : Fin 3 → R3 → ℂ}, HasH1Gradient f df →
        (∫ x in Metric.ball 0 R, ‖f x‖ ^ 2) ≤
          2 * r * ((∫ x, ‖f x‖ ^ 2) + ∑ a, ∫ x, ‖df a x‖ ^ 2) +
            (4 * r)⁻¹ * ∑ w ∈ t, ‖∫ x, inner ℂ (f x) (extendBall w x)‖ ^ 2 := by
  obtain ⟨t, ht, hcontrol⟩ := exists_localUnitBall_estimate R r hr
  refine ⟨t, ht, fun {f df} h => ?_⟩
  let M : ℝ := ∫ x, ‖f x‖ ^ 2
  let T : ℝ := ∑ a, ∫ x, ‖df a x‖ ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hMT : 0 ≤ M + T := add_nonneg hM hT
  by_cases hzero : M + T = 0
  · have hb : (∫ x in Metric.ball 0 R, ‖f x‖ ^ 2) ≤ M :=
      setIntegral_le_integral (h.memLp.integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun _ => sq_nonneg _)
    change _ ≤ 2 * r * (M + T) + _
    rw [hzero, mul_zero, zero_add]
    have hnonneg : 0 ≤ (4 * r)⁻¹ * ∑ w ∈ t, ‖∫ x, inner ℂ (f x) (extendBall w x)‖ ^ 2 := by
      positivity
    linarith
  have hp : 0 < M + T := lt_of_le_of_ne hMT (Ne.symm hzero)
  let c := (√(M + T))⁻¹
  have hc : c ^ 2 = (M + T)⁻¹ := by rw [inv_pow, Real.sq_sqrt hMT]
  have hunit {v : R3 → ℂ} (hv : MemLp v 2 volume)
      (hle : (∫ x, ‖v x‖ ^ 2) ≤ M + T) :
      eLpNorm (fun x => c • v x) 2 volume ≤ 1 := by
    apply eLpNorm_le_one_of_integral_norm_sq (hv.const_smul c)
    change (∫ x, ‖c • v x‖ ^ 2) ≤ 1
    rw [integral_norm_sq_smul, hc, ← div_eq_inv_mul, div_le_iff₀ hp, one_mul]
    exact hle
  let F := fun x => c • f x
  have hF := h.const_smul c
  let z : BallL2 R := (hF.memLp.restrict (s := Metric.ball (0 : R3) R)).toLp F
  have hz : z ∈ localUnitBall R := by
    refine ⟨F, (fun i x => c • df i x), hF, hunit h.memLp (le_add_of_nonneg_right hT), ?_, rfl⟩
    intro i
    apply hunit (h.memLp_gradient i)
    exact (Finset.single_le_sum (f := fun j => ∫ x, ‖df j x‖ ^ 2)
      (fun j _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ i) : (∫ x, ‖df i x‖ ^ 2) ≤ T).trans (le_add_of_nonneg_left hM)
  have hnorm : ‖z‖ ^ 2 = ∫ x in Metric.ball 0 R, ‖F x‖ ^ 2 := by
    dsimp only [z]
    rw [Lp.norm_toLp]
    exact toReal_eLpNorm_sq (hF.memLp.restrict (s := Metric.ball (0 : R3) R))
  have hinner (w : BallL2 R) : inner ℂ z w = ∫ x, inner ℂ (F x) (extendBall w x) :=
    inner_extendBall hF.memLp w
  have hbound := hcontrol z hz
  simp only [hnorm, hinner, F, integral_norm_sq_smul, integral_inner_sq_smul,
    ← Finset.mul_sum] at hbound
  rw [hc, ← div_eq_inv_mul] at hbound
  have hu := (div_le_iff₀ hp).1 hbound
  change _ ≤ 2 * r * (M + T) + _
  refine hu.trans_eq ?_
  rw [add_mul]
  congr 1
  rw [mul_assoc]
  congr 1
  calc
    _ = ((M + T)⁻¹ * (M + T)) * (∑ w ∈ t, ‖∫ x, inner ℂ (f x) (extendBall w x)‖ ^ 2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hzero, one_mul]


/-- For each positive threshold, the attractive one-body Coulomb form is
bounded below by the negative threshold times the (L²) mass minus a
nonnegative bounded finite-rank quadratic form. -/
theorem exists_coulomb_finite_rank_lower (mol : Molecule) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → R3 → ℂ),
      (∀ i ∈ F, 0 ≤ c i) ∧ (∀ i ∈ F, MemLp (g i) 2 volume) ∧
      (∀ i ∈ F, (∫ x, ‖g i x‖ ^ 2) ≤ 1) ∧
      ∀ f : R3 → ℂ, IsTest f →
        -(δ * (∫ x, ‖f x‖ ^ 2)) -
          ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤
            potentialForm (fun x => -mol.potential x) f := by
  classical
  obtain ⟨C, R, hC, hattract⟩ := exists_attraction_le_localMass mol
    (ε := 1 / 4) (η := δ / 2) (by norm_num) (by positivity)
  let e := min (1 / 4 : ℝ) (δ / 2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  let r := e / (2 * (C + 1))
  have hr : 0 < r := by positivity
  have habsorb : C * (2 * r) ≤ e := by
    have hC1 : 0 < C + 1 := by positivity
    have h : C * e / (C + 1) ≤ e := by
      apply (div_le_iff₀ hC1).2
      nlinarith
    dsimp only [r]
    convert h using 1
    field_simp
  obtain ⟨t, ht, hlocal⟩ := exists_localMass_le_finiteRank R r hr
  let m := Fintype.card ↥t
  let ix : Fin m ≃ ↥t := (Fintype.equivFin ↥t).symm
  let g (i : ℕ) : R3 → ℂ := if hi : i < m then extendBall (ix ⟨i, hi⟩).1 else 0
  let c : ℝ := C * (4 * r)⁻¹
  have hc : 0 ≤ c := by positivity
  refine ⟨Finset.range m, fun _ => c, g, fun _ _ => hc, ?_, ?_, ?_⟩
  · intro i hi
    have him : i < m := Finset.mem_range.1 hi
    simpa only [g, dite_eq_left him] using memLp_extendBall (ix ⟨i, him⟩).1
  · intro i hi
    have him : i < m := Finset.mem_range.1 hi
    have hw := ht (ix ⟨i, him⟩).1 (ix ⟨i, him⟩).2
    simpa only [g, dite_eq_left him, integral_norm_sq_extendBall] using
      (show ‖(ix ⟨i, him⟩).1‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg (ix ⟨i, him⟩).1])
  · intro f hf
    have hgrad := hf.hasH1Gradient
    let M : ℝ := ∫ x, ‖f x‖ ^ 2
    let T : ℝ := ∑ i, ∫ x, ‖partialDeriv i f x‖ ^ 2
    let P : ℝ := ∫ x, mol.potential x * ‖f x‖ ^ 2
    let S : ℝ := ∑ w ∈ t, ‖∫ x, inner ℂ (f x) (extendBall w x)‖ ^ 2
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hP : P ≤ (1 / 4) * T + (δ / 2) * M +
        C * (2 * r * (M + T) + (4 * r)⁻¹ * S) :=
      (hattract hgrad).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hlocal hgrad) hC) _)
    have hmass := mul_le_mul_of_nonneg_right (habsorb.trans (min_le_right _ _)) hM
    have hkin := mul_le_mul_of_nonneg_right (habsorb.trans (min_le_left _ _)) hT
    have hform : potentialForm (fun x => -mol.potential x) f = 1 / 2 * T - P := by
      unfold potentialForm
      simp_rw [neg_mul]
      rw [integral_neg, integral_finsetSum Finset.univ
        (fun i _ => (hgrad.memLp_gradient i).integrable_norm_pow two_ne_zero)]
      rfl
    have hsum : (∑ i ∈ Finset.range m, ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2) = S := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [g, Fin.isLt, dite_eq_left]
      exact (Equiv.sum_comp ix (fun w => ‖∫ x, inner ℂ (f x) (extendBall w.1 x)‖ ^ 2)).trans
        (Finset.sum_coe_sort t (fun w => ‖∫ x, inner ℂ (f x) (extendBall w x)‖ ^ 2))
    rw [hform, ← Finset.mul_sum, hsum]
    change -(δ * M) - c * S ≤ 1 / 2 * T - P
    dsimp only [c]
    nlinarith

/-- The same finite-rank lower bound holds at every finite value of the
closed attractive one-body form. -/
theorem exists_closed_coulomb_finite_rank_lower (mol : Molecule) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (F : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → R3 → ℂ),
      (∀ i ∈ F, 0 ≤ c i) ∧ (∀ i ∈ F, MemLp (g i) 2 volume) ∧
      (∀ i ∈ F, (∫ x, ‖g i x‖ ^ 2) ≤ 1) ∧
      ∀ (f : R3 → ℂ) (u : ℝ), MemLp f 2 volume →
        HasClosedFormValue (fun x => -mol.potential x) f u →
        -(δ * (∫ x, ‖f x‖ ^ 2)) -
          ∑ i ∈ F, c i * ‖∫ x, inner ℂ (f x) (g i x)‖ ^ 2 ≤ u := by
  obtain ⟨F, c, g, hc, hg, hn, hcore⟩ := exists_coulomb_finite_rank_lower mol δ hδ
  exact ⟨F, c, g, hc, hg, hn, fun _ _ hf hu =>
    finite_rank_lower_of_core F c g hg hcore hf hu⟩

/-- The one-body estimate removes the finite-rank premise in the scalar
sublinearity argument. The sector transfer and monotonicity are separate. -/
theorem integerGroundEnergy_ratio_tendsto_of_attractionTransfer {mol : Molecule}
    (hmono : Antitone (groundEnergy mol)) (transfer : SectorAttractionTransfer mol) :
    Tendsto (fun n : ℕ => (groundEnergy mol n).toReal / (n : ℝ)) atTop (𝓝 0) :=
  integerGroundEnergy_ratio_tendsto_of_finiteRank hmono transfer
    (exists_coulomb_finite_rank_lower mol)

end MolecularGround.Fractional
