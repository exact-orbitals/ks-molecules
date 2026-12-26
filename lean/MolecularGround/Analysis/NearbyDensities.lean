module

public import MolecularGround.Analysis.KineticChange
public import MolecularGround.Analysis.SpreadFrames
public import MolecularGround.Analysis.VariationProducts

/-!
# Densities close to a given one have a bounded kinetic energy

Let `ρ` be a continuous positive density with `√ρ ∈ H¹`, and let `u` be a variation of size at most
`1/2` with `∫ ρ u = 0`. Then `f = √(1 + u) √ρ` is in `H¹` by the chain rule, and `f² = ρ (1 + u)`.
Finitely many smooth functions `a p` with `∑ a p ² = 1` spread `ρ` so much that the function
`x ↦ (a p x * f x)ₚ` is a factor of a density matrix. Its density is `ρ (1 + u)`, and its kinetic
energy has a bound that does not depend on `u`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

public section

namespace MolecularGround

/-- A bounded smooth function that is `√(1 + t)` for `|t| ≤ 1/2`. -/
private lemma exists_smooth_root : ∃ (Φ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ Φ ∧ (∀ t, |Φ t| ≤ C) ∧
    (∀ t, |deriv Φ t| ≤ C) ∧ ∀ t, |t| ≤ 1 / 2 → Φ t ^ 2 = 1 + t := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have h0 : ∀ t, |b t * t| ≤ 3 / 4 := fun t => by
    by_cases ht : |t| ≤ 3 / 4
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc b t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right b.le_one (abs_nonneg t)
        _ ≤ 3 / 4 := by rwa [one_mul]
    · rw [b.zero_of_le_dist (by simpa [b] using (not_le.1 ht).le)]
      norm_num
  have hpos : ∀ t, 0 < 1 + b t * t := fun t => by linarith [(abs_le.1 (h0 t)).1]
  have hs : ContDiff ℝ ∞ fun t => √(1 + b t * t) :=
    (contDiff_const.add (b.contDiff.mul contDiff_id)).sqrt fun t => (hpos t).ne'
  have hc : HasCompactSupport fun t => √(1 + b t * t) - 1 := by
    refine b.hasCompactSupport.mono fun t ht hb => ht ?_
    simp [hb]
  have hd : deriv (fun t => √(1 + b t * t) - 1) = deriv fun t => √(1 + b t * t) := by
    ext t
    exact deriv_sub_const _
  have hc' := hc.deriv
  rw [hd] at hc'
  obtain ⟨M, hM⟩ := (hs.continuous_deriv (by simp)).bounded_above_of_compact_support hc'
  refine ⟨_, max 2 M, hs, fun t => (?_ : _ ≤ (2 : ℝ)).trans (le_max_left _ _),
    fun t => (hM t).trans (le_max_right _ _), fun t ht => ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num)]
    linarith [(abs_le.1 (h0 t)).2]
  · rw [Real.sq_sqrt (hpos t).le, b.one_of_mem_closedBall (by simpa [b] using ht), one_mul]

/-- **A competitor.** Densities close to `ρ` have a density matrix with bounded kinetic energy. -/
theorem exists_bounded_kineticEnergy {ρ : R3 → ℝ} {N : ℕ} (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) (hi : Integrable ρ) (hN : ∫ x, ρ x = N)
    {ds : Fin 3 → R3 → ℝ} (hs : HasH1Gradient (fun x => √(ρ x)) ds) :
    ∃ C, ∀ u g, IsRelativeVariation ρ u g → variationSize ρ u g ≤ 1 / 2 → ∫ x, ρ x * u x = 0 →
      ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity (fun x => ρ x * (1 + u x)) ∧
        γ.HasKineticEnergy T ∧ T ≤ C := by
  classical
  obtain ⟨Φ, B, hΦ, hB, hB', hroot⟩ := exists_smooth_root
  obtain ⟨κ, _, a, L, ha, ha1, haL, hframe⟩ := exists_spread_frame hi
  have hsρ : ∀ x, √(ρ x) ^ 2 = ρ x := fun x => Real.sq_sqrt (hρ0 x).le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨1 / 2 * ∑ c, (4 * B ^ 2 * ((∫ x, ds c x ^ 2) + 1 / 4) +
    2 * (Fintype.card κ * L ^ 2) * N), fun u g h hsize hu => ?_⟩
  have hu1 : ∀ᵐ x, |u x| ≤ 1 / 2 := h.abs_le.mono fun x hx => hx.trans
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hsize)
  have hgi : ∀ c, ∫ x, ρ x * g c x ^ 2 ≤ 1 / 4 := fun c => by
    have h1 : √(∫ x, ρ x * ∑ a, g a x ^ 2) ≤ 1 / 2 :=
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsize
    have h2 := (Real.sqrt_le_left (by norm_num)).1 h1
    refine (integral_mono (h.integrable c) ?_ fun x => ?_).trans (h2.trans (by norm_num))
    · simpa only [Finset.mul_sum] using integrable_finsetSum _ fun a _ => h.integrable a
    · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a => g a x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)) (hρ0 x).le
  have hf := (h.comp hρ hρ0 hΦ hB hB').hasH1Gradient_mul hρ hρ0 hs (C := 1)
    (ae_of_all _ fun x => by rw [one_mul, hsρ])
  set f := fun x => Φ (u x) * √(ρ x) with hfdef
  set df := fun c x => Φ (u x) * ds c x + deriv Φ (u x) * g c x * √(ρ x) with hdf
  have hf2 : ∀ᵐ x, f x ^ 2 = ρ x * (1 + u x) := hu1.mono fun x hx => by
    simp only [hfdef, mul_pow, hsρ, hroot _ hx]
    ring
  have hσ : Integrable fun x => ρ x * (1 + u x) :=
    (hf.memLp.integrable_sq).congr hf2
  have hσN : ∫ x, ρ x * (1 + u x) = N := by
    have i1 : Integrable fun x => ρ x * u x :=
      (hσ.sub hi).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)
    simp only [mul_add, mul_one]
    rw [integral_add hi i1, hu, hN, add_zero]
  -- the orbitals
  have hal : ∀ p x, |a p x| ≤ 1 := fun p x => by
    rw [← sq_le_one_iff_abs_le_one, ← ha1 x]
    exact Finset.single_le_sum (f := fun p => a p x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ p)
  have hmul : ∀ {b v : R3 → ℝ} {M : ℝ}, Continuous b → (∀ x, |b x| ≤ M) →
      MemLp v 2 volume → MemLp (fun x => b x • v x) 2 volume := fun hb hb' hv =>
    hv.of_le_mul (hb.aestronglyMeasurable.smul hv.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb' x) (norm_nonneg _))
  have hE : ∀ p, HasH1Gradient (fun x => a p x • f x)
      fun c x => a p x • df c x + partialDeriv c (a p) x • f x := fun p =>
    ⟨hmul (ha p).continuous (hal p) hf.memLp, fun c =>
      (hmul (ha p).continuous (hal p) (hf.memLp_gradient c)).add
        (hmul (contDiff_partialDeriv (ha p) c).continuous (haL p c) hf.memLp),
      hf.weak_smul (ha p)⟩
  let e : κ → ℝ →L[ℝ] EuclideanSpace ℝ κ := fun p =>
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single p 1)
  have hU := HasH1Gradient.sum Finset.univ fun p _ => (hE p).clm (e p)
  have hsum : ∀ c : κ → ℝ, ∑ p, e p (c p) = WithLp.toLp 2 c := fun c => by
    ext q
    simp [e, ContinuousLinearMap.toSpanSingleton_apply, Finset.sum_apply, Pi.single_apply]
  have hnorm : ∀ c : κ → ℝ, ‖∑ p, e p (c p)‖ ^ 2 = ∑ p, c p ^ 2 := fun c => by
    rw [hsum, EuclideanSpace.real_norm_sq_eq]
  have hfac : IsFactor _ _ (fun x => ρ x * (1 + u x)) (1 / 2 * ∑ c, (4 * B ^ 2 *
      ((∫ x, ds c x ^ 2) + 1 / 4) + 2 * (Fintype.card κ * L ^ 2) * N)) :=
    ⟨hU, ?_, ?_, ?_⟩
  · obtain ⟨γ, T, h1, h2, h3⟩ := hfac.exists_densityMatrix hσN
    exact ⟨γ, T, h1, h2, h3⟩
  · refine hf2.mono fun x hx => ?_
    rw [hnorm, ← hx]
    simp only [smul_eq_mul, mul_pow, ← Finset.sum_mul, ha1, one_mul]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by norm_num)
    have i1 := (hs.memLp_gradient c).integrable_sq
    have i2 := h.integrable c
    have i12 : Integrable fun x => ds c x ^ 2 + ρ x * g c x ^ 2 := i1.add i2
    have i3 : Integrable fun x => 4 * B ^ 2 * (ds c x ^ 2 + ρ x * g c x ^ 2) +
        2 * (Fintype.card κ * L ^ 2) * (ρ x * (1 + u x)) :=
      (i12.const_mul _).add (hσ.const_mul _)
    have hle : ∀ᵐ x, ‖∑ p, e p (a p x • df c x + partialDeriv c (a p) x • f x)‖ ^ 2 ≤
        4 * B ^ 2 * (ds c x ^ 2 + ρ x * g c x ^ 2) +
          2 * (Fintype.card κ * L ^ 2) * (ρ x * (1 + u x)) := hf2.mono fun x hx => by
      have h1 : ∀ p, (a p x • df c x + partialDeriv c (a p) x • f x) ^ 2 ≤
          a p x ^ 2 * (2 * df c x ^ 2) + 2 * L ^ 2 * f x ^ 2 := fun p => by
        have h2 := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (haL p c x)).1
          (abs_le.1 (haL p c x)).2) (sq_nonneg (f x))
        simp only [smul_eq_mul]
        nlinarith [sq_nonneg (a p x * df c x - partialDeriv c (a p) x * f x)]
      have h3 : df c x ^ 2 ≤ 2 * B ^ 2 * (ds c x ^ 2 + ρ x * g c x ^ 2) := by
        have h4 := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hB (u x))).1
          (abs_le.1 (hB (u x))).2) (sq_nonneg (ds c x))
        have h5 := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hB' (u x))).1
          (abs_le.1 (hB' (u x))).2) (mul_nonneg (hρ0 x).le (sq_nonneg (g c x)))
        have h6 : (deriv Φ (u x) * (g c x * √(ρ x))) ^ 2 =
            deriv Φ (u x) ^ 2 * (ρ x * g c x ^ 2) := by
          rw [mul_pow, mul_pow, hsρ]
          ring
        have h7 := sq_nonneg (Φ (u x) * ds c x - deriv Φ (u x) * (g c x * √(ρ x)))
        simp only [hdf]
        nlinarith
      rw [hnorm]
      refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha1, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hx]
      linarith
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) i3 hle).trans ?_
    rw [integral_add (i12.const_mul _) (hσ.const_mul _), integral_const_mul,
      integral_const_mul, integral_add i1 i2, hσN]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (hgi c) _)
      (by positivity)) _
  · intro k hk
    have hU2 := hU.memLp
    have hint := L2Limit.integrable_smul hk hU2
    set w := ∫ x, k x • ∑ p, e p (a p x • f x) with hw
    have hA : ∫ x, ρ x * (∑ p, w p * a p x) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact hframe w
    have hAc : Continuous fun x => ∑ p, w p * a p x :=
      continuous_finsetSum _ fun p _ => continuous_const.mul (ha p).continuous
    have hAw : ∀ x, (∑ p, w p * a p x) ^ 2 ≤ ‖w‖ ^ 2 := fun x => by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => w p) fun p => a p x
      rwa [ha1, mul_one, ← EuclideanSpace.real_norm_sq_eq] at this
    have hiA : Integrable fun x => ρ x * (∑ p, w p * a p x) ^ 2 :=
      (hi.mul_const (‖w‖ ^ 2)).mono' (hρ.mul (hAc.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (hρ0 x).le (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hAw x) (hρ0 x).le)
    have h1 : ‖w‖ ^ 2 = ∫ x, k x * (f x * ∑ p, w p * a p x) := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [hw]
      rw [← integral_inner hint w]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change ⟪w, k x • ∑ p, e p (a p x • f x)⟫_ℝ = _
      rw [hsum, real_inner_smul_right, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have h2 : ∀ᵐ x, k x * (f x * ∑ p, w p * a p x) ≤
        k x ^ 2 + 3 / 8 * (ρ x * (∑ p, w p * a p x) ^ 2) := by
      filter_upwards [hf2, hu1] with x hx hx1
      have h3 : f x ^ 2 * (∑ p, w p * a p x) ^ 2 ≤
          3 / 2 * (ρ x * (∑ p, w p * a p x) ^ 2) := by
        rw [hx]
        have := mul_le_mul_of_nonneg_left (abs_le.1 hx1).2
          (mul_nonneg (hρ0 x).le (sq_nonneg (∑ p, w p * a p x)))
        linarith
      nlinarith [sq_nonneg (k x - f x * (∑ p, w p * a p x) / 2)]
    have h4 : ‖w‖ ^ 2 ≤ (∫ x, k x ^ 2) + 3 / 8 * ‖w‖ ^ 2 := by
      have i1 := hk.integrable_sq
      have i2 := hiA.const_mul (3 / 8)
      calc ‖w‖ ^ 2 = ∫ x, k x * (f x * ∑ p, w p * a p x) := h1
        _ ≤ ∫ x, (k x ^ 2 + 3 / 8 * (ρ x * (∑ p, w p * a p x) ^ 2)) := by
          refine integral_mono_ae ?_ (i1.add i2) h2
          have := L2Limit.integrable_smul hk (hmul hAc
            (fun x => abs_le_of_sq_le_sq (hAw x) (norm_nonneg w)) hf.memLp)
          simpa only [smul_eq_mul, mul_comm (f _)] using this
        _ = (∫ x, k x ^ 2) + 3 / 8 * ∫ x, ρ x * (∑ p, w p * a p x) ^ 2 := by
          rw [integral_add i1 i2, integral_const_mul]
        _ ≤ _ := by linarith
    linarith [sq_nonneg ‖w‖]

end MolecularGround
