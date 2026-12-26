module

public import MolecularGround.Analysis.KineticChange
public import MolecularGround.Analysis.WeakLimits

/-!
# The least kinetic energy of a density is attained

Take density matrices with the density `ρ` whose kinetic energies tend to the infimum, and write
them as symmetric factors `U k` with values in `L²(ℝ³)`. A subsequence converges weakly. Its
components `⟪U k, p⟫` have bounded gradients and lie below `‖p‖ √ρ`, so they converge in `L²`
(`l2Limit_of_weak`). By the symmetry this says that the integrals `∫ p U k` converge in norm. So the
averages of `U k` converge in norm at every point, and the same argument gives the convergence of
`U k` in `L²`. The limit is a factor with the density `ρ` and the least kinetic energy.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public section

namespace MolecularGround

/-- **Limits of symmetric factors.** -/
lemma exists_factor_limit {ρ : R3 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {U : ℕ → R3 → Lp ℝ 2 (volume : Measure R3)}
    {G : ℕ → Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)} {T : ℕ → ℝ} {m : ℝ}
    (h : ∀ k, IsFactor (U k) (G k) ρ (T k)) (hT : Tendsto T atTop (𝓝 m))
    (hs : ∀ k, ∀ p q : Lp ℝ 2 (volume : Measure R3),
      ⟪∫ x, p x • U k x, q⟫_ℝ = ⟪∫ x, q x • U k x, p⟫_ℝ) :
    ∃ (V : R3 → Lp ℝ 2 (volume : Measure R3)) (K : Fin 3 → R3 → Lp ℝ 2 (volume : Measure R3)),
      IsFactor V K ρ m := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hU : ∀ k, ∫ x, ‖U k x‖ ^ 2 = ∫ x, ρ x := fun k => integral_congr_ae (h k).density
  have hG0 : ∀ k a, 0 ≤ ∫ x, ‖G k a x‖ ^ 2 := fun k a => integral_nonneg fun x => sq_nonneg _
  have hG : ∀ k a, ∫ x, ‖G k a x‖ ^ 2 ≤ 2 * T k := fun k a => by
    have h1 := Finset.single_le_sum (fun a _ => hG0 k a) (Finset.mem_univ a)
    linarith [(h k).kinetic]
  obtain ⟨M, hM⟩ := hT.bddAbove_range
  have hM' : ∀ k, T k ≤ M := fun k => hM ⟨k, rfl⟩
  have hN : 0 ≤ ∫ x, ρ x := integral_nonneg hρ0
  have hM0 : 0 ≤ M := by linarith [hG0 0 0, hG 0 0, hM' 0]
  obtain ⟨φ, u, hφ, hu, hw, hle⟩ := exists_weakLimit (𝕜 := ℝ) (κ := Option (Fin 3))
    (v := fun o k => o.elim (U k) fun a => G k a) (C := √((∫ x, ρ x) + 2 * M))
    (fun o k => by cases o; exacts [(h k).gradient.memLp, (h k).gradient.memLp_gradient _])
    (fun o k => by
      refine Real.le_sqrt_of_sq_le ?_
      cases o with
      | none =>
        rw [Option.elim_none, toReal_eLpNorm_sq (h k).gradient.memLp, hU]
        linarith
      | some a =>
        rw [Option.elim_some, toReal_eLpNorm_sq ((h k).gradient.memLp_gradient a)]
        linarith [hG k a, hM' k])
  -- the weak limits of the integrals
  have hint : ∀ {v : R3 → Lp ℝ 2 (volume : Measure R3)} {w : R3 → ℝ} (q), MemLp v 2 volume →
      MemLp w 2 volume → ∫ x, ⟪v x, (w x : ℝ) • q⟫_ℝ = ⟪∫ x, w x • v x, q⟫_ℝ := fun q hv hw' => by
    rw [← real_inner_comm, ← integral_inner (L2Limit.integrable_smul hw' hv)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm q]
  simp only [RCLike.ofReal_real_eq_id, id] at hw
  have hweak : ∀ (w : R3 → ℝ) (q : Lp ℝ 2 (volume : Measure R3)), MemLp w 2 volume →
      Tendsto (fun k => ⟪∫ x, w x • U (φ k) x, q⟫_ℝ) atTop (𝓝 ⟪∫ x, w x • u none x, q⟫_ℝ) :=
    fun w q hw' => by
      simpa only [Option.elim_none, hint q (hu none) hw', hint q (h _).gradient.memLp hw'] using
        hw none w q hw'
  have hgrad : HasH1Gradient (u none) fun a => u (some a) := by
    refine ⟨hu none, fun a => hu _, fun η hη a => ext_inner_right ℝ fun q => ?_⟩
    refine tendsto_nhds_unique (hweak _ q (hη.partialDeriv a).memLp) ?_
    have h1 := (hw (some a) η q hη.memLp).neg
    simp only [Option.elim_some, hint q (hu (some a)) hη.memLp,
      hint q ((h _).gradient.memLp_gradient a) hη.memLp, ← inner_neg_left] at h1
    exact h1.congr fun k => by rw [(h (φ k)).gradient.weak η hη a]
  have hsym : ∀ p q : Lp ℝ 2 (volume : Measure R3),
      ⟪∫ x, p x • u none x, q⟫_ℝ = ⟪∫ x, q x • u none x, p⟫_ℝ := fun p q =>
    tendsto_nhds_unique (hweak p q (Lp.memLp p))
      ((hweak q p (Lp.memLp q)).congr fun k => (hs (φ k) p q).symm)
  have hsum : (∫ x, ‖u none x‖ ^ 2) + ∑ a, ∫ x, ‖u (some a) x‖ ^ 2 ≤ (∫ x, ρ x) + 2 * m := by
    rw [← Fintype.sum_option fun o => ∫ x, ‖u o x‖ ^ 2]
    refine hle (fun k => (∫ x, ρ x) + 2 * T k) _ (fun k => ?_) ((hT.const_mul 2).const_add _)
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hU]
    linarith [(h k).kinetic]
  have hbound : ∀ a, ∫ x, ‖u (some a) x‖ ^ 2 ≤ (∫ x, ρ x) + 2 * M := fun a => by
    have h1 := Finset.single_le_sum (f := fun a => ∫ x, ‖u (some a) x‖ ^ 2)
      (fun a _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ a)
    have h2 : 0 ≤ ∫ x, ‖u none x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith [le_of_tendsto hT (.of_forall hM')]
  have hbound' : ∀ k a, ∫ x, ‖G k a x‖ ^ 2 ≤ (∫ x, ρ x) + 2 * M := fun k a => by
    linarith [hG k a, hM' k]
  -- the components converge
  have hcomp : ∀ p : Lp ℝ 2 (volume : Measure R3), L2Limit Set.univ
      (fun k x => ⟪p, U (φ k) x⟫_ℝ) fun x => ⟪p, u none x⟫_ℝ := fun p => by
    have h1 : ∀ {v : R3 → Lp ℝ 2 (volume : Measure R3)}, MemLp v 2 volume →
        ∫ x, ‖v x‖ ^ 2 ≤ (∫ x, ρ x) + 2 * M →
        ∫ x, ‖⟪p, v x⟫_ℝ‖ ^ 2 ≤ ‖p‖ ^ 2 * ((∫ x, ρ x) + 2 * M) := fun {v} hv hv' => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))
      rw [← integral_const_mul]
      refine integral_mono ((hv.const_inner p).integrable_norm_pow two_ne_zero)
        ((hv.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    refine l2Limit_of_weak (D := fun x => ‖p‖ ^ 2 * ρ x)
      (fun k => (h (φ k)).gradient.clm (innerSL ℝ p)) (hgrad.clm (innerSL ℝ p))
      (fun k a => h1 ((h _).gradient.memLp_gradient a) (hbound' _ a))
      (fun a => h1 (hu _) (hbound a)) (hρ.const_mul _)
      (fun x => mul_nonneg (sq_nonneg _) (hρ0 x)) (fun k => ?_) fun w hw' => ?_
    · filter_upwards [(h (φ k)).density] with x hx
      rw [← hx, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    · have h2 : ∀ {v : R3 → Lp ℝ 2 (volume : Measure R3)}, MemLp v 2 volume →
          ∫ x, w x • ⟪p, v x⟫_ℝ = ⟪∫ x, w x • v x, p⟫_ℝ := fun hv => by
        rw [← hint p hv hw'.memLp]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [real_inner_smul_right, real_inner_comm p, smul_eq_mul]
      simp only [h2 (hu none), h2 (h _).gradient.memLp]
      exact hweak w p hw'.memLp
  -- so the integrals converge in norm
  have hnorm : ∀ w : R3 → ℝ, MemLp w 2 volume →
      Tendsto (fun k => ∫ x, w x • U (φ k) x) atTop (𝓝 (∫ x, w x • u none x)) := fun w hw' => by
    set p := hw'.toLp w
    have e1 : ∀ v : R3 → Lp ℝ 2 (volume : Measure R3), ∫ x, w x • v x = ∫ x, p x • v x := fun v =>
      integral_congr_ae (hw'.coeFn_toLp.mono fun x hx => by simp only [p, hx])
    simp only [e1]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (hcomp p).tendsto_integral_sq_sub.sqrt
    rw [Real.sqrt_zero] at h1
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le ?_) h1
    set y := (∫ x, p x • U (φ k) x) - ∫ x, p x • u none x
    have hd := ((hcomp p).memLp k).sub (hcomp p).memLp_limit
    have hy := Lp.memLp y
    have e2 : ‖y‖ ^ 2 = ∫ x, y x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [RCLike.inner_apply, conj_trivial, sq])
    have e3 : ‖y‖ ^ 2 = ∫ x, y x * (⟪p, U (φ k) x⟫_ℝ - ⟪p, u none x⟫_ℝ) := by
      have e4 : ∀ {v : R3 → Lp ℝ 2 (volume : Measure R3)}, MemLp v 2 volume →
          ⟪∫ x, y x • v x, p⟫_ℝ = ∫ x, y x * ⟪p, v x⟫_ℝ := fun hv => by
        rw [← hint p hv hy]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [real_inner_smul_right, real_inner_comm p]
      have h2 : ‖y‖ ^ 2 = ⟪∫ x, p x • U (φ k) x, y⟫_ℝ - ⟪∫ x, p x • u none x, y⟫_ℝ := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have i1 : Integrable fun x => y x * ⟪p, U (φ k) x⟫_ℝ :=
        hy.integrable_mul ((hcomp p).memLp k)
      have i2 : Integrable fun x => y x * ⟪p, u none x⟫_ℝ :=
        hy.integrable_mul (hcomp p).memLp_limit
      rw [h2, hs, hsym, e4 (h _).gradient.memLp, e4 (hu none), ← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun x => (mul_sub _ _ _).symm)
    have i1 : Integrable fun x => y x ^ 2 / 2 := hy.integrable_sq.div_const 2
    have i2 : Integrable fun x => ‖⟪p, U (φ k) x⟫_ℝ - ⟪p, u none x⟫_ℝ‖ ^ 2 / 2 :=
      (hd.integrable_norm_pow two_ne_zero).div_const 2
    have h2 : ‖y‖ ^ 2 ≤ ∫ x, (y x ^ 2 / 2 + ‖⟪p, U (φ k) x⟫_ℝ - ⟪p, u none x⟫_ℝ‖ ^ 2 / 2) := by
      rw [e3]
      refine integral_mono (hy.integrable_mul hd) (i1.add i2) fun x => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (y x - (⟪p, U (φ k) x⟫_ℝ - ⟪p, u none x⟫_ℝ))]
    rw [integral_add i1 i2, integral_div, integral_div, ← e2] at h2
    linarith
  have hlim : L2Limit Set.univ (fun k => U (φ k)) (u none) :=
    l2Limit_of_weak (fun k => (h (φ k)).gradient) hgrad (fun k => hbound' (φ k)) hbound hρ hρ0
      (fun k => (h (φ k)).density.mono fun x hx => hx.le) fun w hw' => hnorm w hw'.memLp
  have hdens : ∀ᵐ x, ‖u none x‖ ^ 2 = ρ x := by
    obtain ⟨χ, -, h1⟩ := hlim.exists_subseq
    filter_upwards [h1, ae_all_iff.2 fun k => (h k).density] with x hx hx'
    refine tendsto_nhds_unique (hx.norm.pow 2) ?_
    simp only [hx', tendsto_const_nhds]
  refine ⟨u none, fun a => u (some a), hgrad, hdens, ?_, fun κ hκ => ?_⟩
  · rw [integral_congr_ae hdens] at hsum
    linarith
  · refine le_of_tendsto ((hlim.tendsto_integral_smul hκ).norm.pow 2) (.of_forall fun k => ?_)
    exact (h (φ k)).cap κ hκ

/-- **The least kinetic energy is attained.** -/
theorem exists_least_kineticEnergy {N : ℕ} {ρ : R3 → ℝ} (hρ : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hN : ∫ x, ρ x = N)
    (hne : ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity ρ ∧ γ.HasKineticEnergy T) :
    ∃ (γ : DensityMatrix ℝ N) (T : ℝ), γ.HasDensity ρ ∧ γ.HasKineticEnergy T ∧
      ∀ (γ' : DensityMatrix ℝ N) (T' : ℝ), γ'.HasDensity ρ → γ'.HasKineticEnergy T' → T ≤ T' := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let S : Set ℝ := {T | ∃ γ : DensityMatrix ℝ N, γ.HasDensity ρ ∧ γ.HasKineticEnergy T}
  have hS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro T ⟨γ, -, g, -, h⟩
    exact h.nonneg fun i => mul_nonneg (γ.occupation_nonneg i) (by positivity)
  have hS' : S.Nonempty := by
    obtain ⟨γ, T, h1, h2⟩ := hne
    exact ⟨T, γ, h1, h2⟩
  obtain ⟨T, -, hT, hTS⟩ := exists_seq_tendsto_sInf hS' hS
  choose γ h1 h2 using hTS
  choose U G h3 h4 using fun k => (γ k).exists_factor (h1 k) (h2 k)
  obtain ⟨V, K, h5⟩ := exists_factor_limit hρ hρ0 h3 hT h4
  obtain ⟨γ', T', h6, h7, h8⟩ := h5.exists_densityMatrix hN
  exact ⟨γ', T', h6, h7, fun γ'' T'' h9 h10 => h8.trans (csInf_le hS ⟨γ'', h9, h10⟩)⟩

end MolecularGround
