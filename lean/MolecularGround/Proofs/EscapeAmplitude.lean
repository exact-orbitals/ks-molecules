module

public import MolecularGround.Analysis.CommonWeight
public import MolecularGround.Analysis.EscapeNoFaster
public import MolecularGround.Analysis.FreeConeSystem
public import MolecularGround.Analysis.OneElectronLevels
public import MolecularGround.Proofs.ConeExpansion
public import MolecularGround.Proofs.EscapeExists
public import MolecularGround.Proofs.IonAtInfinity
public import MolecularGround.Proofs.KernelEstimate
public import MolecularGround.Proofs.LocalCompactness
public import MolecularGround.Proofs.SlowVariation
public import MolecularGround.Proofs.StayingEstimate
public import MolecularGround.Proofs.WeightedIdentity

/-!
# The amplitude of an eigenvector when all electrons leave

Let all electrons leave in the directions of an open cone `𝒞`, at the rate `D`. Then
`e^{D|X|} |X|^γ Ψ(X)` at `X = R Y` has a limit as `R → ∞`, in the sense of averages against test
functions of `Y` on `𝒞`. The limit `A` depends only on the direction of `Y`. It is smooth on `𝒞` and
is zero on no open cone (`IsEscape.exists_amplitude`).

The limit is the first coefficient of the expansion on the cone. If it were zero on an open cone,
then all coefficients would be, and `Ψ` would decay faster there.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {mol : Molecule} {e : Division n m q} {D : ℝ} {𝒞 : Set (Config m)}

/-- The averages as integrals over the dilated configurations. -/
lemma Division.IsAveraged.family_ae {γ : Config m → ℝ} (hγ : IsConeExponent 𝒞 γ)
    {v : Config n → ℂ} (hv : e.IsAveraged 𝒞 v) (D l : ℝ) (a : OpenTest 𝒞) :
    (e.family hγ D v l a).toFun =ᵐ[volume] fun y => ∫ X,
      (a X * (Real.exp (D * ‖Real.exp l • X‖) * ‖Real.exp l • X‖ ^ γ X)) •
        v (e.join (Real.exp l • X) y) := by
  refine (hv.avg_ae _).trans (ae_of_all _ fun y => ?_)
  have h1 := Measure.integral_comp_smul (volume : Measure (Config m))
    (fun X => (expansionWeight D γ (Real.exp l • X) * a X) • v (e.join (Real.exp l • X) y))
    (Real.exp (-l))
  simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1
  have h2 : e.average (hγ.scaled D l a) v y = Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) •
      ∫ X, (expansionWeight D γ X * a (Real.exp (-l) • X)) • v (e.join X y) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    beta_reduce
    rw [smul_smul]
    refine congrArg (· • _) ?_
    exact mul_left_comm _ _ _
  beta_reduce
  rw [h2, h1, smul_smul, finrank_euclideanSpace, ← Real.exp_nat_mul, ← Real.exp_neg,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  rw [show -(Fintype.card (Fin m × Fin 3) * l) + -(Fintype.card (Fin m × Fin 3) * -l) = 0 by ring,
    Real.exp_zero, one_smul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  beta_reduce
  by_cases hX : X ∈ 𝒞
  · have h3 : 0 < ‖Real.exp l • X‖ :=
      norm_pos_iff.2 (hγ.cone.ne_zero _ (hγ.cone.exp_smul_mem l hX))
    have h4 : γ (Real.exp l • X) = γ X := by
      simpa using hγ.degree l X hX
    rw [expansionWeight, logPower, h4, Real.exp_add, Real.rpow_def_of_pos h3, mul_comm (γ X),
      mul_comm (a X)]
  · rw [a.eq_zero X fun h => hX (a.2.2 h), mul_zero, zero_mul]

namespace IsConeSystem

variable {ι : Type} {grade : ι → ℕ} {u : ι → Config n → ℂ} {γ : Config m → ℝ}
  {hγ : IsConeExponent 𝒞 γ} {Φ : ι → ℤ → ℝ → OpenTest 𝒞 → Decaying q}

/-- The term of the order zero of a series, if it has no logarithms, is an integral against its
coefficient. -/
lemma HasSystemSeries.apply_ae (hΦ : HasSystemSeries e hγ D grade u Φ) {i : ι} {t : ℤ} (ht : t = 0)
    (C : SeriesCoefficient (Φ i t))
    (hlog : ∀ X ∈ 𝒞, ∀ l, C.toLog.value l X = C.toLog.value 0 X) (l : ℝ) (a : OpenTest 𝒞) :
    (Φ i t l a).toFun =ᵐ[volume] fun y => ∫ X, a X • C.toLog.value 0 X y := by
  rw [C.apply_eq]
  refine (Decaying.sum_smul_ae _ _).trans (ae_of_all _ fun y => ?_)
  have h1 : ∀ j, Integrable fun X => a X • C.factor j l X := fun j =>
    a.integrable_smul hγ.cone.isOpen (C.contDiffOn_factor j l).continuousOn
  beta_reduce
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ => (h1 j).mul_const _]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  beta_reduce
  by_cases hX : X ∈ 𝒞
  · rw [← hlog X hX (l + Real.log ‖X‖), C.toLog_value, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := (hΦ.series i).density_homogeneous hγ.cone (e.family_add hγ D (u i)) C.indep
      C.contDiffOn_factor C.apply_eq j l hX
    have h3 : ‖X‖ ^ t = 1 := by rw [ht, zpow_zero]
    rw [h2, h3, one_smul, smul_mul_assoc]
  · simp only [a.eq_zero X fun h => hX (a.2.2 h), zero_smul, zero_mul, Finset.sum_const_zero]

/-- The averages of a function of order zero tend to the first term of its series. -/
lemma HasSystemSeries.tendsto_norm (hΦ : HasSystemSeries e hγ D grade u Φ) {i : ι} {t : ℤ}
    (hi : grade i = 0) (ht : t = 0) (a : OpenTest 𝒞) :
    Tendsto (fun l => ‖(e.family hγ D (u i) l a - Φ i t l a).1‖) atTop (𝓝 0) := by
  subst ht
  obtain ⟨k, w, B, hw, hB, h1⟩ := (hΦ.series i).order 0 (-1)
    (fun t ht => hΦ.eq_zero (by rwa [hi])) _ a.isCompact a.2.2 (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := a.exists_derivBound k
  have h2 : Tendsto (fun l : ℝ => B * M * Real.exp (-(1 / 2 * l))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul (B * M)
  refine squeeze_zero' (Eventually.of_forall fun l => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop 0] with l hl
  have h3 := h1 a M a.eq_zero hM l hl
  have h4 : Finset.Ioc (-1 : ℤ) 0 = {0} := rfl
  beta_reduce at h3
  rw [h4, Finset.sum_singleton, Int.cast_zero, zero_mul, Real.exp_zero, Complex.ofReal_one,
    one_smul, decayScale_norm] at h3
  have h5 := (eNorm_le_expNorm hw.le _).trans h3
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hB hM.nonneg) (Real.exp_pos _).le)] at h5
  refine h5.trans_eq ?_
  norm_num

end IsConeSystem

/-- If no electron stays, then the norm of a vector is the absolute value at the only point. -/
lemma Decaying.norm_eq (z : Decaying 0) : ‖z.1‖ = ‖z.toFun 0‖ := by
  have h1 : (volume : Measure (Config 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac _
  rw [Lp.norm_def, show eLpNorm z.1 2 volume = eLpNorm z.toFun 2 (Measure.dirac 0) by rw [← h1],
    eLpNorm_dirac _ _ (by norm_num), toReal_eNorm]

/-- **The amplitude.** Let all electrons leave in the directions of `𝒞`, at the rate `D`. Then
`e^{D|X|} |X|^γ Ψ(X)` at `X = R Y` tends to a function `A(Y)` as `R → ∞`, in the sense of averages
against test functions of `Y` on `𝒞`. The function `A` is smooth on `𝒞`, depends only on the
direction of `Y`, and is zero on no open cone. -/
theorem IsEscape.exists_amplitude {E : ℝ} {Ψ : Spins n → Config n → ℂ} {e : Division n m 0}
    (h : IsLocalizedEigenvector mol E Ψ) (he : IsEscape Ψ e D 𝒞) :
    ∃ A : Spins n → Config m → ℂ, (∀ σ, ContDiffOn ℝ ∞ (A σ) 𝒞) ∧
      (∀ σ, ∀ t : ℝ, 0 < t → ∀ X ∈ 𝒞, A σ (t • X) = A σ X) ∧
      (∀ σ (a : Config m → ℝ), IsTest a → tsupport a ⊆ 𝒞 →
        Tendsto (fun R : ℝ => ∫ Y,
          (a Y * (Real.exp (D * ‖R • Y‖) * ‖R • Y‖ ^ tagExponent mol 0 D Y)) •
            Ψ σ (e.join (R • Y) 0)) atTop (𝓝 (∫ Y, a Y • A σ Y))) ∧
      ∀ 𝒰 ⊆ 𝒞, IsDirectionCone 𝒰 → ∃ σ, ∃ X ∈ 𝒰, A σ X ≠ 0 := by
  -- the expansion
  have compact := localCompactness
  have levels := oneElectronLevels compact
  have identity := weightedIdentity
  have escape := escapeExists identity
  have staying := stayingEstimate identity
  have slow := slowVariation identity
  have ion := ionAtInfinity staying slow compact
  have weight := commonWeight escape ion levels
  have kernel := kernelEstimate identity compact
  have hsys := he.freeConeSystem escape ion h (Nat.zero_le 2)
  obtain ⟨Φ, hΦ⟩ := hsys.exists_series identity staying weight kernel
  set hγ := isConeExponent_tagExponent mol 0 D he.cone he.leaving_pos
  have C : ∀ i t, SeriesCoefficient (Φ i t) := fun i t =>
    (nonempty_seriesCoefficient he.cone.isOpen ((hΦ.series i).mem t)).some
  have hreg := fun i t => hsys.isRegular_toLog identity staying hγ hΦ i (C i t)
  have hlead := fun σ => hsys.leading_toLog identity staying hγ hΦ C σ
    fun i' hi' => absurd hi' (lt_irrefl 0)
  -- functions of no electron
  have hpoint : ∀ {P : Config 0 → Prop}, (∀ᵐ y, P y) → P 0 := fun {P} hP => by
    obtain ⟨y, hy⟩ := hP.exists
    rwa [Subsingleton.elim y 0] at hy
  have hlog : ∀ σ, ∀ X ∈ 𝒞, ∀ l, (C σ (((0 : ℕ) : ℤ) - (0 : ℕ))).toLog.value l X =
    (C σ (((0 : ℕ) : ℤ) - (0 : ℕ))).toLog.value 0 X := fun σ X hX => ((hlead σ).2 X hX).2
  refine ⟨fun σ X => (C σ (((0 : ℕ) : ℤ) - (0 : ℕ))).toLog.value 0 X 0, fun σ => ?_,
    fun σ t ht X hX => ?_, fun σ a ha ha𝒞 => ?_, fun 𝒰 h𝒰 h𝒰' => ?_⟩
  · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun p _ =>
      (((hreg σ _).smooth j p).const_smul _).mul contDiffOn_const
  · simp only [LogCoefficient.value, (hreg σ _).homogeneous _ _ t ht X hX]
  · let b : OpenTest 𝒞 := ⟨a, ha, ha𝒞⟩
    have h1 := (IsConeSystem.HasSystemSeries.tendsto_norm hΦ (i := σ)
      (t := ((0 : ℕ) : ℤ) - (0 : ℕ)) rfl (sub_self _) b).comp Real.tendsto_log_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    have h2 := hpoint (((hsys.isConeFunction identity staying σ).isAveraged hγ mol).family_ae hγ D
      (Real.log R) b)
    have h3 := hpoint (hΦ.apply_ae (i := σ) (sub_self _) (C σ _) (hlog σ) (Real.log R) b)
    simp only [Real.exp_log hR] at h2
    rw [Function.comp_apply, Decaying.norm_eq, hpoint (Decaying.sub_ae _ _), Pi.sub_apply, h2, h3]
  · by_contra! h0
    have h1 : ∀ σ, ∀ s : ℕ, (C σ (((0 : ℕ) : ℤ) - s)).toLog.IsZeroOn 𝒰 := fun σ =>
      ((hsys.solvesFormally identity staying hγ hΦ C).leading he.rate_pos he.leaving_pos
        (fun i s => hreg i _) h𝒰' h𝒰 σ (by simp)).2.2 fun l X hX => ae_of_all _ fun y => by
          rw [Subsingleton.elim y 0]
          exact (congrFun (hlog σ X (h𝒰 hX) l) 0).trans (h0 σ X hX)
    have h2 : IsEscape Ψ e D 𝒰 := { he with
      cone := h𝒰'
      weight := fun σ K hK => he.weight σ K (hK.trans h𝒰)
      no_gain := fun 𝒞' h𝒞' => he.no_gain 𝒞' (h𝒞'.trans h𝒰) }
    exact h2.not_all_faster fun σ => hsys.hasFasterDecay_of_isZeroOn identity compact staying slow
      weight kernel hγ hΦ C h𝒰' h𝒰 (N := 0) (fun i _ s => h1 i s) σ le_rfl

end MolecularGround
