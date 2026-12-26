module

public import MolecularGround.Analysis.RotationBounds
public import MolecularGround.Analysis.SmoothLimits
public import MolecularGround.Analysis.LogWaves
public import MolecularGround.Analysis.ConeComponents

/-!
# Limits of the components of the averages are smooth

Let `u` have the exponent `D` with a polynomial loss, also for its difference quotients along the
rotations. If a component of the averages of `u` converges, after a finite sum with logarithms is
subtracted, then the limit is given by a smooth function of `X`
(`Division.exists_smooth_component`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-! ## The weight for a dilated test function -/

namespace IsConeExponent

variable {ι : Type*} [Fintype ι] {𝒞 K : Set (EuclideanSpace ℝ ι)} {γ : EuclideanSpace ℝ ι → ℝ}

/-- The factor `|e^l x|^{γ(x)}`. -/
def factor (γ : EuclideanSpace ℝ ι → ℝ) (l : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (l * γ x) * Real.exp (logPower γ x)

lemma contDiffOn_exp (h : IsConeExponent 𝒞 γ) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun x => Real.exp (l * γ x)) 𝒞 := (contDiffOn_const.mul h.smooth).exp

variable [DecidableEq ι]

omit [DecidableEq ι] in
lemma contDiffOn_factor (h : IsConeExponent 𝒞 γ) (l : ℝ) : ContDiffOn ℝ ∞ (factor γ l) 𝒞 :=
  (h.contDiffOn_exp l).mul h.contDiffOn_logPower.exp

/-- The product with `|e^l x|^{γ(x)}`. -/
def mulFactor (h : IsConeExponent 𝒞 γ) (l : ℝ) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  OpenTest.mul h.cone.isOpen (h.contDiffOn_factor l)

lemma scaled_apply_eq (h : IsConeExponent 𝒞 γ) (D l : ℝ) (a : OpenTest 𝒞) (X : EuclideanSpace ℝ ι) :
    h.scaled D l a X = Real.exp (D * ‖X‖) * OpenTest.dilate h.cone l (h.mulFactor l a) X := by
  rw [scaled_apply, weighted, OpenTest.mul_apply, OpenTest.dilate_apply, OpenTest.dilate_apply,
    mulFactor, OpenTest.mul_apply]
  by_cases hX : Real.exp (-l) • X ∈ 𝒞
  · have h1 := h.logPower_exp_smul l _ hX
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, zero_mul, Real.exp_zero,
      one_mul] at h1
    rw [expansionWeight, h1, factor, Real.exp_add, Real.exp_add]
    ring
  · rw [a.eq_zero _ fun h2 => hX (a.2.2 h2)]
    ring

/-- The bounds for the derivatives of the product with the factor. -/
lemma exists_derivBound_mulFactor (h : IsConeExponent 𝒞 γ) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) :
    ∃ Γ, 0 ≤ Γ ∧ ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) →
      DerivBound k M a → DerivBound k (C * Real.exp (Γ * l) * M) (h.mulFactor l a) := by
  obtain ⟨Γ, hΓ, h1⟩ := exists_derivBound_exp h.cone.isOpen hK hK𝒞 h.smooth h.contDiffOn_exp
  refine ⟨Γ + 1, by positivity, fun k => ?_⟩
  obtain ⟨C, hC, h1⟩ := h1 k
  obtain ⟨C', hC', h2⟩ := exists_derivBound_smul (F := ℝ) h.cone.isOpen hK hK𝒞 k
    h.contDiffOn_logPower.exp
  refine ⟨C * (k.factorial * Real.exp 1) * C', by positivity, fun l hl a M ha hM => ?_⟩
  have hM0 := hM.nonneg
  have h3 : h.mulFactor l a = OpenTest.mul h.cone.isOpen (h.contDiffOn_exp l)
      (OpenTest.mul h.cone.isOpen h.contDiffOn_logPower.exp a) :=
    OpenTest.ext_of_mem fun x _ => mul_assoc _ _ _
  rw [h3]
  refine (h1 l hl _ (C' * M) (fun x hx => by rw [OpenTest.mul_apply, ha x hx, mul_zero])
    (h2 a M a.smooth ha hM)).mono ?_
  have h4 : (1 + l) ^ k ≤ k.factorial * Real.exp 1 * Real.exp l := by
    have h5 := Real.pow_div_factorial_le_exp (1 + l) (by positivity) k
    rw [div_le_iff₀ (by positivity), Real.exp_add] at h5
    linarith
  rw [add_mul, one_mul, Real.exp_add]
  calc C * (1 + l) ^ k * Real.exp (Γ * l) * (C' * M)
      ≤ C * (k.factorial * Real.exp 1 * Real.exp l) * Real.exp (Γ * l) * (C' * M) := by gcongr
    _ = _ := by ring

end IsConeExponent

/-- The two forms of the derivative along the dilations. -/
lemma OpenTest.divergence_mulNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒞 : Set (EuclideanSpace ℝ ι)} (h : IsOpenCone 𝒞) (a : OpenTest 𝒞) :
    OpenTest.divergence h (OpenTest.mulNorm h a) = OpenTest.along h.isOpen (.id ℝ _) a := by
  rw [divergence_apply_eq, along_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine OpenTest.ext_of_mem fun x hx => ?_
  have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (h.ne_zero x hx)
  simp only [mulNorm, mul_apply, ContinuousLinearMap.id_apply]
  field_simp

variable {n m q : ℕ} {𝒞 : Set (Config m)}

namespace Division

variable {e : Division n m q} {γ : Config m → ℝ} {D : ℝ} {u : Config n → ℂ}

/-- The component of an average as an integral. -/
lemma innerWith_family (h : IsConeExponent 𝒞 γ) (hu : MemLp u 2 volume) (hu' : e.IsAveraged 𝒞 u)
    (b : Lp ℂ 2 (volume : Measure (Config q))) (l : ℝ) (a : OpenTest 𝒞) :
    innerWith b (e.family h D u l a) = ∫ X, (h.scaled D l a) X • e.component b u X := by
  rw [← e.inner_average (Lp.memLp b) hu (h.scaled D l a).isTest, innerWith_apply, L2.inner_def]
  refine integral_congr_ae ((hu'.avg_ae (h.scaled D l a)).mono fun y hy => ?_)
  change inner ℂ _ ((e.family h D u l a).toFun y) = _
  rw [Division.family, hy, RCLike.inner_apply, mul_comm]

/-- The components of the averages are pairings. -/
lemma innerWith_family_eq_pairing (h : IsConeExponent 𝒞 γ) (hu : MemLp u 2 volume)
    (hu' : e.IsAveraged 𝒞 u) (b : Lp ℂ 2 (volume : Measure (Config q))) (l : ℝ) (a : OpenTest 𝒞) :
    innerWith b (e.family h D u l a) = e.pairing h.cone b
      (fun x => Real.exp (D * ‖e.leaving x‖) • u x) l (h.mulFactor l a) := by
  have h1 :
      Integrable fun x => (h.scaled D l a) (e.leaving x) • (conj (b (e.staying x)) * u x) := by
    refine ((isLocal_expWeight (e := e) hu D).integrable_dilate (h := h.cone) (Lp.memLp b) l
      (h.mulFactor l a)).congr (ae_of_all _ fun x => ?_)
    simp only [h.scaled_apply_eq, Complex.real_smul]
    push_cast
    ring
  have h2 := (e.integrable_join h1).2
  simp only [leaving_join, staying_join] at h2
  have h3 : ∀ y, conj (b y) * e.average (h.scaled D l a) u y =
      ∫ X, (h.scaled D l a) X • (conj (b y) * u (e.join X y)) := fun y => by
    rw [average, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => mul_smul_comm _ _ _)
  rw [e.innerWith_family h hu hu', ← e.inner_average (Lp.memLp b) hu (h.scaled D l a).isTest]
  simp only [h3]
  rw [h2, pairing]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [h.scaled_apply_eq, Complex.real_smul]
  push_cast
  ring

/-- The components of the averages are given by functions. -/
lemma isGiven_innerWith_family (h : IsConeExponent 𝒞 γ) (hu : MemLp u 2 volume)
    (hu' : e.IsAveraged 𝒞 u) (b : Lp ℂ 2 (volume : Measure (Config q))) (l : ℝ) :
    IsGiven fun a : OpenTest 𝒞 => innerWith b (e.family h D u l a) := by
  have hP := e.locallyIntegrable_component (Lp.memLp b) hu
  set W : Config m → ℂ := fun X => expansionWeight D γ X • e.component b u X with hW
  have h1 : ∀ (a : OpenTest 𝒞) X, (h.scaled D l a) (Real.exp l • X) • e.component b u
      (Real.exp l • X) = Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) •
        (a X • W (Real.exp l • X)) := fun a X => by
    rw [h.scaled_apply, IsConeExponent.weighted, OpenTest.mul_apply, OpenTest.dilate_apply,
      smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, hW]
    simp only [smul_smul]
    congr 1
    ring
  have h2 : ∀ a : OpenTest 𝒞, Integrable fun X => (h.scaled D l a) X • e.component b u X :=
    fun a => hP.integrable_smul_left_of_hasCompactSupport (h.scaled D l a).smooth.continuous
      (h.scaled D l a).isTest.compact
  have hl : Real.exp l ≠ 0 := (Real.exp_pos l).ne'
  have hd : Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨fun X => W (Real.exp l • X), fun a => ⟨?_, ?_⟩⟩
  · have h3 := (integrable_comp_smul_iff volume _ hl).2 (h2 a)
    simp only [h1] at h3
    exact (integrable_smul_iff hd _).1 h3
  · have h3 := Measure.integral_comp_smul volume
      (fun X => (h.scaled D l a) X • e.component b u X) (Real.exp l)
    simp only [h1] at h3
    rw [integral_smul, finrank_euclideanSpace, ← Real.exp_nat_mul, ← Real.exp_neg,
      abs_of_pos (Real.exp_pos _)] at h3
    exact (e.innerWith_family h hu hu' b l a).trans (smul_right_injective ℂ hd h3).symm

/-- **Decay against waves along the rotations**, for all directions. -/
theorem exists_hasWaveDecay_rotation (h : IsOpenCone 𝒞) {f : Config q → ℂ} (hf : MemLp f 2 volume)
    (hu : MemLp u 2 volume) {K : Set (Config m)} (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) {w B C₀ : ℝ}
    (hw : 0 < w) (hB : HasPolynomialBound e D K u w B C₀)
    (hb : ∀ P : Set (Config m), IsCompact P → P ⊆ 𝒞 → (∀ ν ∈ P, ‖ν‖ = 1) → ∃ A : ℝ, ∀ ν ∈ P,
      ∃ β > 0, ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ),
        e.HasBounds hab ν D β A k fun _ => u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a b : Fin m × Fin 3), a ≠ b → ∀ (N : ℕ) (q' : ℝ),
      HasWaveDecay h.isOpen (rotationGenerator a b) K N
        (fun l : Set.Ici (0 : ℝ) => e.pairingL h hf (isLocal_expWeight hu D) l)
        fun l ρ => Real.exp (A * l) + ρ ^ N * Real.exp (-(q' * l)) := by
  have hK0 : ∀ X ∈ K, ‖X‖ ≠ 0 := fun X hX => norm_ne_zero_iff.2 (h.ne_zero X (hK𝒞 hX))
  have h1 : ContinuousOn (fun X : Config m => ‖X‖⁻¹ • X) K :=
    (continuous_norm.continuousOn.inv₀ hK0).smul continuousOn_id
  obtain ⟨A, hA⟩ := hb _ (hK.image_of_continuousOn h1)
    (Set.image_subset_iff.2 fun X hX => h.smul_mem _
      (inv_pos.2 ((norm_nonneg X).lt_of_ne' (hK0 X hX))) X (hK𝒞 hX))
    (by
      rintro _ ⟨X, hX, rfl⟩
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hK0 X hX)])
  refine ⟨max A 0, le_max_right _ _, fun a b hab N q' => ?_⟩
  refine hasWaveDecay_of_local h.isOpen _ hK hK𝒞 N fun X hX => ?_
  have hX0 : 0 < ‖X‖ := (norm_nonneg X).lt_of_ne' (hK0 X hX)
  set ν := ‖X‖⁻¹ • X with hν
  have hν1 : ‖ν‖ = 1 := by rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hX0.ne']
  obtain ⟨β, -, h2⟩ := hA ν ⟨X, hX, rfl⟩
  obtain ⟨c, hc, h3⟩ := exists_near_hasWaveDecay (N := N) h hf hu (le_max_right A 0) fun j _ =>
    ((h2 hab j).mono hν1 le_rfl (le_max_left A 0)).sharp_iterate
  -- A ball in the cone about the direction of `X`.
  have h4 : {Y : Config m | (1 - c) * ‖Y‖ < ⟪ν, Y⟫_ℝ} ∈ 𝓝 X := by
    refine (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_const.inner continuous_id)).mem_nhds ?_
    have h5 : ⟪ν, X⟫_ℝ = ‖X‖ := by
      rw [hν, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
        inv_mul_cancel_left₀ hX0.ne']
    change (1 - c) * ‖X‖ < ⟪ν, X⟫_ℝ
    rw [h5]
    nlinarith
  obtain ⟨r, hr, h5⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h4
  refine ⟨r, hr, h3 _ (hK.inter_right Metric.isClosed_closedBall) (Set.inter_subset_left.trans hK𝒞)
    (fun Y hY => (h5 hY.2).le) hw (fun l hl => (eLpNorm_mono_measure _
      (Measure.restrict_mono (fun x hx => ?_) le_rfl)).trans (hB l hl)) q'⟩
  exact hx.1

/-- **Limits of the components of the averages are smooth.** -/
theorem exists_smooth_component (h : IsConeExponent 𝒞 γ) (hu : MemLp u 2 volume)
    (hu' : e.IsAveraged 𝒞 u)
    (hB : ∀ K ⊆ 𝒞, IsCompact K → ∃ w > 0, ∃ B C, HasPolynomialBound e D K u w B C)
    (hb : ∀ P : Set (Config m), IsCompact P → P ⊆ 𝒞 → (∀ ν ∈ P, ‖ν‖ = 1) → ∃ A : ℝ, ∀ ν ∈ P,
      ∃ β > 0, ∀ {a b : Fin m × Fin 3} (hab : a ≠ b) (k : ℕ),
        e.HasBounds hab ν D β A k fun _ => u)
    (b : Lp ℂ 2 (volume : Measure (Config q))) {A : OpenTest 𝒞 → ℂ} (Φ : ℤ →₀ regularLog 𝒞 ℂ)
    (hA : HasOrder .scalar 𝒞
      (fun l a => innerWith b (e.family h D u l a) - expSum Φ l a - A a) (-1)) :
    ∃ α : Config m → ℂ, ContDiffOn ℝ ∞ α 𝒞 ∧ ∀ a : OpenTest 𝒞, A a = ∫ x, a x • α x := by
  have h𝒞 := h.cone.isOpen
  set F : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ := fun l =>
    (isGiven_innerWith_family (D := D) h hu hu' b l).toLinear with hF
  set Ψ : ℝ → OpenTest 𝒞 →ₗ[ℝ] ℂ := fun l => (isGiven_expSum Φ h𝒞 l).toLinear with hΨ
  have cF : ∀ a, Continuous fun l => F l a := fun a =>
    continuous_iff_continuousAt.2 fun l => (hasDerivAt_family h hu hu' b a l).continuousAt
  have cΨ : ∀ a, Continuous fun l => Ψ l a := continuous_expSum Φ h𝒞
  have cR : ∀ a, Continuous fun l => (F l - Ψ l) a := fun a => (cF a).sub (cΨ a)
  refine exists_smooth_of_waveDecay (R := fun l => F l - Ψ l) h.cone cR (fun l _ => ?_) hA
    fun K hK hK𝒞 => ?_
  · exact (isGiven_innerWith_family h hu hu' b l).sub (isGiven_expSum Φ h𝒞 l)
  obtain ⟨w, hw, B, C, hBC⟩ := hB K hK𝒞 hK
  obtain ⟨Γ, hΓ, h1⟩ := h.exists_derivBound_mulFactor hK hK𝒞
  obtain ⟨A₁, hA₁, h2⟩ := exists_hasWaveDecay_rotation h.cone (Lp.memLp b) hu hK hK𝒞 hw hBC hb
  obtain ⟨B₂, hB₂, h3⟩ := exists_hasWaveDecay_expSum Φ h𝒞
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_pairing_exp_le h.cone (Lp.memLp b) hu hK hw hBC
  set B₀ := A₁ + Γ + B₂ + |B| with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- The bound without derivatives.
  obtain ⟨C₅, hC₅, h5⟩ := h1 0
  have h6 : ∀ l ≥ 0, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → (∀ x, |a x| ≤ M) →
      ‖F l a‖ ≤ C₄ * C₅ * Real.exp (B₀ * l) * M := fun l hl a M ha hM => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have h7 := h4 l hl (h.mulFactor l a) _ (fun x hx => by
      rw [IsConeExponent.mulFactor, OpenTest.mul_apply, ha x hx, mul_zero]) (h5 l hl a M ha hM)
    rw [hF, IsGiven.toLinear_apply, innerWith_family_eq_pairing h hu hu']
    refine h7.trans ?_
    have h8 : Real.exp (B * l) * Real.exp (Γ * l) ≤ Real.exp (B₀ * l) := by
      rw [← Real.exp_add, ← add_mul]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hl)
      linarith [le_abs_self B]
    have h9 : 0 ≤ C₄ * C₅ * M := by positivity
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h8 h9).trans
      (le_of_eq (by ring)))
  refine ⟨B₀, hB₀0, fun φ hφ hφ1 N v => ?_⟩
  -- The terms with logarithms.
  have hE1 : ∀ l ≥ (0 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.exp (B₀ * (l + s)) ≤
      Real.exp B₀ * Real.exp (B₀ * l) := fun l _ s hs => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [hs.2])
  have hEm : ∀ (l : Set.Ici (0 : ℝ)) (ρ : ℝ), 0 ≤ ρ →
      Real.exp (B₂ * l) ≤ 1 * (Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l)) := fun l ρ hρ => by
    have h7 : Real.exp (B₂ * l) ≤ Real.exp (B₀ * l) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
        rw [hB₀]
        linarith [abs_nonneg B]) l.2)
    have h8 : 0 ≤ ρ ^ N * Real.exp (-l) := by positivity
    linarith
  have hE2 : ∀ l ≥ (0 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ρ ≥ (0 : ℝ),
      Real.exp (B₀ * (l + s)) + ρ ^ N * Real.exp (-(l + s)) ≤
        Real.exp B₀ * (Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l)) := fun l hl s hs ρ hρ => by
    have h7 : Real.exp (-(l + s)) ≤ Real.exp B₀ * Real.exp (-l) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hs.1])
    have h8 := mul_le_mul_of_nonneg_left h7 (pow_nonneg hρ N)
    have h9 := hE1 l hl s hs
    linarith
  have hΨ1 : HasWaveDecay h𝒞 (coneField v) K N (fun l : Set.Ici (0 : ℝ) => Ψ l)
      fun l ρ => Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l) :=
    (h3 K hK hK𝒞 _ N).mono zero_le_one hEm
  rcases v with _ | ⟨⟨a, a'⟩, haa⟩
  · -- The dilations.
    have h7 := hasWaveDecay_dilations h𝒞 hK hK𝒞 (V := coneField none) cF (fun a l _ => ?_)
      hφ hφ1 hB₀0 (by positivity) h6 N
    · have h8 := (h7.mono
        (E' := fun (l : Set.Ici (0 : ℝ)) ρ => Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l)) zero_le_one
          fun l ρ hρ => by
            have : 0 ≤ ρ ^ N * Real.exp (-l) := by positivity
            linarith).sub (hΨ1.average cΨ hφ.continuous
            (E := fun l ρ => Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l)) (Real.exp_pos _).le hE2)
      exact h8.congr fun l a => averageL_sub cF cΨ cR hφ.continuous l a
    · have h8 := hasDerivAt_family h hu hu' b a l (D := D)
      rw [OpenTest.divergence_mulNorm] at h8
      exact h8
  · -- The rotations.
    have h7 := (h2 a a' haa N (Γ + 1)).comp_mul (fun l => h.contDiffOn_factor l)
      (φ := fun l => Real.exp (Γ * l)) fun k => by
        obtain ⟨C, hC, h8⟩ := h1 k
        exact ⟨C, hC, fun l b M hb hM => h8 l l.2 b M hb hM⟩
    have h8 : HasWaveDecay h𝒞 (rotationGenerator a a') K N (fun l : Set.Ici (0 : ℝ) => F l)
        fun l ρ => Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l) := by
      refine (h7.congr fun l a => ?_).mono zero_le_one fun l ρ hρ => ?_
      · exact innerWith_family_eq_pairing h hu hu' b l a
      · have h9 : Real.exp (Γ * l) * Real.exp (A₁ * l) ≤ Real.exp (B₀ * l) := by
          rw [← Real.exp_add, ← add_mul]
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ l.2)
          rw [hB₀]
          linarith [abs_nonneg B]
        have h10 : Real.exp (Γ * l) * Real.exp (-((Γ + 1) * l)) = Real.exp (-l) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [one_mul, mul_add, mul_left_comm, h10]
        exact add_le_add h9 le_rfl
    exact (h8.sub hΨ1).average cR hφ.continuous
      (E := fun l ρ => Real.exp (B₀ * l) + ρ ^ N * Real.exp (-l)) (Real.exp_pos _).le hE2

end Division

end MolecularGround
