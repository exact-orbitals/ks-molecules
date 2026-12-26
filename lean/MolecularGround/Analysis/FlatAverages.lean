module

public import MolecularGround.Analysis.ConeFamily

/-!
# Averages on a small scale of a family of low order

If the averages of `e^{D|X|} |X|^γ u` against dilated test functions have the order `σ`, then the
averages of `e^{D|X|} u` against a test function on the scale `e^{(1 - ε) l}` near the points
`e^l X₀` are of the order `σ` up to a constant, for small `ε` (`Division.exists_average_le`). The
test functions on this scale have large derivatives, of the order `e^{ε k l}`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace DerivBound

/-- The product of two functions with bounded derivatives. -/
lemma mul : ∀ {k : ℕ} {M M' : ℝ} {a b : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ a →
    ContDiff ℝ ∞ b → DerivBound k M a → DerivBound k M' b →
    DerivBound k (2 ^ k * (M * M')) fun x => a x * b x
  | 0, M, M', a, b, _, _, h, h' => fun x => by
    rw [norm_mul, pow_zero, one_mul]
    exact mul_le_mul (h x) (h' x) (norm_nonneg _) h.nonneg
  | k + 1, M, M', a, b, ha, hb, h, h' => by
    have h0 : 0 ≤ 2 ^ k * (M * M') := mul_nonneg (by positivity) (mul_nonneg h.nonneg h'.nonneg)
    refine ⟨(mul ha hb h.1 h'.1).mono (by rw [pow_succ]; linarith), fun i => ?_⟩
    have h1 := (mul ha (contDiff_partialDeriv hb i) h.1 (h'.2 i)).add
      (ha.mul (contDiff_partialDeriv hb i)) ((contDiff_partialDeriv ha i).mul hb)
      (mul (contDiff_partialDeriv ha i) hb (h.2 i) h'.1)
    have h2 : partialDeriv i (fun x => a x * b x) =
        fun x => a x * partialDeriv i b x + partialDeriv i a x * b x := funext fun x => by
      rw [partialDeriv_mul (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
    rw [h2]
    exact h1.mono (by rw [pow_succ]; linarith)

/-- The derivatives of a function on a smaller scale. -/
lemma comp_affine {t : ℝ} (ht : 1 ≤ t) (c : EuclideanSpace ℝ ι) :
    ∀ {k : ℕ} {M : ℝ} {a : EuclideanSpace ℝ ι → ℝ}, ContDiff ℝ ∞ a → DerivBound k M a →
      DerivBound k (t ^ k * M) fun x => a (t • x - c)
  | 0, M, a, _, h => fun x => by
    rw [pow_zero, one_mul]
    exact h _
  | k + 1, M, a, ha, h => by
    have h0 : t ^ k * M ≤ t ^ (k + 1) * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht k.le_succ) h.nonneg
    refine ⟨(comp_affine ht c ha h.1).mono h0, fun i => ?_⟩
    have h1 : partialDeriv i (fun x => a (t • x - c)) =
        fun x => t • partialDeriv i a (t • x - c) := funext fun x => by
      have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ ι => t • x - c)
          (t • ContinuousLinearMap.id ℝ _) x := ((hasFDerivAt_id x).const_smul t).sub_const c
      have h3 := ((ha.differentiable (by simp) _).hasFDerivAt).comp x h2
      change fderiv ℝ (a ∘ fun x => t • x - c) x _ = _
      rw [h3.fderiv]
      simp [partialDeriv]
    rw [h1]
    refine (const_smul t ((contDiff_partialDeriv ha i).comp
      ((contDiff_const_smul t).sub contDiff_const)) (comp_affine ht c (contDiff_partialDeriv ha i)
        (h.2 i))).mono (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith), pow_succ]
    ring

end DerivBound

variable {𝒞 : Set (EuclideanSpace ℝ ι)} {γ : EuclideanSpace ℝ ι → ℝ}

/-- The product with `e^{-lγ}`. -/
def OpenTest.expMul (h𝒞 : IsOpen 𝒞) (hγ : ContDiffOn ℝ ∞ γ 𝒞) (l : ℝ) :
    OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  OpenTest.mul h𝒞 (f := fun x => Real.exp (-(l * γ x))) (contDiffOn_const.mul hγ).neg.exp

/-- The derivatives of `e^{-lγ} a` grow with `l` like `(1 + l)ᵏ e^{Γ l}`. -/
lemma OpenTest.exists_expMul_bound (h𝒞 : IsOpen 𝒞) (hγ : ContDiffOn ℝ ∞ γ 𝒞) {Γ : ℝ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K) (hΓ : ∀ x ∈ K, |γ x| ≤ Γ) (k : ℕ) :
    ∀ a : OpenTest 𝒞, (∀ x ∉ K, a x = 0) → ∃ C, 0 ≤ C ∧ ∀ l ≥ 0,
      DerivBound k (C * ((1 + l) ^ k * Real.exp (Γ * l))) (OpenTest.expMul h𝒞 hγ l a) := by
  induction k with
  | zero =>
    intro a ha
    obtain ⟨M, hM⟩ := a.exists_derivBound 0
    refine ⟨M, hM.nonneg, fun l hl x => ?_⟩
    change ‖Real.exp (-(l * γ x)) * a x‖ ≤ _
    by_cases hx : x ∈ K
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul, mul_comm]
      refine mul_le_mul (hM x) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hM.nonneg
      nlinarith [(abs_le.1 (hΓ x hx)).1]
    · rw [ha x hx, mul_zero, norm_zero]
      exact mul_nonneg hM.nonneg (by positivity)
  | succ k ih =>
    intro a ha
    obtain ⟨C₀, hC₀, h0⟩ := ih a ha
    have h1 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, DerivBound k (C * ((1 + l) ^ k * Real.exp (Γ * l)))
        (OpenTest.expMul h𝒞 hγ l (OpenTest.deriv 𝒞 i a)) := fun i =>
      ih _ (partialDeriv_eq_zero_of_notMem hK ha i)
    have h2 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, DerivBound k (C * ((1 + l) ^ k * Real.exp (Γ * l)))
        (OpenTest.expMul h𝒞 hγ l
          (OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a)) := fun i =>
      ih _ fun x hx => by rw [OpenTest.mul_apply, ha x hx, mul_zero]
    choose C₁ hC₁ h1 using h1
    choose C₂ hC₂ h2 using h2
    refine ⟨C₀ + ∑ i, (C₁ i + C₂ i), add_nonneg hC₀ (Finset.sum_nonneg fun i _ =>
      add_nonneg (hC₁ i) (hC₂ i)), fun l hl => ?_⟩
    have hE : 0 ≤ (1 + l) ^ k * Real.exp (Γ * l) := by positivity
    have hE' : (1 + l) ^ k * Real.exp (Γ * l) ≤ (1 + l) ^ (k + 1) * Real.exp (Γ * l) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) k.le_succ) (Real.exp_pos _).le
    have hS : 0 ≤ ∑ i, (C₁ i + C₂ i) := Finset.sum_nonneg fun i _ => add_nonneg (hC₁ i) (hC₂ i)
    refine ⟨(h0 l hl).mono (mul_le_mul (le_add_of_nonneg_right hS) hE' hE (add_nonneg hC₀ hS)),
      fun i => ?_⟩
    have h3 : partialDeriv i (OpenTest.expMul h𝒞 hγ l a) = fun x =>
        OpenTest.expMul h𝒞 hγ l (OpenTest.deriv 𝒞 i a) x + (-l) •
          OpenTest.expMul h𝒞 hγ l (OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a) x := by
      funext x
      change partialDeriv i (fun x => Real.exp (-(l * γ x)) • a x) x =
        Real.exp (-(l * γ x)) * partialDeriv i a x +
          -l * (Real.exp (-(l * γ x)) * (partialDeriv i γ x * a x))
      rw [partialDeriv_smul_of_support h𝒞 (contDiffOn_const.mul hγ).neg.exp a.isCompact.isClosed
        a.2.2 a.smooth a.eq_zero i x, smul_eq_mul, smul_eq_mul]
      by_cases hx : x ∈ 𝒞
      · have h4 := (hγ.contDiffAt (h𝒞.mem_nhds hx)).differentiableAt (by simp)
        have h5 : HasFDerivAt (fun x => Real.exp (-(l * γ x)))
            (Real.exp (-(l * γ x)) • -(l • fderiv ℝ γ x)) x :=
          (h4.hasFDerivAt.const_mul l).neg.exp
        have h6 : partialDeriv i (fun x => Real.exp (-(l * γ x))) x =
            Real.exp (-(l * γ x)) * -(l * partialDeriv i γ x) := by
          rw [partialDeriv, h5.fderiv]
          rfl
        rw [h6]
        ring
      · rw [a.eq_zero x fun h => hx (a.2.2 h)]
        ring
    rw [h3]
    have h4 : ContDiff ℝ ∞ fun x => (-l) • OpenTest.expMul h𝒞 hγ l
        (OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a) x :=
      (OpenTest.smooth (OpenTest.expMul h𝒞 hγ l
        (OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a))).const_smul (-l)
    refine (DerivBound.add (OpenTest.smooth _) h4 (h1 i l hl)
      (DerivBound.const_smul (-l) (OpenTest.smooth _) (h2 i l hl))).mono ?_
    rw [abs_neg, abs_of_nonneg hl]
    have h7 : C₁ i + C₂ i ≤ C₀ + ∑ i, (C₁ i + C₂ i) :=
      (Finset.single_le_sum (fun i _ => add_nonneg (hC₁ i) (hC₂ i)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hC₀)
    have h8 : C₁ i + l * C₂ i ≤ (C₁ i + C₂ i) * (1 + l) := by
      nlinarith [mul_nonneg (hC₁ i) hl, hC₂ i]
    calc _ = (C₁ i + l * C₂ i) * ((1 + l) ^ k * Real.exp (Γ * l)) := by ring
      _ ≤ (C₁ i + C₂ i) * (1 + l) * ((1 + l) ^ k * Real.exp (Γ * l)) :=
        mul_le_mul_of_nonneg_right h8 hE
      _ = (C₁ i + C₂ i) * ((1 + l) ^ (k + 1) * Real.exp (Γ * l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)

section Average

variable {n m q : ℕ} {𝒞 𝒰 : Set (Config m)} {γ : Config m → ℝ} {e : Division n m q}

/-- **Averages on a small scale.** -/
theorem Division.exists_average_le (h : IsConeExponent 𝒞 γ) {D σ : ℝ} {u : Config n → ℂ}
    (hu : e.IsAveraged 𝒞 u) (hσ : HasOrder (decayScale q) 𝒰 (e.family h D u) σ)
    {K : Set (Config m)} (hK : IsCompact K) (hK𝒰 : K ⊆ 𝒰) {Γ : ℝ} (hΓ : ∀ x ∈ K, |γ x| ≤ Γ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ (ζ : Config m → ℝ) (_ : IsTest ζ) (H : OpenTest 𝒞),
      (∀ x ∉ K, H x = 0) → ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ a : Config m,
        eLpNorm (e.average (fun X => (Real.exp (-(1 - ε) * l * (m * 3 : ℕ)) *
          ζ (Real.exp (-(1 - ε) * l) • (X - a))) *
            (H (Real.exp (-l) • X) * Real.exp (D * ‖X‖))) u) 2 volume ≤
          ENNReal.ofReal (C * Real.exp ((σ + Γ + 3) * l)) := by
  obtain ⟨k, w, C₀, hw, hC₀, h0⟩ := hσ K hK hK𝒰 1 one_pos
  set d : ℕ := m * 3 with hd
  refine ⟨1 / (d + k + 1), by positivity, fun ε hε ζ hζ H hH => ?_⟩
  have hεk : (d + k) * ε ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 hε.2
    nlinarith [hε.1]
  have h𝒞 := h.cone.isOpen
  -- The test function without the power of `|X|`.
  set H' : OpenTest 𝒞 := OpenTest.mul h𝒞 (f := fun X => Real.exp (-logPower γ X))
    h.contDiffOn_logPower.neg.exp H with hH'
  obtain ⟨C₁, hC₁, h1⟩ := OpenTest.exists_expMul_bound h𝒞 h.smooth hK.isClosed hΓ k H'
    fun x hx => by rw [hH', OpenTest.mul_apply, hH x hx, mul_zero]
  obtain ⟨M, hM⟩ : ∃ M, DerivBound k M ζ := OpenTest.exists_derivBound k
    (⟨ζ, hζ, Set.subset_univ _⟩ : OpenTest (Set.univ : Set (Config m)))
  obtain ⟨C₂, hC₂, h2⟩ := exists_pow_le_exp k one_pos
  have hM0 := hM.nonneg
  refine ⟨C₀ * (2 ^ k * (M * (C₁ * (C₂ * Real.exp 1)))), by positivity, fun l hl a => ?_⟩
  set t := Real.exp (ε * l) with ht
  have ht1 : 1 ≤ t := Real.one_le_exp (mul_nonneg hε.1.le hl)
  set c := Real.exp (-(1 - ε) * l) • a with hc
  have hsm : ContDiff ℝ ∞ fun X => t ^ d • ζ (t • X - c) :=
    (hζ.smooth.comp ((contDiff_const_smul t).sub contDiff_const)).const_smul (t ^ d)
  set b : OpenTest 𝒞 := OpenTest.mul h𝒞 hsm.contDiffOn (OpenTest.expMul h𝒞 h.smooth l H') with hb
  have hb0 : ∀ x ∉ K, b x = 0 := fun x hx => by
    rw [hb, OpenTest.mul_apply, OpenTest.expMul, OpenTest.mul_apply, hH', OpenTest.mul_apply,
      hH x hx]
    simp
  have hbM : DerivBound k (2 ^ k * (M * (C₁ * (C₂ * Real.exp 1))) * Real.exp ((Γ + 2) * l)) b := by
    refine (DerivBound.mul hsm (OpenTest.smooth _) ((DerivBound.comp_affine ht1 c hζ.smooth
      hM).const_smul (t ^ d) (hζ.smooth.comp ((contDiff_const_smul t).sub contDiff_const)))
      (h1 l hl)).mono ?_
    have e1 : |t ^ d| * (t ^ k * M) ≤ M * Real.exp l := by
      rw [abs_of_nonneg (by positivity), ← mul_assoc, ← pow_add, mul_comm, ht, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
      push_cast
      nlinarith
    have e2 : (1 + l) ^ k ≤ C₂ * Real.exp 1 * Real.exp l := by
      refine (h2 (1 + l) (by linarith)).trans (le_of_eq ?_)
      rw [one_mul, Real.exp_add, mul_assoc]
    have e3 : C₁ * ((1 + l) ^ k * Real.exp (Γ * l)) ≤
        C₁ * (C₂ * Real.exp 1 * Real.exp l * Real.exp (Γ * l)) := by gcongr
    have e4 : Real.exp ((Γ + 2) * l) = Real.exp l * (Real.exp l * Real.exp (Γ * l)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc _ ≤ 2 ^ k * (M * Real.exp l * (C₁ * (C₂ * Real.exp 1 * Real.exp l * Real.exp (Γ * l)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e1 e3 (by positivity) (by positivity))
            (by positivity)
      _ = _ := by
        rw [e4]
        ring
  -- The average is a value of the family.
  have hbs : ∀ X, h.scaled D l b X = (Real.exp (-(1 - ε) * l * d) *
      ζ (Real.exp (-(1 - ε) * l) • (X - a))) * (H (Real.exp (-l) • X) * Real.exp (D * ‖X‖)) := by
    intro X
    have e1 : h.scaled D l b X = Real.exp (D * ‖X‖ + logPower γ X) *
        (Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) *
          ((t ^ d * ζ (t • Real.exp (-l) • X - c)) *
            (Real.exp (-(l * γ (Real.exp (-l) • X))) *
              (Real.exp (-logPower γ (Real.exp (-l) • X)) * H (Real.exp (-l) • X))))) := rfl
    rw [e1]
    by_cases hX : Real.exp (-l) • X ∈ 𝒞
    swap
    · rw [H.eq_zero _ fun h3 => hX (H.2.2 h3)]
      ring
    set X' := Real.exp (-l) • X with hX'
    have e2 : X = Real.exp l • X' := by
      rw [hX', smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    have e3 : logPower γ X = logPower γ X' + l * γ X' := by
      have := h.logPower_exp_smul l X' hX
      rwa [← e2, zero_mul, Real.exp_zero, one_mul] at this
    have e4 : t • X' - c = Real.exp (-(1 - ε) * l) • (X - a) := by
      rw [smul_sub, hc, hX', smul_smul, ht, ← Real.exp_add]
      congr 3
      ring
    have e5 : Real.exp (D * ‖X‖ + logPower γ X) * (Real.exp (-(l * γ X')) *
        Real.exp (-logPower γ X')) = Real.exp (D * ‖X‖) := by
      rw [e3, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    have e6 : Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) * t ^ d =
        Real.exp (-(1 - ε) * l * d) := by
      rw [ht, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp only [Fintype.card_prod, Fintype.card_fin, hd]
      ring
    rw [e4]
    calc _ = (Real.exp (D * ‖X‖ + logPower γ X) * (Real.exp (-(l * γ X')) *
          Real.exp (-logPower γ X'))) * ((Real.exp (-(Fintype.card (Fin m × Fin 3) * l)) * t ^ d) *
            (ζ (Real.exp (-(1 - ε) * l) • (X - a)) * H X')) := by ring
      _ = _ := by
        rw [e5, e6]
        ring
  have h3 := h0 b _ hb0 hbM l hl
  have h4 : e.average (fun X => (Real.exp (-(1 - ε) * l * d) *
      ζ (Real.exp (-(1 - ε) * l) • (X - a))) * (H (Real.exp (-l) • X) * Real.exp (D * ‖X‖))) u =
      e.average (h.scaled D l b) u := by
    congr 1
    exact (funext hbs).symm
  rw [h4]
  have h5 := hu.avg_ae (h.scaled D l b)
  have h6 : eLpNorm (e.average (h.scaled D l b) u) 2 volume ≤
      (decayScale q).norm w (e.family h D u l b) := by
    rw [decayScale_norm, ← eLpNorm_congr_ae h5]
    refine le_trans (le_of_eq ?_) (expNorm_mono hw.le (e.avg u _).memLp.aestronglyMeasurable)
    simp only [expNorm, zero_mul, Real.exp_zero, one_smul]
    rfl
  refine (h6.trans h3).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h7 : Real.exp ((σ + Γ + 3) * l) = Real.exp ((Γ + 2) * l) * Real.exp ((σ + 1) * l) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h7]
  ring

end Average

end MolecularGround
