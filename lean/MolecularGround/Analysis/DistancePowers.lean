module

public import MolecularGround.Analysis.ConeLocalization
public import MolecularGround.Analysis.CutoffGradient

/-!
# Powers of the distance in the weight

Let `e^{D|X|} u` be smaller than every power of `|X|` over a compact set of directions, and let
`e^{D|X| + w|y|} u` grow at most like a power of `|X|` there. Then `|X|^p e^{D|X| + (w/2)|y|} u` is
in `L²` for every `p` (`HasPolynomialBound.memLp_pow`). The gradient has the same weights
(`Division.memLp_pow_gradient`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {e : Division n m q} {u : Config n → ℂ}

/-- A function whose norms over shells decay exponentially is in `L²`. -/
lemma memLp_of_shells {g : Config n → ℂ} (hg : AEStronglyMeasurable g volume) {S : Set (Config n)}
    {T : ℕ → Set (Config n)} (hS : S ⊆ ⋃ k, T k) {C b : ℝ} (hb : 0 < b)
    (h : ∀ k : ℕ, eLpNorm g 2 (volume.restrict (T k)) ≤
      ENNReal.ofReal (C * Real.exp (-(b * k)))) : MemLp g 2 (volume.restrict S) := by
  have h0 : ∀ A : Set (Config n), eLpNorm g 2 (volume.restrict A) ^ 2 = ∫⁻ x in A, ‖g x‖ₑ ^ 2 :=
    fun A => by
      have := eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := volume.restrict A) (p := 2)
        two_ne_zero hg.restrict
      simpa using this
  have h2 : eLpNorm g 2 (volume.restrict S) ^ 2 < ⊤ := by
    rw [h0]
    refine lt_of_le_of_lt ((lintegral_mono_set hS).trans (lintegral_iUnion_le _ _)) ?_
    have h3 : ∀ k : ℕ, ∫⁻ x in T k, ‖g x‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 * Real.exp (-b) ^ k) := by
      intro k
      rw [← h0]
      refine (pow_le_pow_left₀ zero_le (h k) 2).trans ?_
      have h4 : Real.exp (-(b * k)) = Real.exp (-b) ^ k := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have h5 : Real.exp (-b) ^ k ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by linarith))
      have h6 : 0 ≤ Real.exp (-b) ^ k := by positivity
      have h7 : ENNReal.ofReal (C * Real.exp (-(b * k))) ≤
          ENNReal.ofReal (|C| * Real.exp (-b) ^ k) := ENNReal.ofReal_le_ofReal (by
        rw [h4]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) h6)
      refine (pow_le_pow_left₀ zero_le h7 2).trans ?_
      rw [← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg C)
    refine lt_of_le_of_lt (tsum_le_tsum h3) ?_
    refine Summable.tsum_ofReal_lt_top
      ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _)
    exact Real.exp_lt_one_iff.2 (by linarith)
  exact lt_top_iff_ne_top.2 fun h3 => by simp [h3] at h2

/-- **All powers of the distance.** -/
theorem HasPolynomialBound.memLp_pow (hu : AEStronglyMeasurable u volume) {D w B C M : ℝ}
    {K : Set (Config m)} (hKm : MeasurableSet K)
    (h1 : ∀ B, ∃ C, HasPolynomialBound e D K u 0 B C) (h2 : HasPolynomialBound e D K u w B C)
    (hK : ∀ X ∈ K, ‖X‖ ≤ M) {S : Set (Config n)}
    (hS : ∀ x ∈ S, ∃ k : ℕ, Real.exp (-k) • e.leaving x ∈ K) (p : ℕ) :
    MemLp (fun x => (‖e.leaving x‖ ^ p * Real.exp (D * ‖e.leaving x‖ + w / 2 * ‖e.staying x‖)) •
      u x) 2 (volume.restrict S) := by
  set N : ℝ := p + |B| + 1 with hN
  obtain ⟨C₂, h1⟩ := h1 (-(p + N + 1))
  set T : ℕ → Set (Config n) := fun k => {x | Real.exp (-k) • e.leaving x ∈ K} with hT
  have mT : ∀ k, MeasurableSet (T k) := fun k =>
    ((continuous_const_smul (Real.exp (-k))).comp e.continuous_leaving).measurable hKm
  have hS' : S ⊆ ⋃ k, T k := fun x hx => Set.mem_iUnion.2 (hS x hx)
  have m3 : Measurable fun x : Config n => ‖e.leaving x‖ ^ p *
      Real.exp (D * ‖e.leaving x‖ + w / 2 * ‖e.staying x‖) :=
    (e.continuous_leaving.norm.pow p).measurable.mul (e.measurable_looseWeight D (w / 2))
  refine memLp_of_shells (m3.aestronglyMeasurable.smul hu) hS' (C := |M| ^ p * (|C| + |C₂|))
    one_pos fun k => ?_
  set F₁ : Config n → ℂ := fun x =>
    Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) • u x with hF₁
  set F₂ : Config n → ℂ := fun x =>
    Real.exp (D * ‖e.leaving x‖ + 0 * ‖e.staying x‖) • u x with hF₂
  have m1 : AEStronglyMeasurable F₁ volume :=
    (e.measurable_looseWeight D w).aestronglyMeasurable.smul hu
  have m2 : AEStronglyMeasurable F₂ volume :=
    (e.measurable_looseWeight D 0).aestronglyMeasurable.smul hu
  set c₁ : ℝ := (|M| * Real.exp k) ^ p * Real.exp (-(N * k)) with hc₁
  set c₂ : ℝ := (|M| * Real.exp k) ^ p * Real.exp (N * k) with hc₂
  have c₁0 : 0 ≤ c₁ := by positivity
  have c₂0 : 0 ≤ c₂ := by positivity
  -- The weight on one shell.
  have h3 : ∀ x ∈ T k, ‖(‖e.leaving x‖ ^ p *
      Real.exp (D * ‖e.leaving x‖ + w / 2 * ‖e.staying x‖)) • u x‖ ≤
      ‖c₁ • F₁ x + c₂ • F₂ x‖ := by
    intro x hx
    have h4 : ‖e.leaving x‖ ≤ |M| * Real.exp k := by
      have h5 := (hK _ hx).trans (le_abs_self M)
      rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos _)] at h5
    have h5 : c₁ • F₁ x + c₂ • F₂ x = (c₁ * Real.exp (D * ‖e.leaving x‖ + w * ‖e.staying x‖) +
        c₂ * Real.exp (D * ‖e.leaving x‖ + 0 * ‖e.staying x‖)) • u x := by
      simp only [hF₁, hF₂]
      module
    rw [h5, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h6 : Real.exp (w / 2 * ‖e.staying x‖) ≤
        Real.exp (-(N * k)) * Real.exp (w * ‖e.staying x‖) + Real.exp (N * k) := by
      rcases le_total (w / 2 * ‖e.staying x‖) (N * k) with h7 | h7
      · exact (Real.exp_le_exp.2 h7).trans (le_add_of_nonneg_left (by positivity))
      · rw [← Real.exp_add]
        exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    calc ‖e.leaving x‖ ^ p * Real.exp (D * ‖e.leaving x‖ + w / 2 * ‖e.staying x‖)
        ≤ (|M| * Real.exp k) ^ p * (Real.exp (D * ‖e.leaving x‖) *
          (Real.exp (-(N * k)) * Real.exp (w * ‖e.staying x‖) + Real.exp (N * k))) := by
          rw [Real.exp_add]
          gcongr
      _ = _ := by
          rw [zero_mul, add_zero, Real.exp_add]
          simp only [hc₁, hc₂]
          ring
  have h4 : eLpNorm (fun x => (‖e.leaving x‖ ^ p *
      Real.exp (D * ‖e.leaving x‖ + w / 2 * ‖e.staying x‖)) • u x) 2 (volume.restrict (T k)) ≤
      eLpNorm (fun x => c₁ • F₁ x + c₂ • F₂ x) 2 (volume.restrict (T k)) := by
    refine eLpNorm_mono_ae (m3.aestronglyMeasurable.smul hu).restrict ?_
    filter_upwards [ae_restrict_mem (mT k)] with x hx using h3 x hx
  refine h4.trans ((eLpNorm_add_le (f := c₁ • F₁) (g := c₂ • F₂) one_le_two).trans ?_)
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal c₁0, Real.eNorm_eq_ofReal c₂0]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h5 := (h2.abs k hk)
  have h6 := (h1.abs k hk)
  refine (add_le_add (mul_le_mul_right h5 _) (mul_le_mul_right h6 _)).trans ?_
  rw [← ENNReal.ofReal_mul c₁0, ← ENNReal.ofReal_mul c₂0, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : c₁ * (|C| * Real.exp (B * k)) ≤ |M| ^ p * |C| * Real.exp (-(1 * k)) := by
    have h8 : c₁ * (|C| * Real.exp (B * k)) =
        |M| ^ p * |C| * Real.exp (p * k + -(N * k) + B * k) := by
      rw [hc₁, mul_pow, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]
      ring
    rw [h8]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) hk]
  have h9 : c₂ * (|C₂| * Real.exp (-(p + N + 1) * k)) =
      |M| ^ p * |C₂| * Real.exp (-(1 * k)) := by
    have h8 : -(1 * (k : ℝ)) = p * k + N * k + -(p + N + 1) * k := by ring
    rw [h8, hc₂, mul_pow, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]
    ring
  rw [h9]
  linarith

namespace Division

variable (e : Division n m q)

/-- A smooth function comparable to `|X|^p e^{t|X| + s|y|}` for large `|X|`. -/
def powerWeight (p : ℕ) (t s : ℝ) (x : Config n) : ℝ :=
  √(1 + ‖e.leavingL x‖ ^ 2) ^ p * Real.exp (e.bracket t s x)

lemma powerWeight_pos (p : ℕ) (t s : ℝ) (x : Config n) : 0 < e.powerWeight p t s x := by
  unfold powerWeight
  positivity

lemma contDiff_powerWeight (p : ℕ) (t s : ℝ) : ContDiff ℝ ∞ (e.powerWeight p t s) :=
  (MolecularGround.contDiff_bracket.pow p).mul (Real.contDiff_exp.comp e.contDiff_bracket)

lemma le_powerWeight (p : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Config n) :
    ‖e.leaving x‖ ^ p * Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) ≤
      e.powerWeight p t s x :=
  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) p)
    (Real.exp_le_exp.2 (e.le_bracket ht hs x)) (Real.exp_pos _).le (by positivity)

lemma powerWeight_le (p : ℕ) {t s r : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 < r) {x : Config n}
    (hx : r ≤ ‖e.leaving x‖) : e.powerWeight p t s x ≤ (1 / r + 1) ^ p * Real.exp (t + s) *
      (‖e.leaving x‖ ^ p * Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖)) := by
  have h1 : √(1 + ‖e.leavingL x‖ ^ 2) ≤ (1 / r + 1) * ‖e.leaving x‖ := by
    refine (MolecularGround.bracket_le (norm_nonneg _)).trans ?_
    have h2 : 1 ≤ 1 / r * ‖e.leaving x‖ := by
      rw [one_div_mul_eq_div, one_le_div hr]
      exact hx
    simp only [leavingL_apply]
    linarith
  calc e.powerWeight p t s x ≤ ((1 / r + 1) * ‖e.leaving x‖) ^ p *
        Real.exp (t + s + (t * ‖e.leaving x‖ + s * ‖e.staying x‖)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 p)
          (Real.exp_le_exp.2 (e.bracket_le ht hs x)) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow, Real.exp_add]; ring

lemma abs_partialDeriv_powerWeight_le (p : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (i : Fin n × Fin 3) (x : Config n) :
    |partialDeriv i (e.powerWeight p t s) x| ≤ (p + t + s) * e.powerWeight p t s x := by
  set J : Config n → ℝ := fun x => √(1 + ‖e.leavingL x‖ ^ 2) with hJ
  have hJs : ContDiff ℝ ∞ J := MolecularGround.contDiff_bracket
  have hJ1 : 1 ≤ J x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖e.leavingL x‖])
  have hJd : |partialDeriv i J x| ≤ 1 :=
    MolecularGround.abs_partialDeriv_bracket_le (norm_leaving_le e) i x
  have dJ := hJs.differentiable (by simp) x
  have dE := (e.contDiff_bracket (t := t) (s := s)).differentiable (by simp) x
  have h1 : partialDeriv i (fun x => J x ^ p) x = p * J x ^ (p - 1) * partialDeriv i J x := by
    simp only [partialDeriv]
    rw [(dJ.hasFDerivAt.pow p).fderiv]
    simp [mul_assoc]
  have h2 : partialDeriv i (e.powerWeight p t s) x =
      p * J x ^ (p - 1) * partialDeriv i J x * Real.exp (e.bracket t s x) +
        J x ^ p * (partialDeriv i (e.bracket t s) x * Real.exp (e.bracket t s x)) := by
    change partialDeriv i (fun x => J x ^ p * Real.exp (e.bracket t s x)) x = _
    have dP : DifferentiableAt ℝ (fun x => J x ^ p) x := dJ.pow p
    rw [partialDeriv_mul dP dE.exp, h1, partialDeriv_exp dE]
    ring
  have h3 : J x ^ (p - 1) ≤ J x ^ p := pow_le_pow_right₀ hJ1 (Nat.sub_le p 1)
  have h4 := e.abs_partialDeriv_bracket_le ht hs i x
  have hE := Real.exp_pos (e.bracket t s x)
  have hJp : 0 ≤ J x ^ (p - 1) := by positivity
  rw [h2]
  calc _ ≤ |p * J x ^ (p - 1) * partialDeriv i J x * Real.exp (e.bracket t s x)| +
        |J x ^ p * (partialDeriv i (e.bracket t s) x * Real.exp (e.bracket t s x))| :=
        abs_add_le _ _
    _ = p * J x ^ (p - 1) * |partialDeriv i J x| * Real.exp (e.bracket t s x) +
        J x ^ p * (|partialDeriv i (e.bracket t s) x| * Real.exp (e.bracket t s x)) := by
        simp only [abs_mul, Nat.abs_cast, abs_of_pos hE, abs_of_nonneg hJp,
          abs_of_nonneg (pow_nonneg (zero_le_one.trans hJ1) p)]
    _ ≤ p * J x ^ p * 1 * Real.exp (e.bracket t s x) +
        J x ^ p * ((t + s) * Real.exp (e.bracket t s x)) := by gcongr
    _ = _ := by simp only [powerWeight, hJ]; ring

/-- **The gradient has the weights of the function,** under a bounded smooth function that is zero
outside `Ω`. -/
theorem memLp_pow_gradient {mol : Molecule} {E : ℝ} {W l : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (h : HasH2Laplacian W g l) {ψ : Config n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {C : ℝ} (h0 : ∀ x, |ψ x| ≤ C) (hd : ∀ i x, |partialDeriv i ψ x| ≤ C)
    {Ω : Set (Config n)} (hΩ : MeasurableSet Ω) (hz : ∀ x ∉ Ω, ψ x = 0)
    (hdz : ∀ i, ∀ x ∉ Ω, partialDeriv i ψ x = 0) (p : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hW : MemLp (fun x => e.powerWeight p t s x • W x) 2 (volume.restrict Ω))
    (hS : MemLp (fun x => e.powerWeight p t s x • mol.shifted E W l x) 2 (volume.restrict Ω))
    (i : Fin n × Fin 3) : MemLp (fun x => (ψ x * e.powerWeight p t s x) • g i x) 2 volume := by
  obtain ⟨C', hC'⟩ := exists_eLpNorm_smul_gradient_le mol n E
  have hC : 0 ≤ C := (abs_nonneg _).trans (h0 0)
  set P := e.powerWeight p t s with hP
  have hP0 : ∀ x, 0 < P x := e.powerWeight_pos p t s
  have hPs : ContDiff ℝ ∞ P := e.contDiff_powerWeight p t s
  set c : ℝ := C * (1 + (p + t + s)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : C ≤ c := by
    have : 0 ≤ C * (p + t + s) := by positivity
    linarith
  have h1 := hC' W l g h (fun x => ψ x * P x) (Ω.indicator fun x => c * P x) (hψ.mul hPs)
    (fun x => by
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, abs_mul, abs_of_pos (hP0 x)]
        exact mul_le_mul_of_nonneg_right ((h0 x).trans hc1) (hP0 x).le
      · rw [Set.indicator_of_notMem hx, hz x hx, zero_mul, abs_zero])
    (fun j x => by
      rw [partialDeriv_mul (hψ.differentiable (by simp) x) (hPs.differentiable (by simp) x)]
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (hP0 x)]
        have h2 := mul_le_mul (h0 x) (e.abs_partialDeriv_powerWeight_le p ht hs j x)
          (abs_nonneg _) hC
        have h3 := mul_le_mul_of_nonneg_right (hd j x) (hP0 x).le
        simp only [hc]
        linarith
      · rw [Set.indicator_of_notMem hx, hz x hx, hdz j x hx, zero_mul, zero_mul, add_zero,
          abs_zero]) i
  refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · have h2 : (fun x => Ω.indicator (fun x => c * P x) x • W x) =
        Ω.indicator fun x => c • P x • W x := by
      funext x
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx, mul_smul]
      · simp only [Set.indicator_of_notMem hx, zero_smul]
    rw [h2]
    exact (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (hW.const_smul c)
  · have h2 : (fun x => (ψ x * P x) • mol.shifted E W l x) =
        Ω.indicator fun x => ψ x • P x • mol.shifted E W l x := by
      funext x
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx, mul_smul]
      · simp only [Set.indicator_of_notMem hx, hz x hx, zero_mul, zero_smul]
    rw [h2]
    refine (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 ?_
    refine hS.of_le_mul (c := C) (hψ.continuous.aestronglyMeasurable.smul
      hS.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _)

end Division

end MolecularGround
