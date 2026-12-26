module

public import MolecularGround.Analysis.Hardy
public import MolecularGround.Analysis.Energy

/-!
# The mass of a function in `H²` near one position of an electron

Let `y = ℓ x - c` be the position of one electron relative to a fixed point. For `f` in `H²` the
integral of `|f|²` over `|y| < r` is at most `C r³ ‖f‖²`, with the norm of `H²`
(`HasH2Laplacian.exists_integral_ball_le`). So the condition that `f` vanishes at `y = 0` passes to
limits in `H²`. The proof uses the field `y (|y|² + r²)^{-3/2}` and Hardy's inequality for `f` and
for its gradient.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

omit [DecidableEq ι] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- A subsequence of a sequence that converges in `L²` converges almost everywhere. -/
lemma L2Limit.exists_subseq {K : Set (EuclideanSpace ℝ ι)} {u : ℕ → EuclideanSpace ℝ ι → F}
    {f : EuclideanSpace ℝ ι → F} (h : L2Limit K u f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x, Tendsto (fun k => u (φ k) x) atTop (𝓝 (f x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h.tendsto).exists_seq_tendsto_ae

omit [CompleteSpace F] in
/-- `∑ ∫ |∂ᵢ∂ₖu|² = ∫ |Δu|²` for test functions. -/
lemma IsTest.sum_integral_sq_second {u : EuclideanSpace ℝ ι → F} (hu : IsTest u) :
    ∑ i, ∑ k, ∫ x, ‖partialDeriv k (partialDeriv i u) x‖ ^ 2 = ∫ x, ‖Δ u x‖ ^ 2 := by
  have mem : ∀ {v : EuclideanSpace ℝ ι → F}, IsTest v → MemLp v 2 volume := fun hv =>
    hv.memLp
  have hdiff : ∀ {v : EuclideanSpace ℝ ι → F}, IsTest v → Differentiable ℝ v := fun hv =>
    hv.smooth.differentiable (by simp)
  have parts : ∀ {v w : EuclideanSpace ℝ ι → F} (i : ι), IsTest v → IsTest w →
      ∫ x, ⟪v x, partialDeriv i w x⟫_ℝ = -∫ x, ⟪partialDeriv i v x, w x⟫_ℝ := fun i hv hw =>
    integral_inner_partialDeriv (hdiff hv) (hdiff hw) i
      (integrable_inner_of_memLp (mem (hv.partialDeriv i)) (mem hw))
      (integrable_inner_of_memLp (mem hv) (mem (hw.partialDeriv i)))
      (integrable_inner_of_memLp (mem hv) (mem hw))
  have h1 : ∀ i k, ∫ x, ‖partialDeriv k (partialDeriv i u) x‖ ^ 2 =
      ∫ x, ⟪partialDeriv i (partialDeriv i u) x, partialDeriv k (partialDeriv k u) x⟫_ℝ := by
    intro i k
    have h2 := parts k (hu.partialDeriv i) ((hu.partialDeriv i).partialDeriv k)
    have h3 := parts i (hu.partialDeriv i) ((hu.partialDeriv k).partialDeriv k)
    have h4 : ∀ x, partialDeriv k (partialDeriv k (partialDeriv i u)) x =
        partialDeriv i (partialDeriv k (partialDeriv k u)) x := by
      intro x
      have h5 : partialDeriv k (partialDeriv i u) = partialDeriv i (partialDeriv k u) :=
        funext fun x => partialDeriv_comm hu.smooth k i x
      rw [h5, partialDeriv_comm (hu.partialDeriv k).smooth k i]
    simp only [h4] at h2
    simp only [← real_inner_self_eq_norm_sq]
    linarith
  have h2 : ∀ x, ‖Δ u x‖ ^ 2 = ∑ i, ∑ k,
      ⟪partialDeriv i (partialDeriv i u) x, partialDeriv k (partialDeriv k u) x⟫_ℝ := by
    intro x
    rw [← real_inner_self_eq_norm_sq, laplacian_eq_sum_partialDeriv hu.smooth, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  simp only [h1, h2]
  have h3 : ∀ i k, Integrable fun x =>
      ⟪partialDeriv i (partialDeriv i u) x, partialDeriv k (partialDeriv k u) x⟫_ℝ := fun i k =>
    integrable_inner_of_memLp (mem ((hu.partialDeriv i).partialDeriv i))
      (mem ((hu.partialDeriv k).partialDeriv k))
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => h3 i k]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => h3 i k).symm

section Relative

variable {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F}
  {l : EuclideanSpace ℝ ι → F} {ℓ : EuclideanSpace ℝ ι →L[ℝ] R3} {σ : Fin 3 → ι}

omit [DecidableEq ι] [CompleteSpace F] in
/-- Bounds with the weight `1/|y|` pass to limits. -/
private lemma memLp_inv_of_tendsto (c : R3) {v : ℕ → EuclideanSpace ℝ ι → F}
    {w : EuclideanSpace ℝ ι → F} (hv : ∀ᵐ x, Tendsto (fun k => v k x) atTop (𝓝 (w x)))
    {B : ℝ} (hB : ∀ k, MemLp (fun x => ‖ℓ x - c‖⁻¹ • v k x) 2 volume ∧
      ∫ x, ‖‖ℓ x - c‖⁻¹ • v k x‖ ^ 2 ≤ B) :
    MemLp (fun x => ‖ℓ x - c‖⁻¹ • w x) 2 volume ∧ ∫ x, ‖‖ℓ x - c‖⁻¹ • w x‖ ^ 2 ≤ B :=
  memLp_of_tendsto (fun k => (hB k).1) (hv.mono fun _ hx => hx.const_smul _) fun k => (hB k).2

/-- Hardy's inequality for the gradient, for compact support. -/
private lemma HasH2Laplacian.hardy_gradient_compact (h : HasH2Laplacian f g l)
    (hc : HasCompactSupport f) (hσ : IsRelative ℓ σ) (hinj : Function.Injective σ) (c : R3)
    (i : ι) :
    MemLp (fun x => ‖ℓ x - c‖⁻¹ • g i x) 2 volume ∧
      ∫ x, ‖‖ℓ x - c‖⁻¹ • g i x‖ ^ 2 ≤ 4 * ∫ x, ‖l x‖ ^ 2 := by
  obtain ⟨K, -, u, hu, -, h1, h2⟩ := h.hasH1Gradient.exists_smoothing_compact hc
  replace h2 := h2 l h
  have key : ∀ k, MemLp (fun x => ‖ℓ x - c‖⁻¹ • partialDeriv i (u k) x) 2 volume ∧
      ∫ x, ‖‖ℓ x - c‖⁻¹ • partialDeriv i (u k) x‖ ^ 2 ≤ 4 * ∫ x, ‖Δ (u k) x‖ ^ 2 := by
    intro k
    have h3 := ((hu k).partialDeriv i).hasH1Gradient.hardy hσ c
    refine ⟨h3.1, h3.2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_four)⟩
    rw [← (hu k).sum_integral_sq_second]
    have h4 : ∀ i j, 0 ≤ ∫ x, ‖partialDeriv j (partialDeriv i (u k)) x‖ ^ 2 := fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    calc ∑ a, ∫ x, ‖partialDeriv (σ a) (partialDeriv i (u k)) x‖ ^ 2 =
          ∑ j ∈ Finset.univ.image σ, ∫ x, ‖partialDeriv j (partialDeriv i (u k)) x‖ ^ 2 :=
        (Finset.sum_image (f := fun j => ∫ x, ‖partialDeriv j (partialDeriv i (u k)) x‖ ^ 2)
          hinj.injOn).symm
      _ ≤ ∑ j, ∫ x, ‖partialDeriv j (partialDeriv i (u k)) x‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => h4 i j
      _ ≤ _ := Finset.single_le_sum
        (f := fun i => ∑ j, ∫ x, ‖partialDeriv j (partialDeriv i (u k)) x‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => h4 i j) (Finset.mem_univ i)
  have hlim : Tendsto (fun k => 4 * ∫ x, ‖Δ (u k) x‖ ^ 2) atTop (𝓝 (4 * ∫ x, ‖l x‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using (h2.integral_inner h2).const_mul 4
  obtain ⟨φ, hφ, hae⟩ := (h1 i).exists_subseq
  have step : ∀ ε > 0, MemLp (fun x => ‖ℓ x - c‖⁻¹ • g i x) 2 volume ∧
      ∫ x, ‖‖ℓ x - c‖⁻¹ • g i x‖ ^ 2 ≤ 4 * (∫ x, ‖l x‖ ^ 2) + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := ((hlim.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists_forall_of_atTop
    exact memLp_inv_of_tendsto c (v := fun k => partialDeriv i (u (φ (k + N))))
      (hae.mono fun x hx => hx.comp (tendsto_add_atTop_nat N))
      fun k => ⟨(key _).1, (key _).2.trans (hN _ (Nat.le_add_left N k)).le⟩
  exact ⟨(step 1 one_pos).1, le_of_forall_pos_le_add fun ε hε => (step ε hε).2⟩

/-- **Hardy's inequality for the gradient.** -/
lemma exists_hardy_gradient (ι : Type*) [Fintype ι] [DecidableEq ι] (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F)
      (l : EuclideanSpace ℝ ι → F), HasH2Laplacian f g l →
      ∀ (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (σ : Fin 3 → ι), IsRelative ℓ σ → Function.Injective σ →
      ∀ (c : R3) (i : ι), MemLp (fun x => ‖ℓ x - c‖⁻¹ • g i x) 2 volume ∧
        ∫ x, ‖‖ℓ x - c‖⁻¹ • g i x‖ ^ 2 ≤
          C * ((∫ x, ‖f x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2) := by
  obtain ⟨χ, C, hC, hχ, hχ1, hχe, hχd, hχl⟩ := exists_cutoff ι
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨12 * (1 + 4 * N * C ^ 2 + C ^ 2), by positivity, fun f g l h ℓ σ hσ hinj c i => ?_⟩
  have hd : ∀ k i x, |partialDeriv i (χ k) x| ≤ C := fun k i x =>
    (hχd k i x).trans (div_le_self hC (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hl : ∀ k x, |Δ (χ k) x| ≤ C := fun k x =>
    (hχl k x).trans (div_le_self hC (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hv : ∀ x, Tendsto (fun k => χ k x • g i x + partialDeriv i (χ k) x • f x) atTop
      (𝓝 (g i x)) := by
    intro x
    have h1 : Tendsto (fun k => χ k x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((hχe x).mono fun k hk => hk.symm)
    have h2 : Tendsto (fun k => partialDeriv i (χ k) x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hχd k i x)
        (by simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C)
    simpa using (h1.smul_const (g i x)).add (h2.smul_const (f x))
  have hf2 := h.hasH1Gradient.memLp.integrable_norm_pow two_ne_zero
  have hg2 := fun i => (h.hasH1Gradient.memLp_gradient i).integrable_norm_pow two_ne_zero
  have hl2 := h.memLp_laplacian.integrable_norm_pow two_ne_zero
  refine memLp_inv_of_tendsto c (ae_of_all _ hv) fun k => ?_
  have h1 := h.smul_test (hχ k)
  have h2 := h1.hardy_gradient_compact ((hχ k).compact.smul_right) hσ hinj c i
  refine ⟨h2.1, h2.2.trans ?_⟩
  have h3 : ∀ x, ‖χ k x • l x + (2 : ℝ) • ∑ i, partialDeriv i (χ k) x • g i x +
      Δ (χ k) x • f x‖ ^ 2 ≤
      3 * ‖l x‖ ^ 2 + 12 * N * C ^ 2 * (∑ i, ‖g i x‖ ^ 2) + 3 * C ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    have k1 : ‖χ k x • l x‖ ^ 2 ≤ ‖l x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hχ1 k x))
    have k2 : ‖Δ (χ k) x • f x‖ ^ 2 ≤ C ^ 2 * ‖f x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hl k x) 2) (sq_nonneg _)
    have k3 : ‖∑ i, partialDeriv i (χ k) x • g i x‖ ^ 2 ≤ N * C ^ 2 * ∑ i, ‖g i x‖ ^ 2 := by
      calc _ ≤ (∑ i, ‖partialDeriv i (χ k) x • g i x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ N * ∑ i, ‖partialDeriv i (χ k) x • g i x‖ ^ 2 := by
            simpa [hN] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun i => ‖partialDeriv i (χ k) x • g i x‖)
        _ ≤ N * ∑ i, C ^ 2 * ‖g i x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hN0
            rw [norm_smul, mul_pow, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd k i x) 2)
              (sq_nonneg _)
        _ = _ := by rw [← Finset.mul_sum]; ring
    have k4 : ‖χ k x • l x + (2 : ℝ) • ∑ i, partialDeriv i (χ k) x • g i x +
        Δ (χ k) x • f x‖ ≤ ‖χ k x • l x‖ + 2 * ‖∑ i, partialDeriv i (χ k) x • g i x‖ +
          ‖Δ (χ k) x • f x‖ := by
      refine (norm_add₃_le).trans (le_of_eq ?_)
      rw [norm_smul (2 : ℝ), Real.norm_two]
    have k5 := pow_le_pow_left₀ (norm_nonneg _) k4 2
    nlinarith [sq_nonneg (‖χ k x • l x‖ - 2 * ‖∑ i, partialDeriv i (χ k) x • g i x‖),
      sq_nonneg (‖χ k x • l x‖ - ‖Δ (χ k) x • f x‖),
      sq_nonneg (2 * ‖∑ i, partialDeriv i (χ k) x • g i x‖ - ‖Δ (χ k) x • f x‖)]
  have hg2s : Integrable fun x => ∑ i, ‖g i x‖ ^ 2 := integrable_finsetSum _ fun i _ => hg2 i
  have h4 := integral_mono (h1.memLp_laplacian.integrable_norm_pow two_ne_zero)
    (((hl2.const_mul 3).add (hg2s.const_mul (12 * N * C ^ 2))).add (hf2.const_mul (3 * C ^ 2))) h3
  have h5 := integral_add ((hl2.const_mul 3).add (hg2s.const_mul (12 * N * C ^ 2)))
    (hf2.const_mul (3 * C ^ 2))
  have h6 := integral_add (hl2.const_mul 3) (hg2s.const_mul (12 * N * C ^ 2))
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hg2 i] at h6
  rw [integral_const_mul] at h5
  have h7 := h4.trans (le_of_eq (h5.trans (congrArg (· + _) h6)))
  have n1 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∑ i, ∫ x, ‖g i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have n3 : 0 ≤ ∫ x, ‖l x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have m1 : 0 ≤ N * C ^ 2 := by positivity
  have m2 : 0 ≤ C ^ 2 := sq_nonneg C
  generalize (∫ x, ‖f x‖ ^ 2) = I1 at *
  generalize (∑ i, ∫ x, ‖g i x‖ ^ 2) = I2 at *
  generalize (∫ x, ‖l x‖ ^ 2) = I3 at *
  nlinarith [mul_nonneg m1 n1, mul_nonneg m1 n2, mul_nonneg m1 n3, mul_nonneg m2 n1,
    mul_nonneg m2 n2, mul_nonneg m2 n3]

omit [DecidableEq ι] in
/-- The field `y (|y|² + r²)^{-3/2}` along the axis `a` and its derivative. -/
private lemma traceField [DecidableEq ι] (hσ : IsRelative ℓ σ) (c : R3) {r : ℝ} (hr : 0 < r)
    (a : Fin 3) :
    ContDiff ℝ ∞ (fun x => (ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(3 / 2) : ℝ)) ∧
    ∀ x, partialDeriv (σ a)
        (fun x => (ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(3 / 2) : ℝ)) x =
      (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(3 / 2) : ℝ) -
        3 * (ℓ x - c) a ^ 2 * (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(5 / 2) : ℝ) := by
  have hpos : ∀ x, ‖ℓ x - c‖ ^ 2 + r ^ 2 ≠ 0 := fun x => by positivity
  have hc : ContDiff ℝ ∞ fun x => (ℓ x - c) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp (ℓ.contDiff.sub contDiff_const)
  have hs : ContDiff ℝ ∞ fun x => (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(3 / 2) : ℝ) :=
    (contDiff_normSq_sub.add contDiff_const).rpow_const_of_ne hpos
  refine ⟨hc.mul hs, fun x => ?_⟩
  rw [partialDeriv_mul (hc.differentiable (by simp) x) (hs.differentiable (by simp) x)]
  have h1 := hσ.partialDeriv_sub_apply c a x
  have h2 : partialDeriv (σ a) (fun x => (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(3 / 2) : ℝ)) x =
      -3 * (ℓ x - c) a * (‖ℓ x - c‖ ^ 2 + r ^ 2) ^ (-(5 / 2) : ℝ) := by
    have h := hasFDerivAt_normSq_comp (ℓ := ℓ) (c := c) (x := x)
      (ψ := fun t => (t + r ^ 2) ^ (-(3 / 2) : ℝ))
      (((hasDerivAt_id _).add_const (r ^ 2)).rpow_const (Or.inl (hpos x)))
    have h3 : (-(3 / 2) - 1 : ℝ) = -(5 / 2) := by norm_num
    rw [partialDeriv, h.fderiv]
    simp [hσ a, EuclideanSpace.inner_single_right, h3]
    ring
  rw [h1, h2]
  ring

/-- **The mass near one position.** For `f` in `H²` the integral of `|f|²` over the configurations
with one electron in a ball of radius `r` is at most `C r³` times the square of the norm. -/
theorem HasH2Laplacian.exists_integral_ball_le (ι : Type*) [Fintype ι] [DecidableEq ι] (F : Type*)
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ ι → F) (g : ι → EuclideanSpace ℝ ι → F)
      (l : EuclideanSpace ℝ ι → F), HasH2Laplacian f g l →
      ∀ (ℓ : EuclideanSpace ℝ ι →L[ℝ] R3) (σ : Fin 3 → ι), IsRelative ℓ σ → Function.Injective σ →
      ∀ (c : R3) (r : ℝ), 0 < r → ∫ x in {x | ‖ℓ x - c‖ < r}, ‖f x‖ ^ 2 ≤
        C * r ^ 3 * ((∫ x, ‖f x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2) := by
  obtain ⟨C, hC, hg⟩ := exists_hardy_gradient ι F
  refine ⟨2 * (3 * C + 12), by positivity, fun f g l h ℓ σ hσ hinj c r hr => ?_⟩
  set A : ℝ := (∫ x, ‖f x‖ ^ 2) + (∑ i, ∫ x, ‖g i x‖ ^ 2) + ∫ x, ‖l x‖ ^ 2 with hA
  set s : EuclideanSpace ℝ ι → ℝ := fun x => ‖ℓ x - c‖ ^ 2 + r ^ 2 with hs
  set G : Fin 3 → EuclideanSpace ℝ ι → ℝ := fun a x =>
    (ℓ x - c) a * s x ^ (-(3 / 2) : ℝ) with hG
  have hs0 : ∀ x, 0 < s x := fun x => by simp only [hs]; positivity
  have hsr : ∀ x, r ^ 2 ≤ s x := fun x => le_add_of_nonneg_left (sq_nonneg _)
  have hsρ : ∀ x, ‖ℓ x - c‖ ^ 2 ≤ s x := fun x => le_add_of_nonneg_right (sq_nonneg _)
  have hza : ∀ a x, (ℓ x - c) a ^ 2 ≤ ‖ℓ x - c‖ ^ 2 := by
    intro a x
    rw [EuclideanSpace.norm_sq_eq]
    simpa using Finset.single_le_sum (f := fun a => ‖(ℓ x - c) a‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ a)
  have p1 : ∀ x, s x ^ (-(3 / 2) : ℝ) = s x * s x ^ (-(5 / 2) : ℝ) := fun x => by
    conv_rhs => rw [← Real.rpow_one (s x), ← Real.rpow_mul (hs0 x).le,
      ← Real.rpow_add (hs0 x)]
    norm_num
  have p2 : ∀ {t : ℝ}, 0 < t → (t ^ 2) ^ (-(3 / 2) : ℝ) = (t ^ 3)⁻¹ := by
    intro t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]
    norm_num
  have p0 : ∀ x (e : ℝ), 0 ≤ s x ^ e := fun x e => Real.rpow_nonneg (hs0 x).le e
  have p3 : ∀ x, s x ^ (-(3 / 2) : ℝ) ≤ (r ^ 3)⁻¹ := fun x => by
    rw [← p2 hr]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hsr x) (by norm_num)
  -- The size of the field.
  have hGle : ∀ a x, |G a x| ≤ ‖ℓ x - c‖⁻¹ ^ 2 := by
    intro a x
    rcases eq_or_ne (ℓ x - c) 0 with h0 | h0
    · have h1 : (ℓ x - c) a = 0 := by rw [h0]; rfl
      simp only [hG, h1, zero_mul, abs_zero]
      positivity
    · have h1 : 0 < ‖ℓ x - c‖ := norm_pos_iff.2 h0
      have h2 : s x ^ (-(3 / 2) : ℝ) ≤ (‖ℓ x - c‖ ^ 3)⁻¹ := by
        rw [← p2 h1]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (hsρ x) (by norm_num)
      rw [abs_mul, abs_of_nonneg (p0 x _)]
      calc _ ≤ ‖ℓ x - c‖ * (‖ℓ x - c‖ ^ 3)⁻¹ :=
            mul_le_mul (abs_le_of_sq_le_sq (hza a x) (norm_nonneg _)) h2 (p0 x _) (norm_nonneg _)
        _ = _ := by field_simp
  have hbound : ∀ a x, |G a x| ≤ (r ^ 2)⁻¹ + 4 * (r ^ 3)⁻¹ ∧
      |partialDeriv (σ a) (G a) x| ≤ (r ^ 2)⁻¹ + 4 * (r ^ 3)⁻¹ := by
    intro a x
    have e1 : 0 ≤ (r ^ 2)⁻¹ := by positivity
    have e2 : 0 ≤ (r ^ 3)⁻¹ := by positivity
    constructor
    · have h1 : |(ℓ x - c) a| ≤ √(s x) :=
        Real.abs_le_sqrt ((hza a x).trans (hsρ x))
      have h2 : √(s x) * s x ^ (-(3 / 2) : ℝ) = (s x)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hs0 x), ← Real.rpow_neg_one]
        norm_num
      have h3 : |G a x| ≤ (s x)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (p0 x _), ← h2]
        exact mul_le_mul_of_nonneg_right h1 (p0 x _)
      have h4 : (s x)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) (hsr x)
      linarith
    · rw [(traceField hσ c hr a).2 x, abs_le]
      have h1 : (ℓ x - c) a ^ 2 * s x ^ (-(5 / 2) : ℝ) ≤ s x ^ (-(3 / 2) : ℝ) := by
        rw [p1]
        exact mul_le_mul_of_nonneg_right ((hza a x).trans (hsρ x)) (p0 x _)
      have h2 := mul_nonneg (sq_nonneg ((ℓ x - c) a)) (p0 x (-(5 / 2)))
      have h3 := p3 x
      have h4 := p0 x (-(3 / 2))
      constructor <;> simp only [hs] at * <;> nlinarith
  have hGm : ∀ a, ContDiff ℝ ∞ (G a) := fun a => (traceField hσ c hr a).1
  have hH := h.hasH1Gradient
  have hf2 := hH.memLp.integrable_norm_pow two_ne_zero
  obtain ⟨hf3, hf4⟩ := hH.hardy hσ c
  have hdf : ∀ a, Integrable fun x => partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 := fun a =>
    hf2.bdd_mul (contDiff_partialDeriv (hGm a) _).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (hbound a x).2)
  have hGf : ∀ a, Integrable fun x => G a x * ⟪g (σ a) x, f x⟫_ℝ := fun a =>
    (integrable_inner_of_memLp (hH.memLp_gradient _) hH.memLp).bdd_mul
      (hGm a).continuous.aestronglyMeasurable (ae_of_all _ fun x => (hbound a x).1)
  -- Each axis contributes at most the two integrals of Hardy's inequality.
  have h1 : ∀ a, ∫ x, partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 ≤ C * A + 4 * A := by
    intro a
    obtain ⟨hg1, hg2⟩ := hg f g l h ℓ σ hσ hinj c (σ a)
    rw [hH.integral_partialDeriv_mul_sq (hGm a) (σ a) fun x _ => hbound a x, ← integral_const_mul,
      ← integral_neg]
    have h2 : ∀ x, -(2 * (G a x * ⟪g (σ a) x, f x⟫_ℝ)) ≤
        ‖‖ℓ x - c‖⁻¹ • g (σ a) x‖ ^ 2 + ‖‖ℓ x - c‖⁻¹ • f x‖ ^ 2 := by
      intro x
      have h3 : -(G a x * ⟪g (σ a) x, f x⟫_ℝ) ≤ ‖ℓ x - c‖⁻¹ ^ 2 * (‖g (σ a) x‖ * ‖f x‖) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (hGle a x) (abs_real_inner_le_norm _ _) (abs_nonneg _) (sq_nonneg _)
      rw [norm_smul, norm_smul, norm_inv, norm_norm]
      nlinarith [sq_nonneg (‖ℓ x - c‖⁻¹ * ‖g (σ a) x‖ - ‖ℓ x - c‖⁻¹ * ‖f x‖)]
    refine (integral_mono ((hGf a).const_mul 2).neg ((hg1.integrable_norm_pow two_ne_zero).add
      (hf3.integrable_norm_pow two_ne_zero)) h2).trans ?_
    refine (le_of_eq (integral_add (hg1.integrable_norm_pow two_ne_zero)
      (hf3.integrable_norm_pow two_ne_zero))).trans (add_le_add hg2 (hf4.trans ?_))
    refine mul_le_mul_of_nonneg_left ?_ zero_le_four
    have n1 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have n3 : 0 ≤ ∫ x, ‖l x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have n2 : ∑ a, ∫ x, ‖g (σ a) x‖ ^ 2 ≤ ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun i => ∫ x, ‖g i x‖ ^ 2) hinj.injOn]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => integral_nonneg fun _ => sq_nonneg _
    linarith
  have h2 : ∫ x, ∑ a, partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 ≤ 3 * (C * A + 4 * A) := by
    rw [integral_finsetSum _ fun a _ => hdf a]
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => h1 a).trans (le_of_eq ?_)
    simp
    ring
  -- The divergence of the field is positive, and at least `1 / (2 r³)` in the ball.
  have h3 : ∀ x, ∑ a, partialDeriv (σ a) (G a) x = 3 * r ^ 2 * s x ^ (-(5 / 2) : ℝ) := by
    intro x
    have h4 : ∀ a, partialDeriv (σ a) (G a) x =
        s x ^ (-(3 / 2) : ℝ) - 3 * s x ^ (-(5 / 2) : ℝ) * (ℓ x - c) a ^ 2 := fun a => by
      rw [(traceField hσ c hr a).2 x]
      ring
    have h5 : ∑ a, (ℓ x - c) a ^ 2 = ‖ℓ x - c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, h5]
    rw [p1]
    simp [hs]
    ring
  have h4 : ∀ x, ‖ℓ x - c‖ < r → 1 / (2 * r ^ 3) ≤ 3 * r ^ 2 * s x ^ (-(5 / 2) : ℝ) := by
    intro x hx
    have h5 : s x ≤ (17 / 12 * r) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
      simp only [hs]
      nlinarith
    have h6 : ((17 / 12 * r) ^ 2) ^ (-(5 / 2) : ℝ) = ((17 / 12 * r) ^ 5)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_neg (by positivity)]
      norm_num
    have h7 := Real.rpow_le_rpow_of_nonpos (hs0 x) h5 (by norm_num : (-(5 / 2) : ℝ) ≤ 0)
    rw [h6] at h7
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 (by positivity))
    rw [div_le_iff₀ (by positivity)]
    field_simp
    norm_num
  have hS : MeasurableSet {x | ‖ℓ x - c‖ < r} :=
    measurableSet_lt (ℓ.continuous.sub continuous_const).norm.measurable measurable_const
  have h5 : ∫ x in {x | ‖ℓ x - c‖ < r}, ‖f x‖ ^ 2 ≤
      ∫ x, 2 * r ^ 3 * ∑ a, partialDeriv (σ a) (G a) x * ‖f x‖ ^ 2 := by
    rw [← integral_indicator hS]
    refine integral_mono (hf2.indicator hS)
      ((integrable_finsetSum _ fun a _ => hdf a).const_mul _) fun x => ?_
    simp only [← Finset.sum_mul, h3]
    have h6 := p0 x (-(5 / 2))
    by_cases hx : x ∈ {x | ‖ℓ x - c‖ < r}
    · rw [Set.indicator_of_mem hx]
      have h7 := h4 x hx
      rw [div_le_iff₀ (by positivity)] at h7
      nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖f x‖)]
    · rw [Set.indicator_of_notMem hx]
      positivity
  refine h5.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

end Relative

end MolecularGround
