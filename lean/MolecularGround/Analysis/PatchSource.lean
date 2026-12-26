module

public import MolecularGround.Analysis.PatchCutoff
public import MolecularGround.Analysis.CutoffGradient

/-!
# The source of a solution under a cutoff

Let `w` be in `H²`, and let `φ = ψ²` be a cutoff with bounded derivatives. Then
`(H_n - E)(φ w) = φ (H_n - E) w - ∇φ · ∇w - ½ Δφ w` (`HasH2Laplacian.cutoff`). The last two terms
are zero where `φ` is locally constant. If `w` and `(H_n - E) w` have an exponential weight on the
support of `φ`, then so has `ψ ∇w` (`IsCutoff.exists_gradient_le`), and hence the two terms. For a
solution of `H_n w = E w` this bounds the whole source (`IsH2Solution.exists_source_bound`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

section Bracket

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Config n →L[ℝ] F}

lemma contDiff_bracket : ContDiff ℝ ∞ fun x => √(1 + ‖L x‖ ^ 2) :=
  (contDiff_const.add (L.contDiff.norm_sq ℝ)).sqrt fun x => by positivity

lemma norm_le_bracket (a : ℝ) : a ≤ √(1 + a ^ 2) := Real.le_sqrt_of_sq_le (by linarith)

lemma bracket_le {a : ℝ} (ha : 0 ≤ a) : √(1 + a ^ 2) ≤ 1 + a :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

lemma abs_partialDeriv_bracket_le (hL : ∀ x, ‖L x‖ ≤ ‖x‖) (i : Fin n × Fin 3) (x : Config n) :
    |partialDeriv i (fun x => √(1 + ‖L x‖ ^ 2)) x| ≤ 1 := by
  have h1 : ∀ a b : ℝ, 0 ≤ b → √(1 + a ^ 2) ≤ √(1 + b ^ 2) + |a - b| := by
    intro a b hb
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2)
    have h3 : (a - b) * b ≤ |a - b| * √(1 + b ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hb).trans
        (mul_le_mul_of_nonneg_left (norm_le_bracket b) (abs_nonneg _))
    nlinarith [sq_abs (a - b)]
  have h2 : LipschitzWith 1 fun x => √(1 + ‖L x‖ ^ 2) := by
    refine LipschitzWith.of_le_add_mul 1 fun x y => ?_
    refine (h1 _ _ (norm_nonneg _)).trans (add_le_add_right ?_ _)
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact hL _
  have h3 := (fderiv ℝ (fun x => √(1 + ‖L x‖ ^ 2)) x).le_opNorm (EuclideanSpace.single i 1)
  have h4 := norm_fderiv_le_of_lipschitz ℝ h2 (x₀ := x)
  have h5 : ‖(EuclideanSpace.single i 1 : Config n)‖ = 1 := by simp
  rw [h5, mul_one, Real.norm_eq_abs] at h3
  exact h3.trans h4

end Bracket

/-- A smooth function comparable to `t|X| + s|y|`. -/
def Division.bracket (e : Division n m q) (t s : ℝ) (x : Config n) : ℝ :=
  t * √(1 + ‖e.leavingL x‖ ^ 2) + s * √(1 + ‖e.stayingL x‖ ^ 2)

namespace Division

variable (e : Division n m q) {t s : ℝ}

lemma contDiff_bracket : ContDiff ℝ ∞ (e.bracket t s) :=
  (contDiff_const.mul MolecularGround.contDiff_bracket).add
    (contDiff_const.mul MolecularGround.contDiff_bracket)

lemma le_bracket (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Config n) :
    t * ‖e.leaving x‖ + s * ‖e.staying x‖ ≤ e.bracket t s x :=
  add_le_add (mul_le_mul_of_nonneg_left (norm_le_bracket _) ht)
    (mul_le_mul_of_nonneg_left (norm_le_bracket _) hs)

lemma bracket_le (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Config n) :
    e.bracket t s x ≤ t + s + (t * ‖e.leaving x‖ + s * ‖e.staying x‖) := by
  have h1 := mul_le_mul_of_nonneg_left (MolecularGround.bracket_le (norm_nonneg (e.leaving x))) ht
  have h2 := mul_le_mul_of_nonneg_left (MolecularGround.bracket_le (norm_nonneg (e.staying x))) hs
  simp only [bracket, leavingL_apply, stayingL_apply]
  linarith

lemma abs_partialDeriv_bracket_le (ht : 0 ≤ t) (hs : 0 ≤ s) (i : Fin n × Fin 3) (x : Config n) :
    |partialDeriv i (e.bracket t s) x| ≤ t + s := by
  have h1 : ContDiff ℝ ∞ fun x => √(1 + ‖e.leavingL x‖ ^ 2) := MolecularGround.contDiff_bracket
  have h2 : ContDiff ℝ ∞ fun x => √(1 + ‖e.stayingL x‖ ^ 2) := MolecularGround.contDiff_bracket
  have h3 : partialDeriv i (e.bracket t s) x =
      t * partialDeriv i (fun x => √(1 + ‖e.leavingL x‖ ^ 2)) x +
        s * partialDeriv i (fun x => √(1 + ‖e.stayingL x‖ ^ 2)) x := by
    rw [← partialDeriv_const_mul h1, ← partialDeriv_const_mul h2]
    exact partialDeriv_add ((contDiff_const.mul h1).differentiable (by simp) x)
      ((contDiff_const.mul h2).differentiable (by simp) x) i
  have h4 := mul_le_mul_of_nonneg_left (MolecularGround.abs_partialDeriv_bracket_le
    (L := e.leavingL) (norm_leaving_le e) i x) ht
  have h5 := mul_le_mul_of_nonneg_left (MolecularGround.abs_partialDeriv_bracket_le
    (L := e.stayingL) (norm_staying_le e) i x) hs
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
  linarith

end Division

/-- The product rule in `H²` for a smooth function with bounded derivatives. -/
lemma HasH2Laplacian.smul_of_bounded {w l : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH2Laplacian w g l) {a : Config n → ℝ} (ha : ContDiff ℝ ∞ a) {C : ℝ}
    (h0 : ∀ x, |a x| ≤ C) (h1 : ∀ i x, |partialDeriv i a x| ≤ C) (h2 : ∀ x, |Δ a x| ≤ C) :
    HasH2Laplacian (fun x => a x • w x) (fun i x => a x • g i x + partialDeriv i a x • w x)
      fun x => a x • l x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • w x := by
  have hw := h.hasH1Gradient.memLp
  have hg := h.hasH1Gradient.memLp_gradient
  have k0 : ∀ {v : Config n → ℂ}, MemLp v 2 volume → MemLp (fun x => a x • v x) 2 volume :=
    fun hv => memLp_smul_of_bounded ha.continuous.aestronglyMeasurable h0 hv
  have k1 : ∀ i {v : Config n → ℂ}, MemLp v 2 volume →
      MemLp (fun x => partialDeriv i a x • v x) 2 volume := fun i _ hv =>
    memLp_smul_of_bounded (contDiff_partialDeriv ha i).continuous.aestronglyMeasurable (h1 i) hv
  have k2 : MemLp (fun x => Δ a x • w x) 2 volume :=
    memLp_smul_of_bounded (contDiff_laplacian ha).continuous.aestronglyMeasurable h2 hw
  exact h.smul_of_memLp ha (k0 hw) (fun i => (k0 (hg i)).add (k1 i hw))
    (((k0 h.memLp_laplacian).add ((memLp_finsetSum _ fun i _ => k1 i (hg i)).const_smul 2)).add k2)

/-- The source `-∇φ · ∇w - ½ Δφ w` of `φ w`. -/
def cutoffSource (φ : Config n → ℝ) (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ)
    (x : Config n) : ℂ :=
  -(∑ i, partialDeriv i φ x • g i x) - (1 / 2 * Δ φ x) • w x

section Source

variable {mol : Molecule} {E C : ℝ} {w : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
  {Ω T : Set (Config n)} {ψ φ : Config n → ℝ}

/-- **A function in `H²` under a cutoff.** -/
lemma HasH2Laplacian.cutoff {l : Config n → ℂ} (h : HasH2Laplacian w g l)
    (hφ : IsCutoff Ω T C ψ φ) :
    ∃ lv, HasH2Laplacian (fun x => φ x • w x)
        (fun i x => φ x • g i x + partialDeriv i φ x • w x) lv ∧
      ∀ (mol : Molecule) (E : ℝ) (x), mol.shifted E (fun x => φ x • w x) lv x =
        φ x • mol.shifted E w l x + cutoffSource φ w g x := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ.root_le 0)
  have h1 : ∀ x, |φ x| ≤ 1 + C + C * C := fun x => by
    rw [abs_of_nonneg (hφ.nonneg x)]
    exact (hφ.le_one x).trans (by nlinarith)
  have h2 : ∀ i x, |partialDeriv i φ x| ≤ 1 + C + C * C := fun i x =>
    (hφ.deriv_le i x).trans ((mul_le_mul_of_nonneg_left (hφ.root_le x) hC).trans (by linarith))
  have h3 : ∀ x, |Δ φ x| ≤ 1 + C + C * C := fun x => (hφ.laplacian_le x).trans (by nlinarith)
  refine ⟨_, HasH2Laplacian.smul_of_bounded h hφ.smooth h1 h2 h3, fun mol E x => ?_⟩
  rw [Molecule.shifted, Molecule.shifted, cutoffSource]
  module

/-- **The equation under a cutoff.** -/
lemma IsH2Solution.cutoff (h : IsH2Solution mol E w g) (hφ : IsCutoff Ω T C ψ φ) :
    ∃ lv, HasH2Laplacian (fun x => φ x • w x)
        (fun i x => φ x • g i x + partialDeriv i φ x • w x) lv ∧
      ∀ x, mol.shifted E (fun x => φ x • w x) lv x = cutoffSource φ w g x := by
  obtain ⟨lv, h1, h2⟩ := HasH2Laplacian.cutoff h hφ
  refine ⟨lv, h1, fun x => ?_⟩
  rw [h2, shifted_eq_zero, smul_zero, zero_add]

lemma cutoffSource_eq_zero (hφ : IsCutoff Ω T C ψ φ) {x : Config n} (hx : x ∉ Ω ∨ x ∈ T) :
    cutoffSource φ w g x = 0 := by
  simp [cutoffSource, hφ.deriv_eq_zero _ x hx, hφ.laplacian_eq_zero x hx]

/-- A weight on the set `Ω`. -/
lemma eLpNorm_indicator_smul (hΩ : MeasurableSet Ω) (a : Config n → ℝ) (v : Config n → ℂ) :
    eLpNorm (fun x => Ω.indicator a x • v x) 2 volume =
      eLpNorm (fun x => a x • v x) 2 (volume.restrict Ω) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  congr 1
  funext x
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- **The gradient has the weight of the function,** under a bounded smooth function that is zero
outside `Ω`. -/
theorem exists_weighted_gradient_le (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x, |ψ x| ≤ C)
    (hd : ∀ i x, |partialDeriv i ψ x| ≤ C) (hz : ∀ x ∉ Ω, ψ x = 0)
    (hdz : ∀ i, ∀ x ∉ Ω, partialDeriv i ψ x = 0) (hΩ : MeasurableSet Ω)
    (mol : Molecule) (E : ℝ) (e : Division n m q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∃ C' : ℝ≥0, ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian w g l → ∀ i,
      eLpNorm (fun x => (ψ x * Real.exp (e.bracket t s x)) • g i x) 2 volume ≤ C' *
        (eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2
          (volume.restrict Ω) +
        eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) •
          mol.shifted E w l x) 2 (volume.restrict Ω)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h0 0)
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_smul_gradient_le mol n E
  set Φ := e.bracket t s with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := e.contDiff_bracket
  have hexp : ContDiff ℝ ∞ fun x => Real.exp (Φ x) := Real.contDiff_exp.comp hΦs
  have hexp0 : ∀ x, 0 < Real.exp (Φ x) := fun x => Real.exp_pos _
  set B := C * (1 + t + s) with hB
  have hB0 : 0 ≤ B := by positivity
  -- The bounded weight and the smooth weight.
  have h1 : ∀ v : Config n → ℂ, AEStronglyMeasurable v volume →
      eLpNorm (fun x => (B * Ω.indicator (fun x => Real.exp (Φ x)) x) • v x) 2 volume ≤
        ENNReal.ofReal (B * Real.exp (t + s)) *
          eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • v x) 2
            (volume.restrict Ω) := by
    intro v hv
    have h2 : (fun x => (B * Ω.indicator (fun x => Real.exp (Φ x)) x) • v x) =
        fun x => Ω.indicator (fun x => B * Real.exp (Φ x)) x • v x := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [h2, eLpNorm_indicator_smul hΩ]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (((continuous_const.mul hexp.continuous).aestronglyMeasurable.smul hv.restrict)) ?_ 2
    refine ae_of_all _ fun x => ?_
    change ‖(B * Real.exp (Φ x)) • v x‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      mul_assoc B (Real.exp (t + s)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (e.bracket_le ht hs x)) hB0) (norm_nonneg _)
  refine ⟨C₁ * Real.toNNReal (B * Real.exp (t + s)), fun w l g h i => ?_⟩
  refine (hC₁ w l g h (fun x => ψ x * Real.exp (Φ x))
    (fun x => B * Ω.indicator (fun x => Real.exp (Φ x)) x)
    (hψ.mul hexp) (fun x => ?_) (fun i x => ?_) i).trans ?_
  · by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, abs_mul, abs_of_pos (hexp0 x)]
      refine mul_le_mul_of_nonneg_right ((h0 x).trans ?_) (hexp0 x).le
      rw [hB]
      nlinarith
    · rw [hz x hx, zero_mul, abs_zero, Set.indicator_of_notMem hx, mul_zero]
  · rw [partialDeriv_mul (hψ.differentiable (by simp) x)
      (hexp.differentiable (by simp) x), partialDeriv_exp (hΦs.differentiable (by simp) x)]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, show ψ x * (Real.exp (Φ x) * partialDeriv i Φ x) +
        partialDeriv i ψ x * Real.exp (Φ x) =
          (ψ x * partialDeriv i Φ x + partialDeriv i ψ x) * Real.exp (Φ x) by ring, abs_mul,
        abs_of_pos (hexp0 x)]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (hexp0 x).le
      rw [abs_mul, hB]
      have h4 := mul_le_mul (h0 x) (e.abs_partialDeriv_bracket_le ht hs i x)
        (abs_nonneg _) hC
      have h5 := hd i x
      linarith
    · rw [hz x hx, hdz i x hx, zero_mul, zero_mul, add_zero,
        abs_zero, Set.indicator_of_notMem hx, mul_zero]
  · have h2 := h.memLp_shifted (mol := mol) (E := E)
    have h3 : eLpNorm (fun x => (ψ x * Real.exp (Φ x)) • mol.shifted E w l x) 2 volume ≤
        eLpNorm (fun x => (B * Ω.indicator (fun x => Real.exp (Φ x)) x) •
          mol.shifted E w l x) 2 volume := by
      refine eLpNorm_mono ((hψ.continuous.mul
        hexp.continuous).aestronglyMeasurable.smul h2.aestronglyMeasurable) fun x => ?_
      rw [norm_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hB0]
        refine mul_le_mul_of_nonneg_right ((h0 x).trans ?_) (norm_nonneg _)
        rw [hB]
        nlinarith
      · rw [hz x hx, zero_mul, norm_zero]
        exact norm_nonneg _
    rw [ENNReal.coe_mul, mul_assoc, mul_add (_ : ℝ≥0∞) (eLpNorm _ _ (volume.restrict Ω))]
    exact mul_le_mul_right (add_le_add (h1 _ h.hasH1Gradient.memLp.aestronglyMeasurable)
      (h3.trans (h1 _ h2.aestronglyMeasurable))) _

/-- The gradient of a function under a cutoff has the weight of the function. -/
theorem IsCutoff.exists_gradient_le (hφ : IsCutoff Ω T C ψ φ) (hΩ : MeasurableSet Ω)
    (mol : Molecule) (E : ℝ) (e : Division n m q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∃ C' : ℝ≥0, ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian w g l → ∀ i,
      eLpNorm (fun x => (ψ x * Real.exp (e.bracket t s x)) • g i x) 2 volume ≤ C' *
        (eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2
          (volume.restrict Ω) +
        eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) •
          mol.shifted E w l x) 2 (volume.restrict Ω)) :=
  exists_weighted_gradient_le hφ.smooth_root hφ.root_le hφ.root_deriv_le hφ.root_eq_zero
    hφ.root_deriv_eq_zero hΩ mol E e ht hs

/-- The source is bounded by the gradient and the function. -/
lemma IsCutoff.norm_cutoffSource_le (hφ : IsCutoff Ω T C ψ φ) {x : Config n} :
    ‖cutoffSource φ w g x‖ ≤ ∑ i, C * |ψ x| * ‖g i x‖ + C * ‖w x‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ.deriv_le i x) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [hφ.laplacian_le x, abs_nonneg (Δ φ x)]

/-- **The source has the weight of the function.** -/
theorem IsCutoff.exists_source_le (hφ : IsCutoff Ω T C ψ φ) (hΩ : MeasurableSet Ω)
    (mol : Molecule) (E : ℝ) (e : Division n m q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∃ C' : ℝ≥0, ∀ (w l : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ),
      HasH2Laplacian w g l →
      eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • cutoffSource φ w g x) 2
        volume ≤ C' *
        (eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2
          (volume.restrict Ω) +
        eLpNorm (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) •
          mol.shifted E w l x) 2 (volume.restrict Ω)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ.root_le 0)
  obtain ⟨C₁, hC₁⟩ := hφ.exists_gradient_le hΩ mol E e ht hs
  set W : Config n → ℝ := fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) with hW
  have hWc : Continuous W := Real.continuous_exp.comp
    ((continuous_const.mul e.continuous_leaving.norm).add
      (continuous_const.mul e.continuous_staying.norm))
  refine ⟨C.toNNReal * (Fintype.card (Fin n × Fin 3) * C₁ + 1), fun w l g h => ?_⟩
  set P := eLpNorm (fun x => W x • w x) 2 (volume.restrict Ω)
  set Q := eLpNorm (fun x => W x • mol.shifted E w l x) 2 (volume.restrict Ω)
  have hw := h.hasH1Gradient.memLp.aestronglyMeasurable
  have hg := fun i => (h.hasH1Gradient.memLp_gradient i).aestronglyMeasurable
  -- The bound at a point.
  have h1 : ∀ x, ‖W x • cutoffSource φ w g x‖ ≤
      C * ‖(∑ i, fun x => ‖(ψ x * Real.exp (e.bracket t s x)) • g i x‖) x +
        ‖Ω.indicator W x • w x‖‖ := by
    intro x
    have hsum : 0 ≤ ∑ i, ‖(ψ x * Real.exp (e.bracket t s x)) • g i x‖ := by positivity
    rw [Finset.sum_apply, Real.norm_of_nonneg (by positivity)]
    by_cases hx : x ∈ Ω
    swap
    · rw [cutoffSource_eq_zero hφ (Or.inl hx), smul_zero, norm_zero]
      positivity
    have hW0 : 0 < W x := Real.exp_pos _
    rw [norm_smul, Real.norm_of_nonneg hW0.le, Set.indicator_of_mem hx]
    refine (mul_le_mul_of_nonneg_left hφ.norm_cutoffSource_le hW0.le).trans ?_
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (le_of_eq ?_)
    · have h2 : W x ≤ Real.exp (e.bracket t s x) := Real.exp_le_exp.2 (e.le_bracket ht hs x)
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C * |ψ x| * ‖g i x‖)
      linarith
    · rw [norm_smul, Real.norm_of_nonneg hW0.le]
      ring
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (ae_of_all _ h1) 2).trans ?_
  · have h2 : AEStronglyMeasurable (cutoffSource φ w g) volume := by
      have h3 : AEStronglyMeasurable (fun x => ∑ i, partialDeriv i φ x • g i x) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (contDiff_partialDeriv hφ.smooth i).continuous.aestronglyMeasurable.smul (hg i)
      exact h3.neg.sub ((continuous_const.mul
        (contDiff_laplacian hφ.smooth).continuous).aestronglyMeasurable.smul hw)
    exact hWc.aestronglyMeasurable.smul h2
  have h3 : eLpNorm (fun x => (∑ i, fun x => ‖(ψ x * Real.exp (e.bracket t s x)) • g i x‖) x +
      ‖Ω.indicator W x • w x‖) 2 volume ≤ (Fintype.card (Fin n × Fin 3) * C₁) * (P + Q) + P := by
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
        (b := ∑ _i : Fin n × Fin 3, C₁ * (P + Q)) ?_)
      · have h4 : Continuous fun x => ψ x * Real.exp (e.bracket t s x) :=
          hφ.smooth_root.continuous.mul (Real.continuous_exp.comp e.contDiff_bracket.continuous)
        rw [eLpNorm_norm (fun x => (ψ x * Real.exp (e.bracket t s x)) • g i x)
          (h4.aestronglyMeasurable.smul (hg i))]
        exact hC₁ w l g h i
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    · rw [eLpNorm_norm (fun x => Ω.indicator W x • w x)
          ((hWc.aestronglyMeasurable.indicator hΩ).smul hw),
        eLpNorm_indicator_smul hΩ]
  refine (mul_le_mul_right h3 _).trans ?_
  push_cast
  have h5 : (Fintype.card (Fin n × Fin 3) * C₁ : ℝ≥0∞) * (P + Q) + P ≤
      (Fintype.card (Fin n × Fin 3) * C₁ + 1) * (P + Q) := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl le_self_add
  exact (mul_le_mul_right h5 _).trans_eq (mul_assoc _ _ _).symm

/-- The source of a solution has the weight of the solution. -/
theorem IsH2Solution.exists_source_bound (h : IsH2Solution mol E w g) (hφ : IsCutoff Ω T C ψ φ)
    (hΩ : MeasurableSet Ω) (e : Division n m q) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hw : MemLp (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) • w x) 2
      (volume.restrict Ω)) :
    ∃ H : Config n → ℝ, MemLp H 2 volume ∧ ∀ x,
      Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) * ‖cutoffSource φ w g x‖ ≤ H x := by
  obtain ⟨C', hC'⟩ := hφ.exists_source_le hΩ mol E e ht hs
  have h1 : MemLp (fun x => Real.exp (t * ‖e.leaving x‖ + s * ‖e.staying x‖) •
      cutoffSource φ w g x) 2 volume := by
    refine lt_of_le_of_lt (hC' w _ g h) ?_
    simp only [shifted_eq_zero, smul_zero, eLpNorm_fun_zero, add_zero]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 hw.eLpNorm_ne_top)
  exact ⟨_, h1.norm, fun x => by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]⟩

end Source

end MolecularGround
