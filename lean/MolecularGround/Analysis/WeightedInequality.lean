module

public import MolecularGround.Analysis.WeightedEnergy

/-!
# The weighted identity without compact support, as an inequality

Let `v` be in `H²`, let `F` be a weight whose derivatives are bounded on a closed set that contains
the support of `v`, and let `u = e^F v` and `s = e^F (H_n - E) v` be in `L²`. The weighted identity
for `v` with cutoffs gives
`‖𝒜u‖² + ∫ F''[∇u, ∇ū] + ∫ (F''[∇F, ∇F] - ¼ Δ²F - ∇F · ∇W) |u|² ≤ ‖s‖²`
(`weighted_inequality_source`). For a solution the right side is zero (`weighted_inequality`).
The force `∇F · ∇W` has a part from the nuclei and a part from each pair of electrons.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

/-- A smooth weight with bounded derivatives. -/
structure IsTameWeight {n : ℕ} (F : Config n → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  gradient_le : ∀ x, ∑ i, partialDeriv i F x ^ 2 ≤ M
  hessian_le : ∀ i j x, |hessian F i j x| ≤ M
  bilaplacian_le : ∀ x, |Δ (Δ F) x| ≤ M

/-- A smooth weight whose derivatives are bounded on the set `s`. -/
structure IsTameOn {n : ℕ} (s : Set (Config n)) (F : Config n → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  gradient_le : ∀ x ∈ s, ∑ i, partialDeriv i F x ^ 2 ≤ M
  hessian_le : ∀ i j, ∀ x ∈ s, |hessian F i j x| ≤ M
  bilaplacian_le : ∀ x ∈ s, |Δ (Δ F) x| ≤ M

variable {n : ℕ}

/-- The form `F''[v, v̄]`. -/
def hessianForm (F : Config n → ℝ) (x : Config n) (v : Fin n × Fin 3 → ℂ) : ℝ :=
  ∑ i, ∑ j, hessian F i j x * ⟪v i, v j⟫_ℝ

/-- The function `F''[∇F, ∇F] - ¼ Δ²F`. -/
def weightPotential (F : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x - 1 / 4 * Δ (Δ F) x

/-- The part of `∇F · ∇W` from the attraction by the nuclei. -/
def nuclearForce (mol : Molecule) (F : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ j, ∑ a, mol.charge a * ((‖pos x j - mol.position a‖ ^ 3)⁻¹ *
    ⟪pos x j - mol.position a, pos (∇ F x) j⟫_ℝ)

/-- The part of `-∇F · ∇W` from the repulsion of the electrons `j` and `k`. -/
def pairForce (F : Config n → ℝ) (j k : Fin n) (x : Config n) : ℝ :=
  (‖pos x j - pos x k‖ ^ 3)⁻¹ * ⟪pos x j - pos x k, pos (∇ F x) j - pos (∇ F x) k⟫_ℝ

/-- The force of the Coulomb energy along the gradient of the weight. -/
lemma ae_fderiv_coulombEnergy (mol : Molecule) (F : Config n → ℝ) :
    ∀ᵐ x, fderiv ℝ mol.coulombEnergy x (∇ F x) =
      nuclearForce mol F x - ∑ j, ∑ k, if j < k then pairForce F j k x else 0 := by
  have h1 : ∀ᵐ x : Config n, ∀ j a, posL j x - mol.position a ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => (isRelative_posL j).ae_ne _
  have h2 : ∀ᵐ x : Config n, ∀ j k : Fin n, j < k → (posL j - posL k) x - 0 ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k => by
      by_cases hjk : j < k
      · filter_upwards [(isRelative_sub hjk.ne).ae_ne 0] with x hx _ using hx
      · exact ae_of_all _ fun x h => absurd h hjk
  filter_upwards [h1, h2] with x hx1 hx2
  have d1 : ∀ j, HasFDerivAt (fun x : Config n => mol.potential (pos x j))
      (∑ a, mol.charge a • ((-(‖posL j x - mol.position a‖ ^ 3)⁻¹) •
        (innerSL ℝ (posL j x - mol.position a)).comp (posL j))) x := by
    intro j
    simp only [Molecule.potential, dist_eq_norm, div_eq_mul_inv]
    exact HasFDerivAt.fun_sum fun a _ => (hasFDerivAt_norm_inv (hx1 j a)).const_mul _
  have d2 : ∀ j k : Fin n, HasFDerivAt
      (fun x : Config n => if j < k then 1 / dist (pos x j) (pos x k) else 0)
      (if j < k then ((-(‖(posL j - posL k) x - 0‖ ^ 3)⁻¹) •
        (innerSL ℝ ((posL j - posL k) x - 0)).comp (posL j - posL k)) else 0) x := by
    intro j k
    by_cases hjk : j < k
    · simpa [hjk, dist_eq_norm] using hasFDerivAt_norm_inv (hx2 j k hjk)
    · simpa [hjk] using hasFDerivAt_const (0 : ℝ) x
  have d3 : HasFDerivAt (mol.coulombEnergy (n := n)) _ x :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => d1 j).neg.add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => HasFDerivAt.fun_sum (u := Finset.univ)
        fun k _ => d2 j k)
  rw [d3.fderiv, add_apply, neg_apply, sub_eq_add_neg, nuclearForce]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    posL_apply, smul_eq_mul, sub_zero, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · simp only [hjk, ite_true, pairForce, smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, sub_apply, posL_apply, smul_eq_mul, neg_mul]
    · simp [hjk]

section Bounds

variable {F : Config n → ℝ} {M : ℝ} {s : Set (Config n)}

lemma IsTameWeight.isTameOn (hF : IsTameWeight F M) (s : Set (Config n)) : IsTameOn s F M :=
  ⟨hF.smooth, fun x _ => hF.gradient_le x, fun i j x _ => hF.hessian_le i j x,
    fun x _ => hF.bilaplacian_le x⟩

lemma continuous_gradient (hF : ContDiff ℝ ∞ F) : Continuous (∇ F) := by
  have h : ∇ F = fun x => WithLp.toLp 2 fun i => partialDeriv i F x := by
    ext x i
    exact gradient_apply F x i
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (contDiff_partialDeriv hF i).continuous)

lemma norm_pos_le (x : Config n) (j : Fin n) : ‖pos x j‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ∑ a, ‖x (j, a)‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ j))

namespace IsTameOn

lemma nonneg (hF : IsTameOn s F M) {x : Config n} (hx : x ∈ s) : 0 ≤ M :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hF.gradient_le x hx)

lemma abs_partialDeriv_le (hF : IsTameOn s F M) (i : Fin n × Fin 3) {x : Config n}
    (hx : x ∈ s) : |partialDeriv i F x| ≤ √M :=
  Real.abs_le_sqrt ((Finset.single_le_sum (f := fun i => partialDeriv i F x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hF.gradient_le x hx))

lemma norm_gradient_le (hF : IsTameOn s F M) {x : Config n} (hx : x ∈ s) : ‖∇ F x‖ ≤ √M := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa only [gradient_apply, Real.norm_eq_abs, sq_abs] using hF.gradient_le x hx

lemma abs_laplacian_le (hF : IsTameOn s F M) {x : Config n} (hx : x ∈ s) :
    |Δ F x| ≤ ∑ _i : Fin n × Fin 3, M := by
  rw [laplacian_eq_sum_partialDeriv hF.smooth]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hF.hessian_le i i x hx)

/-- `F''[∇F, ∇F] - ¼ Δ²F` is bounded. -/
lemma abs_weightPotential_le (hF : IsTameOn s F M) : ∃ K, ∀ x ∈ s, |weightPotential F x| ≤ K := by
  refine ⟨∑ _i : Fin n × Fin 3, ∑ _j : Fin n × Fin 3, M * √M * √M + 1 / 4 * M, fun x hx => ?_⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul, abs_mul]
    have := hF.nonneg hx
    exact mul_le_mul (mul_le_mul (hF.hessian_le i j x hx) (hF.abs_partialDeriv_le i hx)
      (abs_nonneg _) this) (hF.abs_partialDeriv_le j hx) (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (hF.bilaplacian_le x hx) (by norm_num)

lemma abs_hessianForm_le (hF : IsTameOn s F M) {x : Config n} (hx : x ∈ s)
    (v : Fin n × Fin 3 → ℂ) : |hessianForm F x v| ≤ M * (∑ i, ‖v i‖) ^ 2 := by
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hF.hessian_le i j x hx) (abs_real_inner_le_norm _ _) (abs_nonneg _)
    (hF.nonneg hx)

lemma continuous_weightPotential (hF : IsTameOn s F M) : Continuous (weightPotential F) := by
  have h1 := fun i => contDiff_partialDeriv hF.smooth i
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((contDiff_partialDeriv (h1 j) i).continuous.mul (h1 i).continuous).mul
      (h1 j).continuous).sub
    (continuous_const.mul (contDiff_laplacian (contDiff_laplacian hF.smooth)).continuous)

end IsTameOn

/-- A force of inverse square type is integrable against `|u|²` for `u` in `H¹`. -/
lemma HasH1Gradient.integrable_force {u : Config n → ℂ} {du : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u du) {ℓ : Config n →L[ℝ] R3} {σ : Fin 3 → Fin n × Fin 3}
    (hσ : IsRelative ℓ σ) (c : R3) {V : Config n → R3} (hV : Continuous V) {B : ℝ}
    (hB : ∀ x, u x ≠ 0 → ‖V x‖ ≤ B) :
    Integrable fun x => (‖ℓ x - c‖ ^ 3)⁻¹ * ⟪ℓ x - c, V x⟫_ℝ * ‖u x‖ ^ 2 := by
  have h1 := (h.hardy hσ c).1
  have h2 := ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1).const_mul B
  have hm : AEStronglyMeasurable (fun x => (‖ℓ x - c‖ ^ 3)⁻¹ * ⟪ℓ x - c, V x⟫_ℝ) volume := by
    have hc : Continuous fun x => ℓ x - c := ℓ.continuous.sub continuous_const
    exact ((hc.norm.pow 3).measurable.inv.mul (hc.inner hV).measurable).aestronglyMeasurable
  refine h2.mono' (hm.mul (h.memLp.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x => ?_)
  by_cases hx : u x = 0
  · simp [hx]
  rw [norm_smul, norm_inv, norm_norm, mul_pow, ← mul_assoc, norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [norm_mul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne (‖ℓ x - c‖) 0 with h0 | h0
  · simp [h0]
  · calc _ ≤ (‖ℓ x - c‖ ^ 3)⁻¹ * (‖ℓ x - c‖ * B) := by
          refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)
      _ = _ := by field_simp

variable {mol : Molecule} {u : Config n → ℂ} {du : Fin n × Fin 3 → Config n → ℂ}

namespace IsTameOn

lemma integrable_nuclearForce (hF : IsTameOn s F M) (h : HasH1Gradient u du)
    (hu : ∀ x ∉ s, u x = 0) : Integrable fun x => nuclearForce mol F x * ‖u x‖ ^ 2 := by
  simp only [nuclearForce, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => ?_
  simpa only [mul_assoc, posL_apply] using (h.integrable_force (isRelative_posL j)
    (mol.position a) (V := fun x => pos (∇ F x) j)
    ((posL j).continuous.comp (continuous_gradient hF.smooth))
    fun x hx => (norm_pos_le _ j).trans
      (hF.norm_gradient_le (not_imp_comm.1 (hu x) hx))).const_mul (mol.charge a)

lemma integrable_pairForce (hF : IsTameOn s F M) (h : HasH1Gradient u du)
    (hu : ∀ x ∉ s, u x = 0) {j k : Fin n} (hjk : j ≠ k) :
    Integrable fun x => pairForce F j k x * ‖u x‖ ^ 2 := by
  have h1 := h.integrable_force (isRelative_sub hjk) 0
    (V := fun x => pos (∇ F x) j - pos (∇ F x) k) (B := √M + √M)
    (((posL j).continuous.comp (continuous_gradient hF.smooth)).sub
      ((posL k).continuous.comp (continuous_gradient hF.smooth)))
    fun x hx => (norm_sub_le _ _).trans (add_le_add
      ((norm_pos_le _ j).trans (hF.norm_gradient_le (not_imp_comm.1 (hu x) hx)))
      ((norm_pos_le _ k).trans (hF.norm_gradient_le (not_imp_comm.1 (hu x) hx))))
  simpa only [pairForce, sub_zero, sub_apply, posL_apply] using h1

lemma integrable_fderiv (hF : IsTameOn s F M) (h : HasH1Gradient u du)
    (hu : ∀ x ∉ s, u x = 0) :
    Integrable fun x => fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖u x‖ ^ 2 := by
  have h1 : Integrable fun x => nuclearForce mol F x * ‖u x‖ ^ 2 -
      ∑ j, ∑ k, if j < k then pairForce F j k x * ‖u x‖ ^ 2 else 0 := by
    refine (hF.integrable_nuclearForce h hu).sub (integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => ?_)
    by_cases hjk : j < k
    · simpa [hjk] using hF.integrable_pairForce h hu hjk.ne
    · simp [hjk]
  refine h1.congr ?_
  filter_upwards [ae_fderiv_coulombEnergy mol F] with x hx
  simp only [hx, sub_mul, Finset.sum_mul, ite_mul, zero_mul]

lemma integrable_hessianForm (hF : IsTameOn s F M) (hu : ∀ i, MemLp (du i) 2 volume)
    (hs : ∀ᵐ x, x ∉ s → ∀ i, du i x = 0) :
    Integrable fun x => hessianForm F x fun i => du i x := by
  have h1 : MemLp (fun x => ∑ i, ‖du i x‖) 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => (hu i).norm
  refine (h1.integrable_sq.const_mul M).mono' ?_ ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
      fun j _ => (contDiff_partialDeriv (contDiff_partialDeriv hF.smooth j)
        i).continuous.aestronglyMeasurable.mul
        (integrable_inner_of_memLp (hu i) (hu j)).aestronglyMeasurable
  · filter_upwards [hs] with x hx
    by_cases hxs : x ∈ s
    · exact hF.abs_hessianForm_le hxs _
    · simp [hessianForm, hx hxs]

lemma integrable_weightPotential (hF : IsTameOn s F M) (hu : MemLp u 2 volume)
    (hs : ∀ x ∉ s, u x = 0) : Integrable fun x => weightPotential F x * ‖u x‖ ^ 2 := by
  obtain ⟨K, hK⟩ := hF.abs_weightPotential_le
  refine (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu).const_mul K).mono'
    (hF.continuous_weightPotential.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.norm.pow 2)) (ae_of_all _ fun x => ?_)
  by_cases hxs : x ∈ s
  · rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hK x hxs) (sq_nonneg _)
  · simp [hs x hxs]

end IsTameOn

/-! For a weight that is bounded everywhere the function `u` need not vanish anywhere. -/

namespace IsTameWeight

lemma nonneg (hF : IsTameWeight F M) : 0 ≤ M :=
  (hF.isTameOn Set.univ).nonneg (Set.mem_univ 0)

lemma integrable_nuclearForce (hF : IsTameWeight F M) (h : HasH1Gradient u du) :
    Integrable fun x => nuclearForce mol F x * ‖u x‖ ^ 2 :=
  (hF.isTameOn Set.univ).integrable_nuclearForce h (by simp)

lemma integrable_pairForce (hF : IsTameWeight F M) (h : HasH1Gradient u du) {j k : Fin n}
    (hjk : j ≠ k) : Integrable fun x => pairForce F j k x * ‖u x‖ ^ 2 :=
  (hF.isTameOn Set.univ).integrable_pairForce h (by simp) hjk

lemma integrable_hessianForm (hF : IsTameWeight F M) (hu : ∀ i, MemLp (du i) 2 volume) :
    Integrable fun x => hessianForm F x fun i => du i x :=
  (hF.isTameOn Set.univ).integrable_hessianForm hu (by simp)

lemma integrable_weightPotential (hF : IsTameWeight F M) (hu : MemLp u 2 volume) :
    Integrable fun x => weightPotential F x * ‖u x‖ ^ 2 :=
  (hF.isTameOn Set.univ).integrable_weightPotential hu (by simp)

end IsTameWeight

end Bounds

section Source

variable {F : Config n → ℝ} {M : ℝ} {mol : Molecule} {E : ℝ} {s : Set (Config n)}
  {v lv : Config n → ℂ} {dv : Fin n × Fin 3 → Config n → ℂ}

/-- The integrand of the weighted identity without the square of the drift. -/
def weightedDensity (mol : Molecule) (F : Config n → ℝ) (w : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) (x : Config n) : ℝ :=
  hessianForm F x (fun i => weightedGradient F w g i x) +
    (weightPotential F x * ‖Real.exp (F x) • w x‖ ^ 2 -
      fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • w x‖ ^ 2)

/-- The gradient of `e^F v` vanishes almost everywhere outside a closed set that contains the
support of `v`. -/
lemma ae_weightedGradient_eq_zero (F : Config n → ℝ) (h : HasH1Gradient v dv) (hs : IsClosed s)
    (hv : ∀ x ∉ s, v x = 0) : ∀ᵐ x, x ∉ s → ∀ i, weightedGradient F v dv i x = 0 := by
  filter_upwards [ae_all_iff.2 fun i => ae_eq_zero_of_weak_partialDeriv hs
    ((h.memLp_gradient i).locallyIntegrable (by norm_num)) (fun η hη => h.weak η hη i) hv]
    with x hx hxs i
  simp [weightedGradient, hx i hxs, hv x hxs]

lemma IsTameOn.integrable_weightedDensity (hF : IsTameOn s F M) (hv : ∀ x ∉ s, v x = 0)
    (hu : HasH1Gradient (fun x => Real.exp (F x) • v x) (weightedGradient F v dv))
    (hs : ∀ᵐ x, x ∉ s → ∀ i, weightedGradient F v dv i x = 0) :
    Integrable (weightedDensity mol F v dv) := by
  have h1 : ∀ x ∉ s, Real.exp (F x) • v x = 0 := fun x hx => by rw [hv x hx, smul_zero]
  exact (hF.integrable_hessianForm hu.memLp_gradient hs).add
    ((hF.integrable_weightPotential hu.memLp h1).sub (hF.integrable_fderiv hu h1))

lemma IsTameOn.memLp_weightedDrift (hF : IsTameOn s F M) (hv : ∀ x ∉ s, v x = 0)
    (hu : HasH1Gradient (fun x => Real.exp (F x) • v x) (weightedGradient F v dv))
    (hs : ∀ᵐ x, x ∉ s → ∀ i, weightedGradient F v dv i x = 0) :
    MemLp (weightedDrift F v dv) 2 volume := by
  have hF1 := fun i => contDiff_partialDeriv hF.smooth i
  have h1 : MemLp (fun x => ∑ i, √M * ‖weightedGradient F v dv i x‖ +
      1 / 2 * (∑ _i : Fin n × Fin 3, M) * ‖Real.exp (F x) • v x‖) 2 volume :=
    (memLp_finsetSum Finset.univ fun i _ => (hu.memLp_gradient i).norm.const_mul _).add
      (hu.memLp.norm.const_mul _)
  refine h1.mono' ?_ ?_
  · have h2 : AEStronglyMeasurable (fun x => ∑ i, partialDeriv i F x • weightedGradient F v dv i x +
        (1 / 2 * Δ F x) • Real.exp (F x) • v x) volume :=
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF1 i).continuous.aestronglyMeasurable.smul
        (hu.memLp_gradient i).aestronglyMeasurable).add
        ((continuous_const.mul (contDiff_laplacian hF.smooth).continuous).aestronglyMeasurable.smul
          hu.memLp.aestronglyMeasurable)
    exact h2.congr (ae_of_all _ fun x => by simp only [weightedDrift, smul_smul])
  · filter_upwards [hs] with x hx
    by_cases hxs : x ∈ s
    · rw [weightedDrift, mul_smul]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) ?_)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hF.abs_partialDeriv_le i hxs) (norm_nonneg _)
      · rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF.abs_laplacian_le hxs)
          (by norm_num)) (norm_nonneg _)
    · simp [weightedDrift, hx hxs, hv x hxs]

/-- The product `ζ v` with a test function `ζ` has a weighted gradient in `L²`. -/
lemma hasH1Gradient_test (h : HasH2Laplacian v dv lv) (hF : ContDiff ℝ ∞ F)
    (hu : HasH1Gradient (fun x => Real.exp (F x) • v x) (weightedGradient F v dv))
    {ζ : Config n → ℝ} (hζ : IsTest ζ) :
    HasH1Gradient (fun x => Real.exp (F x) • ζ x • v x) (weightedGradient F (fun x => ζ x • v x)
      fun i x => ζ x • dv i x + partialDeriv i ζ x • v x) := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · simpa only [smul_comm (Real.exp _)] using
      memLp_smul_of_compact hζ.smooth.continuous hζ.compact hu.memLp
  · refine ((memLp_smul_of_compact hζ.smooth.continuous hζ.compact (hu.memLp_gradient i)).add
      (memLp_smul_of_compact (hζ.partialDeriv i).smooth.continuous (hζ.partialDeriv i).compact
        hu.memLp)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [weightedGradient, Pi.add_apply]
    module
  · have h1 := (h.smul_test hζ).hasH1Gradient.weak_smul (Real.contDiff_exp.comp hF)
    refine fun η hη i => (h1 η hη i).trans ?_
    congr 2
    ext x
    have h2 := partialDeriv_exp (hF.differentiable (by simp) x) i
    simp only [weightedGradient, Function.comp_def, h2]
    module

/-- The weighted identity for `ζ v` with a test function `ζ`, after completing the square. The
source contains the commutator of `ζ` with the kinetic energy. -/
lemma weighted_inequality_test (hD : WeightedIdentity) (h : HasH2Laplacian v dv lv)
    (hs : IsClosed s) (hv : ∀ x ∉ s, v x = 0) (hF : IsTameOn s F M)
    (hu : HasH1Gradient (fun x => Real.exp (F x) • v x) (weightedGradient F v dv))
    {ζ : Config n → ℝ} (hζ : IsTest ζ) :
    (∫ x, ‖weightedDrift F (fun x => ζ x • v x)
        (fun i x => ζ x • dv i x + partialDeriv i ζ x • v x) x‖ ^ 2) +
      ∫ x, weightedDensity mol F (fun x => ζ x • v x)
        (fun i x => ζ x • dv i x + partialDeriv i ζ x • v x) x ≤
      ∫ x, ‖ζ x • Real.exp (F x) • mol.shifted E v lv x -
        (∑ i, partialDeriv i ζ x • Real.exp (F x) • dv i x +
          (1 / 2 : ℝ) • Δ ζ x • Real.exp (F x) • v x)‖ ^ 2 := by
  set w : Config n → ℂ := fun x => ζ x • v x with hw
  set dw : Fin n × Fin 3 → Config n → ℂ := fun i x => ζ x • dv i x + partialDeriv i ζ x • v x
    with hdw
  have h2 := h.smul_test hζ
  have hc : HasCompactSupport w := hζ.compact.smul_right
  have hw0 : ∀ x ∉ s, w x = 0 := fun x hx => by simp only [hw, hv x hx, smul_zero]
  have hwH : HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w dw) :=
    hasH1Gradient_test h hF.smooth hu hζ
  have hws := ae_weightedGradient_eq_zero F h2.hasH1Gradient hs hw0
  -- The identity.
  obtain ⟨-, h4⟩ := hD mol n E F w _ dw hF.smooth h2 hc
  set p : Config n → ℂ := fun x => ζ x • Real.exp (F x) • mol.shifted E v lv x -
    (∑ i, partialDeriv i ζ x • Real.exp (F x) • dv i x +
      (1 / 2 : ℝ) • Δ ζ x • Real.exp (F x) • v x) with hp'
  set a := weightedDrift F w dw with ha
  have hpe : ∀ x, Real.exp (F x) • mol.shifted E w (fun x => ζ x • lv x +
      (2 : ℝ) • ∑ i, partialDeriv i ζ x • dv i x + Δ ζ x • v x) x = p x := by
    intro x
    have h5 : ∑ i, partialDeriv i ζ x • Real.exp (F x) • dv i x =
        Real.exp (F x) • ∑ i, partialDeriv i ζ x • dv i x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    simp only [hp', hw, Molecule.shifted, h5]
    module
  have he : Continuous fun x => Real.exp (F x) := Real.continuous_exp.comp hF.smooth.continuous
  have cut : ∀ {b : Config n → ℝ} {f : Config n → ℂ}, IsTest b → MemLp f 2 volume →
      MemLp (fun x => b x • Real.exp (F x) • f x) 2 volume := fun hb hf => by
    simpa only [smul_smul, Pi.mul_apply] using
      memLp_smul_of_compact (hb.smooth.continuous.mul he) hb.compact.mul_right hf
  have hpL : MemLp p 2 volume := (cut hζ h.memLp_shifted).sub
    ((memLp_finsetSum Finset.univ fun i _ =>
      cut (hζ.partialDeriv i) (h.hasH1Gradient.memLp_gradient i)).add
      ((cut hζ.laplacian h.hasH1Gradient.memLp).const_smul (1 / 2 : ℝ)))
  have haL : MemLp a 2 volume := hF.memLp_weightedDrift hw0 hwH hws
  have sq : ∀ {v : Config n → ℂ}, MemLp v 2 volume → Integrable fun x => ‖v x‖ ^ 2 := fun hv =>
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  -- Completing the square.
  have h5 : 2 * (∫ x, ⟪p x, a x⟫_ℝ) ≤ (∫ x, ‖p x‖ ^ 2) + ∫ x, ‖a x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_add (sq hpL) (sq haL)]
    refine integral_mono ((integrable_inner_of_memLp hpL haL).const_mul 2)
      ((sq hpL).add (sq haL)) fun x => ?_
    nlinarith [real_inner_le_norm (p x) (a x), sq_nonneg (‖p x‖ - ‖a x‖)]
  -- The left side of the identity.
  have h1 : ∀ x ∉ s, Real.exp (F x) • w x = 0 := fun x hx => by rw [hw0 x hx, smul_zero]
  have h7 : ∫ x, weightedDensity mol F w dw x =
      (∫ x, hessianForm F x fun i => weightedGradient F w dw i x) +
        ((∫ x, weightPotential F x * ‖Real.exp (F x) • w x‖ ^ 2) -
          ∫ x, fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • w x‖ ^ 2) := by
    have i3 := hF.integrable_hessianForm hwH.memLp_gradient hws
    have i4 := hF.integrable_weightPotential hwH.memLp h1
    have i5 := hF.integrable_fderiv (mol := mol) hwH h1
    have i6 : Integrable fun x => weightPotential F x * ‖Real.exp (F x) • w x‖ ^ 2 -
        fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • w x‖ ^ 2 := i4.sub i5
    rw [← integral_sub i4 i5, ← integral_add i3 i6]
    rfl
  simp only [re_inner_eq, hpe] at h4
  have h8 : ∫ x, (∑ i, ∑ j, hessian F i j x *
      ⟪weightedGradient F w dw i x, weightedGradient F w dw j x⟫_ℝ) =
      ∫ x, hessianForm F x fun i => weightedGradient F w dw i x := rfl
  have h9 : ∫ x, (∑ i, ∑ j, hessian F i j x * partialDeriv i F x * partialDeriv j F x -
      1 / 4 * Δ (Δ F) x) * ‖Real.exp (F x) • w x‖ ^ 2 =
      ∫ x, weightPotential F x * ‖Real.exp (F x) • w x‖ ^ 2 := rfl
  rw [h8, h9] at h4
  rw [h7]
  linarith

/-- Dominated convergence for the integral of the square. -/
lemma tendsto_integral_norm_sq {a : ℕ → Config n → ℂ} {a₀ : Config n → ℂ} {b : Config n → ℝ}
    (ha : ∀ k, AEStronglyMeasurable (a k) volume) (hb : MemLp b 2 volume)
    (h : ∀ k, ∀ᵐ x, ‖a k x‖ ≤ b x) (hlim : ∀ᵐ x, Tendsto (fun k => a k x) atTop (𝓝 (a₀ x))) :
    Tendsto (fun k => ∫ x, ‖a k x‖ ^ 2) atTop (𝓝 (∫ x, ‖a₀ x‖ ^ 2)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun k => (ha k).norm.pow 2)
    hb.integrable_sq (fun k => ?_) (hlim.mono fun x hx => hx.norm.pow 2)
  filter_upwards [h k] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

/-- **Weighted inequality.** Let `v` be in `H²` and zero outside the closed set `s`, let the
derivatives of `F` be bounded on `s`, and let `u = e^F v` and `p = e^F (H_n - E) v` be in `L²`. Then
`‖𝒜u‖² + ∫ F''[∇u, ∇ū] + ∫ (F''[∇F, ∇F] - ¼ Δ²F - ∇F · ∇W) |u|² ≤ ‖p‖²`. -/
theorem weighted_inequality_source (hD : WeightedIdentity) (h : HasH2Laplacian v dv lv)
    (hs : IsClosed s) (hv : ∀ x ∉ s, v x = 0) (hF : IsTameOn s F M)
    (hu : MemLp (fun x => Real.exp (F x) • v x) 2 volume)
    (hp : MemLp (fun x => Real.exp (F x) • mol.shifted E v lv x) 2 volume) :
    HasH1Gradient (fun x => Real.exp (F x) • v x) (weightedGradient F v dv) ∧
      (∫ x, ‖weightedDrift F v dv x‖ ^ 2) + ∫ x, weightedDensity mol F v dv x ≤
        ∫ x, ‖Real.exp (F x) • mol.shifted E v lv x‖ ^ 2 := by
  obtain ⟨C₀, -, h0⟩ := exists_weighted_energy mol n E M
  have hvs : ∀ x, v x ≠ 0 → x ∈ s := fun x hx => not_imp_comm.1 (hv x) hx
  have hu1 := (h0 v lv dv h F hF.smooth (fun x hx => hF.gradient_le x (hvs x hx)) hu hp).1
  refine ⟨hu1, ?_⟩
  have hz := ae_weightedGradient_eq_zero F h.hasH1Gradient hs hv
  obtain ⟨χ, C, hC, hχ, hχ1, hχt, hχd, hχl⟩ := exists_cutoff (Fin n × Fin 3)
  have hCk : ∀ k : ℕ, C / (k + 1) ≤ C := fun k =>
    div_le_self hC (by linarith [k.cast_nonneg (α := ℝ)])
  have hd : ∀ k i x, |partialDeriv i (χ k) x| ≤ C := fun k i x => (hχd k i x).trans (hCk k)
  have h1 := fun k => weighted_inequality_test (mol := mol) (E := E) hD h hs hv hF hu1 (hχ k)
  have hvk : ∀ k, ∀ x ∉ s, χ k x • v x = 0 := fun k x hx => by rw [hv x hx, smul_zero]
  have hk := fun k => hasH1Gradient_test h hF.smooth hu1 (hχ k)
  have hzk := fun k =>
    ae_weightedGradient_eq_zero F (h.smul_test (hχ k)).hasH1Gradient hs (hvk k)
  -- The limits of the cutoffs.
  have ht : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have t0 : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1) := fun x =>
    tendsto_const_nhds.congr' ((hχt x).mono fun k hk => hk.symm)
  have t1 : ∀ i x, Tendsto (fun k => partialDeriv i (χ k) x) atTop (𝓝 0) := fun i x =>
    squeeze_zero_norm (fun k => hχd k i x) ht
  have t2 : ∀ x, Tendsto (fun k => Δ (χ k) x) atTop (𝓝 0) := fun x =>
    squeeze_zero_norm (fun k => hχl k x) ht
  have t3 : ∀ x (c : ℂ), Tendsto (fun k => χ k x • c) atTop (𝓝 c) := fun x c => by
    simpa using (t0 x).smul_const c
  -- The gradient and the values with a cutoff.
  have e1 : ∀ k i x, weightedGradient F (fun x => χ k x • v x)
      (fun i x => χ k x • dv i x + partialDeriv i (χ k) x • v x) i x =
      χ k x • weightedGradient F v dv i x + partialDeriv i (χ k) x • Real.exp (F x) • v x := by
    intro k i x
    simp only [weightedGradient]
    module
  have e2 : ∀ k x, ‖Real.exp (F x) • χ k x • v x‖ ^ 2 =
      χ k x ^ 2 * ‖Real.exp (F x) • v x‖ ^ 2 := by
    intro k x
    rw [smul_comm, norm_smul (χ k x), mul_pow, Real.norm_eq_abs, sq_abs]
  have e3 : ∀ k x, weightedDrift F (fun x => χ k x • v x)
      (fun i x => χ k x • dv i x + partialDeriv i (χ k) x • v x) x =
      χ k x • weightedDrift F v dv x +
        ∑ i, partialDeriv i (χ k) x • partialDeriv i F x • Real.exp (F x) • v x := by
    intro k x
    simp only [weightedDrift, e1, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun i _ => smul_comm (partialDeriv i F x) (χ k x) _,
      Finset.sum_congr rfl fun i _ => smul_comm (partialDeriv i F x) (partialDeriv i (χ k) x) _,
      smul_comm _ (χ k x) (v x)]
    abel
  have small : ∀ {a : ℝ} {c : ℂ}, |a| ≤ C → ‖a • c‖ ≤ C * ‖c‖ := fun ha => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have one : ∀ k x (c : ℂ), ‖χ k x • c‖ ≤ ‖c‖ := fun k x c => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 k x)
  have hFv : ∀ i x, ‖partialDeriv i F x • Real.exp (F x) • v x‖ ≤
      √M * ‖Real.exp (F x) • v x‖ := by
    intro i x
    by_cases hx : v x = 0
    · simp [hx]
    · rw [norm_smul (partialDeriv i F x), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hF.abs_partialDeriv_le i (hvs x hx)) (norm_nonneg _)
  -- The drift.
  have l1 := tendsto_integral_norm_sq
    (fun k => (hF.memLp_weightedDrift (hvk k) (hk k) (hzk k)).aestronglyMeasurable)
    ((hF.memLp_weightedDrift hv hu1 hz).norm.add (memLp_finsetSum Finset.univ
      fun _ : Fin n × Fin 3 => fun _ => (hu.norm.const_mul (√M)).const_mul C))
    (a₀ := weightedDrift F v dv) (fun k => ae_of_all _ fun x => by
      rw [e3]
      exact (norm_add_le _ _).trans (add_le_add (one k x _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => (small (hd k i x)).trans
          (mul_le_mul_of_nonneg_left (hFv i x) hC)))))
    (ae_of_all _ fun x => by
      simp only [e3]
      simpa using (t3 x (weightedDrift F v dv x)).add (tendsto_finsetSum Finset.univ
        fun i _ => (t1 i x).smul_const (partialDeriv i F x • Real.exp (F x) • v x)))
  -- The source.
  have hg : ∀ i, MemLp (fun x => Real.exp (F x) • dv i x) 2 volume := by
    intro i
    refine ((hu1.memLp_gradient i).norm.add (hu.norm.const_mul √M)).mono'
      ((Real.continuous_exp.comp hF.smooth.continuous).aestronglyMeasurable.smul
        (h.hasH1Gradient.memLp_gradient i).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have h2 : Real.exp (F x) • dv i x = weightedGradient F v dv i x -
        partialDeriv i F x • Real.exp (F x) • v x := by
      simp only [weightedGradient]
      module
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hFv i x))
  have hpk : ∀ k, AEStronglyMeasurable (fun x => χ k x • Real.exp (F x) • mol.shifted E v lv x -
      (∑ i, partialDeriv i (χ k) x • Real.exp (F x) • dv i x +
        (1 / 2 : ℝ) • Δ (χ k) x • Real.exp (F x) • v x)) volume := fun k =>
    ((hχ k).smooth.continuous.aestronglyMeasurable.smul hp.aestronglyMeasurable).sub
      ((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        ((hχ k).partialDeriv i).smooth.continuous.aestronglyMeasurable.smul
          (hg i).aestronglyMeasurable).add
        (((hχ k).laplacian.smooth.continuous.aestronglyMeasurable.smul
          hu.aestronglyMeasurable).const_smul (1 / 2 : ℝ)))
  have l2 := tendsto_integral_norm_sq hpk
    (hp.norm.add ((memLp_finsetSum Finset.univ fun i _ => (hg i).norm.const_mul C).add
      ((hu.norm.const_mul C).const_mul (1 / 2))))
    (a₀ := fun x => Real.exp (F x) • mol.shifted E v lv x) (fun k => ae_of_all _ fun x => by
      refine (norm_sub_le _ _).trans (add_le_add (one k x _) ((norm_add_le _ _).trans
        (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => small (hd k i x)))
          ?_)))
      rw [norm_smul (1 / 2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (small ((hχl k x).trans (hCk k))) (by norm_num))
    (ae_of_all _ fun x => by
      simpa using (t3 x (Real.exp (F x) • mol.shifted E v lv x)).sub
        ((tendsto_finsetSum Finset.univ fun i _ =>
          (t1 i x).smul_const (Real.exp (F x) • dv i x)).add
            (((t2 x).smul_const (Real.exp (F x) • v x)).const_smul (1 / 2 : ℝ))))
  -- The other terms.
  have l3 : Tendsto (fun k => ∫ x, weightedDensity mol F (fun x => χ k x • v x)
      (fun i x => χ k x • dv i x + partialDeriv i (χ k) x • v x) x) atTop
      (𝓝 (∫ x, weightedDensity mol F v dv x)) := by
    have hu0 : ∀ x ∉ s, Real.exp (F x) • v x = 0 := fun x hx => by rw [hv x hx, smul_zero]
    have hb : MemLp (fun x => ∑ i, (‖weightedGradient F v dv i x‖ +
        C * ‖Real.exp (F x) • v x‖)) 2 volume :=
      memLp_finsetSum Finset.univ fun i _ => (hu1.memLp_gradient i).norm.add
        (hu.norm.const_mul C)
    refine tendsto_integral_of_dominated_convergence
      (fun x => M * (∑ i, (‖weightedGradient F v dv i x‖ + C * ‖Real.exp (F x) • v x‖)) ^ 2 +
        (|weightPotential F x * ‖Real.exp (F x) • v x‖ ^ 2| +
          |fderiv ℝ mol.coulombEnergy x (∇ F x) * ‖Real.exp (F x) • v x‖ ^ 2|))
      (fun k => (hF.integrable_weightedDensity (hvk k) (hk k) (hzk k)).aestronglyMeasurable)
      ((hb.integrable_sq.const_mul M).add ((hF.integrable_weightPotential hu hu0).abs.add
        (hF.integrable_fderiv hu1 hu0).abs)) (fun k => ?_) (ae_of_all _ fun x => ?_)
    · filter_upwards [hz] with x hx
      by_cases hxs : x ∈ s
      · have b1 : ∀ c : ℝ, |c * (χ k x ^ 2 * ‖Real.exp (F x) • v x‖ ^ 2)| ≤
            |c * ‖Real.exp (F x) • v x‖ ^ 2| := by
          intro c
          rw [mul_left_comm, abs_mul, abs_of_nonneg (sq_nonneg (χ k x))]
          exact mul_le_of_le_one_left (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hχ1 k x))
        simp only [weightedDensity, e1, e2, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ((hF.abs_hessianForm_le hxs _).trans ?_)
          ((abs_sub _ _).trans (add_le_add (b1 _) (b1 _))))
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (Finset.sum_le_sum fun i _ => ?_) 2) (hF.nonneg hxs)
        exact (norm_add_le _ _).trans (add_le_add (one k x _) (small (hd k i x)))
      · simp only [weightedDensity, hessianForm, e1, hx hxs, hv x hxs]
        simp
    · have t4 : ∀ i, Tendsto (fun k => χ k x • weightedGradient F v dv i x +
          partialDeriv i (χ k) x • Real.exp (F x) • v x) atTop
          (𝓝 (weightedGradient F v dv i x)) := fun i => by
        simpa using (t3 x (weightedGradient F v dv i x)).add
          ((t1 i x).smul_const (Real.exp (F x) • v x))
      have t5 : ∀ c : ℝ, Tendsto (fun k => c * (χ k x ^ 2 * ‖Real.exp (F x) • v x‖ ^ 2)) atTop
          (𝓝 (c * ‖Real.exp (F x) • v x‖ ^ 2)) := fun c => by
        simpa using (((t0 x).pow 2).mul_const (‖Real.exp (F x) • v x‖ ^ 2)).const_mul c
      simp only [weightedDensity, hessianForm, e1, e2]
      exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((t4 i).inner (t4 j)).const_mul _).add ((t5 _).sub (t5 _))
  exact le_of_tendsto_of_tendsto' (l1.add l3) l2 h1

end Source

section Solution

variable {F : Config n → ℝ} {M : ℝ} {mol : Molecule} {E : ℝ} {w : Config n → ℂ}
  {g : Fin n × Fin 3 → Config n → ℂ}

lemma memLp_exp_smul_shifted (F : Config n → ℝ) :
    MemLp (fun x => Real.exp (F x) •
      mol.shifted E w (fun x => (2 * (mol.coulombEnergy x - E)) • w x) x) 2 volume := by
  simp only [shifted_eq_zero, smul_zero]
  exact MemLp.zero'

/-- The energy bound for a solution. -/
lemma exists_weighted_energy_solution (mol : Molecule) (n : ℕ) (E M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), IsH2Solution mol E w g →
    ∀ F : Config n → ℝ, ContDiff ℝ ∞ F → (∀ x, ∑ i, partialDeriv i F x ^ 2 ≤ M) →
      MemLp (fun x => Real.exp (F x) • w x) 2 volume →
      HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) ∧
        ∑ i, ∫ x, ‖weightedGradient F w g i x‖ ^ 2 ≤ C * ∫ x, ‖Real.exp (F x) • w x‖ ^ 2 := by
  obtain ⟨C, hC, h0⟩ := exists_weighted_energy mol n E M
  refine ⟨C, hC, fun w g h F hF hM hu => ?_⟩
  have h1 := h0 w _ g h F hF (fun x _ => hM x) hu (memLp_exp_smul_shifted F)
  simpa only [shifted_eq_zero, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, add_zero] using h1

/-- **Weighted inequality for a solution.** For a solution `w`, a weight `F` with bounded
derivatives and `u = e^F w` in `L²`,
`∫ F''[∇u, ∇ū] + ∫ (F''[∇F, ∇F] - ¼ Δ²F - ∇F · ∇W) |u|² ≤ 0`. -/
theorem weighted_inequality (hD : WeightedIdentity) (h : IsH2Solution mol E w g)
    (hF : IsTameWeight F M) (hu : MemLp (fun x => Real.exp (F x) • w x) 2 volume) :
    HasH1Gradient (fun x => Real.exp (F x) • w x) (weightedGradient F w g) ∧
      ∫ x, weightedDensity mol F w g x ≤ 0 := by
  obtain ⟨h1, h2⟩ := weighted_inequality_source hD h isClosed_univ (by simp)
    (hF.isTameOn Set.univ) hu (memLp_exp_smul_shifted F)
  refine ⟨h1, ?_⟩
  have h3 : 0 ≤ ∫ x, ‖weightedDrift F w g x‖ ^ 2 := by positivity
  simp only [shifted_eq_zero, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero] at h2
  linarith

end Solution

end MolecularGround
