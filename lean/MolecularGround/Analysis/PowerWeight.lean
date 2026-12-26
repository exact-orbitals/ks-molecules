module

public import MolecularGround.Analysis.WeightedInequality

/-!
# Powers of `1 + |xⱼ|²`

First and second derivatives of `(1 + |xⱼ|²)^p` for one electron `j`, and
`Δ(q^p) = p (4 p + 2) q^(p-1) - 4 p (p - 1) q^(p-2)` for `q = 1 + |xⱼ|²` (`laplacian_powerAt`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

/-! ## Weights whose derivatives are bounded -/

section Tame

variable {n : ℕ} {F G : Config n → ℝ}

lemma hessian_add (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i j : Fin n × Fin 3)
    (x : Config n) : hessian (fun x => F x + G x) i j x = hessian F i j x + hessian G i j x := by
  have h1 : partialDeriv j (fun x => F x + G x) =
      fun x => partialDeriv j F x + partialDeriv j G x := funext fun x =>
    partialDeriv_add (hF.differentiable (by simp) x) (hG.differentiable (by simp) x) j
  rw [hessian, h1, partialDeriv_add ((contDiff_partialDeriv hF j).differentiable (by simp) x)
    ((contDiff_partialDeriv hG j).differentiable (by simp) x)]
  rfl

lemma laplacian_add_fun (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    Δ (fun x => F x + G x) = fun x => Δ F x + Δ G x := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (hF.add hG), laplacian_eq_sum_partialDeriv hF,
    laplacian_eq_sum_partialDeriv hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hessian_add hF hG i i x

lemma partialDeriv_const_mul (hF : ContDiff ℝ ∞ F) (c : ℝ) (i : Fin n × Fin 3) (x : Config n) :
    partialDeriv i (fun x => c * F x) x = c * partialDeriv i F x := by
  rw [partialDeriv, fderiv_const_mul (hF.differentiable (by simp) x), smul_apply, smul_eq_mul,
    partialDeriv]

lemma hessian_const_mul (hF : ContDiff ℝ ∞ F) (c : ℝ) (i j : Fin n × Fin 3) (x : Config n) :
    hessian (fun x => c * F x) i j x = c * hessian F i j x := by
  have h1 : partialDeriv j (fun x => c * F x) = fun x => c * partialDeriv j F x :=
    funext fun x => partialDeriv_const_mul hF c j x
  rw [hessian, h1, partialDeriv_const_mul (contDiff_partialDeriv hF j)]
  rfl

lemma laplacian_const_mul_fun (hF : ContDiff ℝ ∞ F) (c : ℝ) :
    Δ (fun x => c * F x) = fun x => c * Δ F x := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (contDiff_const.mul hF), laplacian_eq_sum_partialDeriv hF,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hessian_const_mul hF c i i x

/-- The sum of two weights with bounded derivatives. -/
lemma IsTameWeight.add {M M' : ℝ} (hF : IsTameWeight F M) (hG : IsTameWeight G M') :
    IsTameWeight (fun x => F x + G x) (2 * (M + M')) := by
  have h0 := hF.nonneg
  have h0' := hG.nonneg
  refine ⟨hF.smooth.add hG.smooth, fun x => ?_, fun i j x => ?_, fun x => ?_⟩
  · calc _ ≤ ∑ i, 2 * (partialDeriv i F x ^ 2 + partialDeriv i G x ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [partialDeriv_add (hF.smooth.differentiable (by simp) x)
            (hG.smooth.differentiable (by simp) x)]
          nlinarith [sq_nonneg (partialDeriv i F x - partialDeriv i G x)]
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          linarith [hF.gradient_le x, hG.gradient_le x]
  · rw [hessian_add hF.smooth hG.smooth]
    refine (abs_add_le _ _).trans ?_
    linarith [hF.hessian_le i j x, hG.hessian_le i j x]
  · rw [laplacian_add_fun hF.smooth hG.smooth,
      laplacian_add_fun (contDiff_laplacian hF.smooth) (contDiff_laplacian hG.smooth)]
    refine (abs_add_le _ _).trans ?_
    linarith [hF.bilaplacian_le x, hG.bilaplacian_le x]

/-- A multiple of a weight with bounded derivatives. -/
lemma IsTameWeight.const_mul {M : ℝ} (hF : IsTameWeight F M) (c : ℝ) :
    IsTameWeight (fun x => c * F x) ((c ^ 2 + |c|) * M) := by
  have h0 := hF.nonneg
  have h1 : c ^ 2 * M ≤ (c ^ 2 + |c|) * M := by nlinarith [mul_nonneg (abs_nonneg c) h0]
  have h2 : |c| * M ≤ (c ^ 2 + |c|) * M := by nlinarith [mul_nonneg (sq_nonneg c) h0]
  refine ⟨contDiff_const.mul hF.smooth, fun x => ?_, fun i j x => ?_, fun x => ?_⟩
  · simp only [partialDeriv_const_mul hF.smooth, mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hF.gradient_le x) (sq_nonneg c)).trans h1
  · rw [hessian_const_mul hF.smooth, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hF.hessian_le i j x) (abs_nonneg c)).trans h2
  · rw [laplacian_const_mul_fun hF.smooth, laplacian_const_mul_fun (contDiff_laplacian hF.smooth),
      abs_mul]
    exact (mul_le_mul_of_nonneg_left (hF.bilaplacian_le x) (abs_nonneg c)).trans h2

end Tame

/-! ## Powers -/

variable {n : ℕ} (j : Fin n)

/-- The coordinates of electron `j`, and zero for the other electrons. -/
def coordAt (p : Fin n × Fin 3) (x : Config n) : ℝ := if p.1 = j then x p else 0

/-- `(1 + |xⱼ|²)^p`. -/
def powerAt (p : ℝ) (x : Config n) : ℝ := (1 + ‖pos x j‖ ^ 2) ^ p

lemma norm_pos_sq (x : Config n) : ‖pos x j‖ ^ 2 = ∑ p, coordAt j p x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp [coordAt, pos]

lemma one_le_base (x : Config n) : 1 ≤ 1 + ‖pos x j‖ ^ 2 := by
  linarith [sq_nonneg ‖pos x j‖]

lemma powerAt_pos (p : ℝ) (x : Config n) : 0 < powerAt j p x :=
  Real.rpow_pos_of_pos (by linarith [one_le_base j x]) p

lemma powerAt_mul (p q : ℝ) (x : Config n) :
    powerAt j p x * powerAt j q x = powerAt j (p + q) x :=
  (Real.rpow_add (by linarith [one_le_base j x]) p q).symm

lemma powerAt_le {p q : ℝ} (h : p ≤ q) (x : Config n) : powerAt j p x ≤ powerAt j q x :=
  Real.rpow_le_rpow_of_exponent_le (one_le_base j x) h

lemma powerAt_one (x : Config n) : powerAt j 1 x = 1 + ‖pos x j‖ ^ 2 := Real.rpow_one _

lemma powerAt_zero (x : Config n) : powerAt j 0 x = 1 := Real.rpow_zero _

lemma contDiff_coordAt (p : Fin n × Fin 3) : ContDiff ℝ ∞ (coordAt j p) := by
  unfold coordAt
  split_ifs
  · exact contDiff_euclidean.1 contDiff_id p
  · exact contDiff_const

lemma partialDeriv_coordAt (p q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (coordAt j p) x = if p = q ∧ p.1 = j then 1 else 0 := by
  by_cases h : p.1 = j
  · have h1 : coordAt j p = fun x : Config n => EuclideanSpace.proj (𝕜 := ℝ) p x := by
      ext x
      simp [coordAt, h]
    rw [h1, partialDeriv, ContinuousLinearMap.fderiv]
    simp [h]
  · have h1 : coordAt j p = fun _ : Config n => (0 : ℝ) := by
      ext x
      simp [coordAt, h]
    rw [h1, partialDeriv]
    simp [h]

lemma contDiff_powerAt (p : ℝ) : ContDiff ℝ ∞ (powerAt j p : Config n → ℝ) :=
  (contDiff_const.add ((posL j).contDiff.norm_sq ℝ)).rpow_const_of_ne fun x =>
    (by linarith [one_le_base j x] : (0 : ℝ) < 1 + ‖pos x j‖ ^ 2).ne'

lemma partialDeriv_powerAt (p : ℝ) (i : Fin n × Fin 3) (x : Config n) :
    partialDeriv i (powerAt j p) x = 2 * p * (coordAt j i x * powerAt j (p - 1) x) := by
  have h1 : HasFDerivAt (fun x : Config n => 1 + ∑ q, coordAt j q x ^ 2)
      (∑ q, (2 * coordAt j q x) • fderiv ℝ (coordAt j q) x) x := by
    have h2 : ∀ q, HasFDerivAt (fun x : Config n => coordAt j q x ^ 2)
        ((2 * coordAt j q x) • fderiv ℝ (coordAt j q) x) x := fun q => by
      have h3 : HasFDerivAt (coordAt j q) (fderiv ℝ (coordAt j q) x) x :=
        ((contDiff_coordAt j q).differentiable (by simp) x).hasFDerivAt
      simpa using h3.pow 2
    have h4 := HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ) fun q _ => h2 q
    exact h4.const_add 1
  have h3 := h1.rpow_const (p := p)
    (Or.inl (by rw [← norm_pos_sq]; linarith [one_le_base j x] : (0 : ℝ) < _).ne')
  simp only [← norm_pos_sq] at h3
  change HasFDerivAt (powerAt j p) _ x at h3
  rw [partialDeriv, h3.fderiv]
  have h5 : ∀ q, fderiv ℝ (coordAt j q) x (EuclideanSpace.single i 1) =
      if q = i ∧ q.1 = j then 1 else 0 := fun q => partialDeriv_coordAt j q i x
  simp only [smul_apply, sum_apply, h5, smul_eq_mul]
  have h6 : ∑ q, 2 * coordAt j q x * (if q = i ∧ q.1 = j then 1 else 0) = 2 * coordAt j i x := by
    rw [Finset.sum_eq_single i (fun q _ hq => by simp [hq]) (by simp)]
    by_cases h : i.1 = j <;> simp [h, coordAt]
  rw [h6, powerAt]
  ring

lemma hessian_powerAt (p : ℝ) (i k : Fin n × Fin 3) (x : Config n) :
    hessian (powerAt j p) i k x =
      2 * p * ((if k = i ∧ k.1 = j then 1 else 0) * powerAt j (p - 1) x +
        2 * (p - 1) * (coordAt j i x * coordAt j k x * powerAt j (p - 2) x)) := by
  have h1 : partialDeriv k (powerAt j p) =
      fun x : Config n => 2 * p * (coordAt j k x * powerAt j (p - 1) x) :=
    funext fun x => partialDeriv_powerAt j p k x
  have h2 := (contDiff_coordAt j k).mul (contDiff_powerAt j (p - 1))
  rw [hessian, h1, partialDeriv_const_mul h2,
    partialDeriv_mul ((contDiff_coordAt j k).differentiable (by simp) x)
      ((contDiff_powerAt j (p - 1)).differentiable (by simp) x), partialDeriv_powerAt,
    partialDeriv_coordAt, show p - 1 - 1 = p - 2 by ring]
  ring

/-- `Δ(q^p) = p (4 p + 2) q^(p-1) - 4 p (p - 1) q^(p-2)` for `q = 1 + |xⱼ|²`. -/
lemma laplacian_powerAt (p : ℝ) : Δ (powerAt j p : Config n → ℝ) = fun x =>
    p * (4 * p + 2) * powerAt j (p - 1) x + -(4 * p * (p - 1)) * powerAt j (p - 2) x := by
  ext x
  rw [laplacian_eq_sum_partialDeriv (contDiff_powerAt j p)]
  have h1 : ∀ i, partialDeriv i (partialDeriv i (powerAt j p)) x =
      2 * p * powerAt j (p - 1) x * (if i.1 = j then 1 else 0) +
        4 * p * (p - 1) * powerAt j (p - 2) x * coordAt j i x ^ 2 := by
    intro i
    have h2 := hessian_powerAt j p i i x
    simp only [true_and] at h2
    rw [hessian] at h2
    rw [h2]
    ring
  have h3 : ∑ i : Fin n × Fin 3, (if i.1 = j then (1 : ℝ) else 0) = 3 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
  have h4 : ‖pos x j‖ ^ 2 * powerAt j (p - 2) x = powerAt j (p - 1) x - powerAt j (p - 2) x := by
    have h5 := powerAt_mul j 1 (p - 2) x
    rw [powerAt_one, show 1 + (p - 2) = p - 1 by ring] at h5
    linarith
  simp only [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, ← norm_pos_sq]
  linear_combination 4 * p * (p - 1) * h4

lemma abs_coordAt_le (i : Fin n × Fin 3) (x : Config n) :
    |coordAt j i x| ≤ powerAt j (1 / 2) x := by
  rw [powerAt, ← Real.sqrt_eq_rpow]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun p => coordAt j p x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [← norm_pos_sq] at this
  linarith

/-- The bilaplacian of `q^p` is at most a multiple of `q^(p-2)`. -/
lemma abs_bilaplacian_powerAt_le (p : ℝ) : ∃ C, ∀ x : Config n,
    |Δ (Δ (powerAt j p : Config n → ℝ)) x| ≤ C * powerAt j (p - 2) x := by
  have h1 : ∀ q r : ℝ, r ≤ q → ∀ c x, |c * powerAt j r x| ≤ |c| * powerAt j q (x : Config n) :=
    fun q r h c x => by
      rw [abs_mul, abs_of_pos (powerAt_pos j r x)]
      exact mul_le_mul_of_nonneg_left (powerAt_le j h x) (abs_nonneg c)
  have hs := fun q => contDiff_powerAt (n := n) j q
  refine ⟨?_, fun x => ?_⟩
  rotate_left
  · rw [laplacian_powerAt,
      laplacian_add_fun (contDiff_const.mul (hs _)) (contDiff_const.mul (hs _)),
      laplacian_const_mul_fun (hs _), laplacian_const_mul_fun (hs _), laplacian_powerAt,
      laplacian_powerAt]
    simp only [mul_add, ← mul_assoc]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (h1 (p - 2) _ (by linarith) _ x) (h1 (p - 2) _ (by linarith) _ x)))
      ((abs_add_le _ _).trans (add_le_add
      (h1 (p - 2) _ (by linarith) _ x) (h1 (p - 2) _ (by linarith) _ x)))) |>.trans_eq ?_
    simp only [← add_mul]
    rfl

/-- Powers with an exponent of at most `1/2` have bounded derivatives. -/
lemma exists_isTameWeight_powerAt {p : ℝ} (hp : p ≤ 1 / 2) :
    ∃ M, IsTameWeight (powerAt j p : Config n → ℝ) M := by
  obtain ⟨C, hC⟩ := abs_bilaplacian_powerAt_le (n := n) j p
  have hle : ∀ {q : ℝ}, q ≤ 0 → ∀ x : Config n, powerAt j q x ≤ 1 := fun hq x =>
    (powerAt_le j hq x).trans_eq (powerAt_zero j x)
  have h1 : ∀ i (x : Config n), |partialDeriv i (powerAt j p) x| ≤ |2 * p| := by
    intro i x
    rw [partialDeriv_powerAt, abs_mul, abs_mul (coordAt j i x), abs_of_pos (powerAt_pos j _ x)]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine (mul_le_mul_of_nonneg_right (abs_coordAt_le j i x) (powerAt_pos j _ x).le).trans ?_
    rw [powerAt_mul]
    exact hle (by linarith) x
  have h2 : ∀ i k (x : Config n), |hessian (powerAt j p) i k x| ≤
      |2 * p| * (1 + |2 * (p - 1)|) := by
    intro i k x
    rw [hessian_powerAt, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul, abs_of_pos (powerAt_pos j _ x)]
      refine (mul_le_of_le_one_left (powerAt_pos j _ x).le ?_).trans (hle (by linarith) x)
      split_ifs <;> simp
    · rw [abs_mul (2 * (p - 1))]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_mul, abs_mul, abs_of_pos (powerAt_pos j _ x)]
      calc _ ≤ powerAt j (1 / 2) x * powerAt j (1 / 2) x * powerAt j (p - 2) x := by
            have := powerAt_pos j (p - 2) x
            have := powerAt_pos j (1 / 2) x
            have := abs_coordAt_le j i x
            have := abs_coordAt_le j k x
            gcongr
        _ = powerAt j (p - 1) x := by rw [powerAt_mul, powerAt_mul]; congr 1; ring
        _ ≤ 1 := hle (by linarith) x
  refine ⟨max (∑ _i : Fin n × Fin 3, |2 * p| ^ 2) (max (|2 * p| * (1 + |2 * (p - 1)|)) |C|),
    contDiff_powerAt j p, fun x => ?_, fun i k x => ?_, fun x => ?_⟩
  · refine (Finset.sum_le_sum fun i _ => ?_).trans (le_max_left _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 i x) 2
  · exact (h2 i k x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine ((hC x).trans ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (powerAt_pos j _ x).le).trans
      (mul_le_of_le_one_right (abs_nonneg C) (hle (by linarith) x))

end MolecularGround
