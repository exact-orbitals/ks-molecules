module

public import MolecularGround.Analysis.PowerWeight
public import MolecularGround.Analysis.SlowFunctions

/-!
# A smooth convex function close to the length

`softNorm x = (1 + ∑ⱼ (tⱼ - 1)²)^(1/2)` with `tⱼ = (1 + |xⱼ|²)^(1/2)` is smooth and symmetric in the
electrons, it differs from `|x|` by a bounded function, and its gradient in the position of one
electron is small when this electron is near the origin. All derivatives are written with the
bounded functions `sat j p = xₚ / tⱼ`, `powerAt j (-1/2) = 1 / tⱼ` and `softUnit p = ∂ₚ softNorm`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {P : Type*}

/-- `xₚ / tⱼ` if `p` belongs to electron `j`, and zero otherwise. -/
def sat (j : Fin n) (p : Fin n × Fin 3) (x : Config n) : ℝ := coordAt j p x * powerAt j (-1 / 2) x

lemma powerAt_half_mul (j : Fin n) (x : Config n) :
    powerAt j (1 / 2) x * powerAt j (-1 / 2) x = 1 := by
  rw [powerAt_mul, show (1 / 2 + -1 / 2 : ℝ) = 0 by norm_num, powerAt_zero]

lemma powerAt_three_halves (j : Fin n) (x : Config n) : powerAt j (-3 / 2) x =
    powerAt j (-1 / 2) x * (powerAt j (-1 / 2) x * powerAt j (-1 / 2) x) := by
  rw [powerAt_mul, powerAt_mul]
  norm_num

lemma contDiff_sat (j : Fin n) (p : Fin n × Fin 3) : ContDiff ℝ ∞ (sat j p : Config n → ℝ) :=
  (contDiff_coordAt j p).mul (contDiff_powerAt j _)

lemma abs_sat_le (j : Fin n) (p : Fin n × Fin 3) (x : Config n) : |sat j p x| ≤ 1 := by
  rw [sat, abs_mul, abs_of_pos (powerAt_pos j _ x)]
  exact (mul_le_mul_of_nonneg_right (abs_coordAt_le j p x) (powerAt_pos j _ x).le).trans_eq
    (powerAt_half_mul j x)

lemma partialDeriv_inv (j : Fin n) (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (powerAt j (-1 / 2)) x =
      -1 * (sat j q x * (powerAt j (-1 / 2) x * powerAt j (-1 / 2) x)) := by
  rw [partialDeriv_powerAt, show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num, powerAt_three_halves, sat]
  ring

lemma partialDeriv_half (j : Fin n) (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (powerAt j (1 / 2)) x = sat j q x := by
  rw [partialDeriv_powerAt, show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num, sat]
  ring

lemma partialDeriv_sat (j : Fin n) (p q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (sat j p) x = (if p = q ∧ p.1 = j then powerAt j (-1 / 2) x else 0) -
      sat j p x * (sat j q x * powerAt j (-1 / 2) x) := by
  have h := partialDeriv_mul ((contDiff_coordAt j p).differentiable (by simp) x)
    ((contDiff_powerAt j (-1 / 2)).differentiable (by simp) x) q
  refine h.trans ?_
  rw [partialDeriv_inv, partialDeriv_coordAt]
  simp only [sat]
  split_ifs <;> ring

lemma slow_inv_sat (k : ℕ) : (∀ j : Fin n, Slow (P := P) k (fun _ _ => 1)
    fun _ => powerAt j (-1 / 2)) ∧
      ∀ (j : Fin n) p, Slow (P := P) k (fun _ _ => 1) fun _ => sat j p := by
  have h0 : ∀ j : Fin n, Slow (P := P) 0 (fun _ _ => 1) fun _ => powerAt j (-1 / 2) := fun j =>
    ⟨fun _ => contDiff_powerAt j _, 1, fun _ x => by
      rw [abs_of_pos (powerAt_pos j _ x), mul_one]
      exact (powerAt_le j (by norm_num) x).trans_eq (powerAt_zero j x)⟩
  have h1 : ∀ (j : Fin n) p, Slow (P := P) 0 (fun _ _ => 1) fun _ => sat j p := fun j p =>
    ⟨fun _ => contDiff_sat j p, 1, fun _ x => by simpa using abs_sat_le j p x⟩
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨fun j => (h0 j).succ (fun i _ x => partialDeriv_inv j i x) fun i => ?_,
      fun j p => (h1 j p).succ (fun i _ x => partialDeriv_sat j p i x) fun i => ?_⟩
    · exact (Slow.const (c := fun _ => -1) (C := 1) (by simp)).mul_one
        ((ih.2 j i).mul_one ((ih.1 j).mul_one (ih.1 j)))
    · exact (ih.1 j).ite.sub ((ih.2 j p).mul_one ((ih.2 j i).mul_one (ih.1 j)))

/-! ## The function and its gradient -/

/-- The function `(1 + ∑ⱼ (tⱼ - 1)²)^(1/2)`. -/
def softNorm (x : Config n) : ℝ := √(1 + ∑ j, (powerAt j (1 / 2) x - 1) ^ 2)

lemma softNorm_sq (x : Config n) : softNorm x ^ 2 = 1 + ∑ j, (powerAt j (1 / 2) x - 1) ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma one_le_softNorm (x : Config n) : 1 ≤ softNorm x :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma softNorm_pos (x : Config n) : 0 < softNorm x := zero_lt_one.trans_le (one_le_softNorm x)

lemma contDiff_softNorm : ContDiff ℝ ∞ (softNorm : Config n → ℝ) := by
  have h1 : ContDiff ℝ ∞ fun x : Config n => 1 + ∑ j, (powerAt j (1 / 2) x - 1) ^ 2 :=
    contDiff_const.add (ContDiff.sum fun j _ => ((contDiff_powerAt j _).sub contDiff_const).pow 2)
  exact h1.sqrt fun x =>
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ne'

/-- The partial derivative `∂ₚ softNorm`. -/
def softUnit (p : Fin n × Fin 3) (x : Config n) : ℝ :=
  (softNorm x)⁻¹ * (x p - sat p.1 p x)

lemma sub_sat_eq (p : Fin n × Fin 3) (x : Config n) :
    x p - sat p.1 p x = (powerAt p.1 (1 / 2) x - 1) * sat p.1 p x := by
  have h : powerAt p.1 (1 / 2) x * sat p.1 p x = x p := by
    rw [sat, mul_left_comm, powerAt_half_mul, coordAt]
    simp
  linear_combination -h

lemma partialDeriv_softNorm (p : Fin n × Fin 3) (x : Config n) :
    partialDeriv p softNorm x = softUnit p x := by
  have h1 : partialDeriv p (fun x : Config n => softNorm x * softNorm x) x =
      2 * (softNorm x * partialDeriv p softNorm x) := by
    have hd := contDiff_softNorm.differentiable (by simp) x
    rw [partialDeriv_mul hd hd]
    ring
  have h2 : (fun x : Config n => softNorm x * softNorm x) =
      fun x => 1 + ∑ j, (powerAt j (1 / 2) x - 1) * (powerAt j (1 / 2) x - 1) := by
    ext x
    rw [← pow_two, softNorm_sq]
    simp only [pow_two]
  have hd : ∀ j, DifferentiableAt ℝ (fun x : Config n => powerAt j (1 / 2) x - 1) x := fun j =>
    ((contDiff_powerAt j _).sub contDiff_const).differentiable (by simp) x
  have h3 : ∀ j, partialDeriv p (fun x : Config n => powerAt j (1 / 2) x - 1) x = sat j p x := by
    intro j
    rw [← partialDeriv_half, partialDeriv, partialDeriv, fderiv_sub_const]
  have h4 : partialDeriv p (fun x : Config n => softNorm x * softNorm x) x =
      2 * (x p - sat p.1 p x) := by
    have h5 := partialDeriv_sum (s := Finset.univ) (f := fun (j : Fin n) (x : Config n) =>
      (powerAt j (1 / 2) x - 1) * (powerAt j (1 / 2) x - 1)) (fun j _ => (hd j).mul (hd j)) p
    rw [h2, partialDeriv, fderiv_const_add, ← partialDeriv, h5, sub_sat_eq,
      Finset.sum_eq_single p.1 ?_ (by simp)]
    · rw [partialDeriv_mul (hd _) (hd _), h3]
      ring
    · intro j _ hj
      rw [partialDeriv_mul (hd _) (hd _), h3]
      simp [sat, coordAt, hj.symm]
  have h5 := (softNorm_pos x).ne'
  rw [h1] at h4
  rw [softUnit]
  field_simp
  linarith

lemma partialDeriv_coord (p q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (fun x : Config n => x p) x = if p = q then 1 else 0 := by
  have h1 : (fun x : Config n => x p) = fun x => EuclideanSpace.proj (𝕜 := ℝ) p x := by
    ext x
    simp
  rw [h1, partialDeriv, ContinuousLinearMap.fderiv]
  simp

/-- The derivative `∂_q (xₚ - xₚ / tⱼ)`, where `p` belongs to electron `j`. -/
def softForm (p q : Fin n × Fin 3) (x : Config n) : ℝ :=
  (if p = q then 1 - powerAt p.1 (-1 / 2) x else 0) +
    sat p.1 p x * (sat p.1 q x * powerAt p.1 (-1 / 2) x)

lemma partialDeriv_sub_sat (p q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (fun x : Config n => x p - sat p.1 p x) x = softForm p q x := by
  have h1 : DifferentiableAt ℝ (fun x : Config n => x p) x :=
    (contDiff_euclidean.1 contDiff_id p).differentiable (n := ∞) (by simp) x
  have h2 : partialDeriv q (fun x : Config n => x p - sat p.1 p x) x =
      partialDeriv q (fun x : Config n => x p) x - partialDeriv q (sat p.1 p) x := by
    rw [partialDeriv, fderiv_fun_sub h1 ((contDiff_sat p.1 p).differentiable (by simp) x)]
    rfl
  rw [h2, partialDeriv_sat, partialDeriv_coord, softForm]
  by_cases h : p = q <;> simp [h]
  ring

lemma partialDeriv_softNorm_inv (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (fun x : Config n => (softNorm x)⁻¹) x =
      -1 * ((softNorm x)⁻¹ * ((softNorm x)⁻¹ * softUnit q x)) := by
  have h1 : HasFDerivAt (softNorm : Config n → ℝ) (fderiv ℝ softNorm x) x :=
    (contDiff_softNorm.differentiable (by simp) x).hasFDerivAt
  have h2 := (hasDerivAt_inv (softNorm_pos x).ne').comp_hasFDerivAt x h1
  rw [partialDeriv]
  change fderiv ℝ ((fun y => y⁻¹) ∘ softNorm) x _ = _
  rw [h2.fderiv, smul_apply, ← partialDeriv, partialDeriv_softNorm, smul_eq_mul]
  ring

lemma contDiff_softNorm_inv : ContDiff ℝ ∞ fun x : Config n => (softNorm x)⁻¹ :=
  contDiff_softNorm.inv fun x => (softNorm_pos x).ne'

lemma partialDeriv_softUnit (p q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (softUnit p) x =
      (softNorm x)⁻¹ * (softForm p q x - softUnit q x * softUnit p x) := by
  have h1 : DifferentiableAt ℝ (fun x : Config n => x p - sat p.1 p x) x :=
    ((contDiff_euclidean.1 contDiff_id p).sub (contDiff_sat p.1 p)).differentiable (n := ∞)
      (by simp) x
  refine (partialDeriv_mul (contDiff_softNorm_inv.differentiable (by simp) x) h1 q).trans ?_
  rw [partialDeriv_sub_sat, partialDeriv_softNorm_inv]
  simp only [softUnit]
  ring

lemma contDiff_softUnit (p : Fin n × Fin 3) : ContDiff ℝ ∞ (softUnit p : Config n → ℝ) :=
  contDiff_softNorm_inv.mul ((contDiff_euclidean.1 contDiff_id p).sub (contDiff_sat p.1 p))

lemma sum_sat_sq (j : Fin n) (x : Config n) :
    ∑ a, sat j (j, a) x ^ 2 = 1 - powerAt j (-1 / 2) x ^ 2 := by
  have h3 : ∑ a, sat j (j, a) x ^ 2 = ‖pos x j‖ ^ 2 * powerAt j (-1 / 2) x ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [sat, coordAt, pos, mul_pow]
  have h4 : powerAt j (1 / 2) x ^ 2 = 1 + ‖pos x j‖ ^ 2 := by
    rw [pow_two, powerAt_mul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, powerAt_one]
  have h5 := powerAt_half_mul j x
  rw [h3]
  linear_combination (-powerAt j (-1 / 2) x ^ 2) * h4 +
    (powerAt j (1 / 2) x * powerAt j (-1 / 2) x + 1) * h5

lemma sum_softUnit_sq (x : Config n) : softNorm x ^ 2 * (1 - ∑ p, softUnit p x ^ 2) =
    1 + ∑ j, (1 - powerAt j (-1 / 2) x) ^ 2 := by
  have h1 : ∀ p, softNorm x ^ 2 * softUnit p x ^ 2 =
      ((powerAt p.1 (1 / 2) x - 1) * sat p.1 p x) ^ 2 := by
    intro p
    rw [softUnit, sub_sat_eq, mul_pow (softNorm x)⁻¹, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (softNorm_pos x).ne', one_pow, one_mul]
  rw [mul_sub, mul_one, Finset.mul_sum]
  simp only [h1, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, sum_sat_sq]
  rw [softNorm_sq, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h5 := powerAt_half_mul j x
  linear_combination (powerAt j (1 / 2) x * powerAt j (-1 / 2) x + 1 - 2 *
    powerAt j (-1 / 2) x) * h5

lemma inv_mem (j : Fin n) (x : Config n) :
    0 < powerAt j (-1 / 2) x ∧ powerAt j (-1 / 2) x ≤ 1 :=
  ⟨powerAt_pos j _ x, (powerAt_le j (by norm_num) x).trans_eq (powerAt_zero j x)⟩

/-- The gradient of `softNorm` has at most the length one. -/
lemma sum_softUnit_sq_le (x : Config n) : ∑ p, softUnit p x ^ 2 ≤ 1 := by
  have h1 := sum_softUnit_sq x
  have h2 : 0 ≤ 1 + ∑ j, (1 - powerAt j (-1 / 2) x) ^ 2 := by positivity
  have h3 := pow_pos (softNorm_pos x) 2
  rw [← h1] at h2
  linarith [nonneg_of_mul_nonneg_right h2 h3]

lemma abs_softUnit_le (p : Fin n × Fin 3) (x : Config n) : |softUnit p x| ≤ 1 := by
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  simpa using (Finset.single_le_sum (f := fun p => softUnit p x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ p)).trans (sum_softUnit_sq_le x)

lemma slow_softForm (k : ℕ) (p q : Fin n × Fin 3) :
    Slow (P := P) k (fun _ _ => 1) fun _ => softForm p q := by
  obtain ⟨h1, h2⟩ := slow_inv_sat (n := n) (P := P) k
  exact (((Slow.const (c := fun _ => 1) (C := 1) (by simp)).sub (h1 p.1)).ite).add
    ((h2 p.1 p).mul_one ((h2 p.1 q).mul_one (h1 p.1)))

lemma slow_softUnit (k : ℕ) :
    Slow (P := P) k (fun _ x => (softNorm x)⁻¹) (fun _ (x : Config n) => (softNorm x)⁻¹) ∧
      ∀ p, Slow (P := P) k (fun _ _ => 1) fun _ => (softUnit p : Config n → ℝ) := by
  have h0 : Slow (P := P) 0 (fun _ x => (softNorm x)⁻¹) fun _ (x : Config n) => (softNorm x)⁻¹ :=
    ⟨fun _ => contDiff_softNorm_inv, 1, fun _ x => by
      rw [one_mul, abs_of_pos (inv_pos.2 (softNorm_pos x))]⟩
  have h1 : ∀ p, Slow (P := P) 0 (fun _ _ => 1) fun _ => (softUnit p : Config n → ℝ) := fun p =>
    ⟨fun _ => contDiff_softUnit p, 1, fun _ x => by simpa using abs_softUnit_le p x⟩
  have hm : ∀ {k f}, Slow (P := P) k (fun _ (x : Config n) => (softNorm x)⁻¹) f →
      Slow k (fun _ _ => 1) f := fun h => h.mono
    ⟨1, zero_le_one, fun _ x => by simpa using inv_le_one_of_one_le₀ (one_le_softNorm x)⟩
    fun _ x => (inv_pos.2 (softNorm_pos x)).le
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    refine ⟨h0.succ (fun i _ x => partialDeriv_softNorm_inv i x) fun i => ?_,
      fun p => (h1 p).succ (fun i _ x => partialDeriv_softUnit p i x) fun i => ?_⟩
    · exact (Slow.const (c := fun _ => -1) (C := 1) (by simp)).one_mul
        (ih.1.mul_one ((hm ih.1).mul_one (ih.2 i)))
    · exact (hm ih.1).mul_one ((slow_softForm k p i).sub ((ih.2 i).mul_one (ih.2 p)))

/-! ## The weight -/

/-- The parameters of the weight `τ N + γ μ N / (μ + N)` with `N = softNorm`. -/
structure SoftSlope (T : ℝ) where
  τ : ℝ
  γ : ℝ
  μ : ℝ
  τ_nonneg : 0 ≤ τ
  τ_le : τ ≤ T
  γ_nonneg : 0 ≤ γ
  γ_le : γ ≤ 1
  μ_pos : 0 < μ

namespace SoftSlope

variable {T : ℝ} (s : SoftSlope T)

/-- The function `(μ + N)⁻¹`. -/
def relax (x : Config n) : ℝ := (s.μ + softNorm x)⁻¹

/-- The weight `τ N + γ μ N / (μ + N)`. -/
def weight (x : Config n) : ℝ := s.τ * softNorm x + s.γ * (s.μ * (softNorm x * s.relax x))

/-- The slope `τ + γ μ² / (μ + N)²` of the weight as a function of `N`. -/
def slope (x : Config n) : ℝ := s.τ + s.γ * (s.μ * s.relax x * (s.μ * s.relax x))

lemma relax_pos (x : Config n) : 0 < s.relax x :=
  inv_pos.2 (add_pos s.μ_pos (softNorm_pos x))

lemma relax_le (x : Config n) : s.relax x ≤ (softNorm x)⁻¹ :=
  inv_anti₀ (softNorm_pos x) (le_add_of_nonneg_left s.μ_pos.le)

lemma mul_relax_le (x : Config n) : s.μ * s.relax x ≤ 1 := by
  rw [relax, ← div_eq_mul_inv, div_le_one (add_pos s.μ_pos (softNorm_pos x))]
  exact le_add_of_nonneg_right (softNorm_pos x).le

lemma mul_relax_pos (x : Config n) : 0 < s.μ * s.relax x := mul_pos s.μ_pos (s.relax_pos x)

lemma contDiff_relax : ContDiff ℝ ∞ (s.relax : Config n → ℝ) :=
  (contDiff_const.add contDiff_softNorm).inv fun x => (add_pos s.μ_pos (softNorm_pos x)).ne'

lemma partialDeriv_relax (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q s.relax x = -1 * (s.relax x * (s.relax x * softUnit q x)) := by
  have h1 : HasFDerivAt (fun x : Config n => s.μ + softNorm x) (fderiv ℝ softNorm x) x :=
    (contDiff_softNorm.differentiable (by simp) x).hasFDerivAt.const_add _
  have h2 := (hasDerivAt_inv (add_pos s.μ_pos (softNorm_pos x)).ne').comp_hasFDerivAt x h1
  rw [partialDeriv]
  change fderiv ℝ ((fun y => y⁻¹) ∘ fun x : Config n => s.μ + softNorm x) x _ = _
  rw [h2.fderiv, smul_apply, ← partialDeriv, partialDeriv_softNorm, smul_eq_mul, relax, ← inv_pow]
  ring

lemma contDiff_weight : ContDiff ℝ ∞ (s.weight : Config n → ℝ) :=
  (contDiff_const.mul contDiff_softNorm).add
    (contDiff_const.mul (contDiff_const.mul (contDiff_softNorm.mul s.contDiff_relax)))

lemma contDiff_slope : ContDiff ℝ ∞ (s.slope : Config n → ℝ) :=
  contDiff_const.add (contDiff_const.mul
    ((contDiff_const.mul s.contDiff_relax).mul (contDiff_const.mul s.contDiff_relax)))

lemma partialDeriv_weight (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q s.weight x = s.slope x * softUnit q x := by
  have d1 := contDiff_softNorm.differentiable (n := ∞) (by simp) x
  have d2 := (s.contDiff_relax (n := n)).differentiable (by simp) x
  have h1 : partialDeriv q s.weight x = s.τ * partialDeriv q softNorm x + s.γ * (s.μ *
      partialDeriv q (fun x : Config n => softNorm x * s.relax x) x) := by
    have h2 := contDiff_softNorm.mul (s.contDiff_relax (n := n))
    refine (partialDeriv_add ((contDiff_const.mul contDiff_softNorm).differentiable (by simp) x)
      ((contDiff_const.mul (contDiff_const.mul h2)).differentiable (by simp) x) q).trans ?_
    rw [partialDeriv_const_mul contDiff_softNorm,
      partialDeriv_const_mul (contDiff_const.mul (contDiff_softNorm.mul s.contDiff_relax)),
      partialDeriv_const_mul (contDiff_softNorm.mul s.contDiff_relax)]
  have h2 : s.relax x * (s.μ + softNorm x) = 1 :=
    inv_mul_cancel₀ (add_pos s.μ_pos (softNorm_pos x)).ne'
  rw [h1, partialDeriv_mul d1 d2, partialDeriv_relax, partialDeriv_softNorm, slope]
  linear_combination (-s.γ * s.μ * s.relax x * softUnit q x) * h2

lemma partialDeriv_mul_relax (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (fun x : Config n => s.μ * s.relax x) x =
      -1 * (s.μ * s.relax x * (s.relax x * softUnit q x)) := by
  rw [partialDeriv_const_mul s.contDiff_relax, partialDeriv_relax]
  ring

lemma partialDeriv_slope (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q s.slope x =
      -2 * s.γ * (s.μ * s.relax x) ^ 2 * s.relax x * softUnit q x := by
  have h1 : ContDiff ℝ ∞ fun x : Config n => s.μ * s.relax x := contDiff_const.mul s.contDiff_relax
  have d1 := h1.differentiable (by simp) x
  have h2 : partialDeriv q s.slope x = s.γ *
      partialDeriv q (fun x : Config n => s.μ * s.relax x * (s.μ * s.relax x)) x := by
    rw [← partialDeriv_const_mul (h1.mul h1)]
    unfold slope
    rw [partialDeriv, fderiv_const_add]
    rfl
  rw [h2, partialDeriv_mul d1 d1, partialDeriv_mul_relax]
  ring

/-- The second derivatives of the weight. -/
lemma hessian_weight (p q : Fin n × Fin 3) (x : Config n) : hessian s.weight p q x =
    s.slope x * ((softNorm x)⁻¹ * (softForm q p x - softUnit p x * softUnit q x)) +
      -2 * s.γ * (s.μ * s.relax x) ^ 2 * s.relax x * softUnit p x * softUnit q x := by
  have h1 : partialDeriv q s.weight = fun x : Config n => s.slope x * softUnit q x :=
    funext fun x => s.partialDeriv_weight q x
  rw [hessian, h1, partialDeriv_mul (s.contDiff_slope.differentiable (by simp) x)
    ((contDiff_softUnit q).differentiable (by simp) x), partialDeriv_softUnit, partialDeriv_slope]

lemma slow_relax (k : ℕ) :
    Slow k (fun _ x => (softNorm x)⁻¹) (fun (s : SoftSlope T) (x : Config n) => s.relax x) ∧
      Slow k (fun _ _ => 1) fun (s : SoftSlope T) (x : Config n) => s.μ * s.relax x := by
  have h0 : Slow 0 (fun _ x => (softNorm x)⁻¹) fun (s : SoftSlope T) (x : Config n) =>
      s.relax x := ⟨fun s => s.contDiff_relax, 1, fun s x => by
    rw [one_mul, abs_of_pos (s.relax_pos x)]
    exact s.relax_le x⟩
  have h1 : Slow 0 (fun _ _ => 1) fun (s : SoftSlope T) (x : Config n) => s.μ * s.relax x :=
    ⟨fun s => contDiff_const.mul s.contDiff_relax, 1, fun s x => by
      rw [mul_one, abs_of_pos (s.mul_relax_pos x)]
      exact s.mul_relax_le x⟩
  have hm : ∀ {k f}, Slow (P := SoftSlope T) k (fun _ (x : Config n) => (softNorm x)⁻¹) f →
      Slow k (fun _ _ => 1) f := fun h => h.mono
    ⟨1, zero_le_one, fun _ x => by simpa using inv_le_one_of_one_le₀ (one_le_softNorm x)⟩
    fun _ x => (inv_pos.2 (softNorm_pos x)).le
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    have h2 := fun p => (slow_softUnit (n := n) (P := SoftSlope T) k).2 p
    have hc : Slow k (fun _ _ => 1) fun (_ : SoftSlope T) (_ : Config n) => (-1 : ℝ) :=
      Slow.const (c := fun _ => -1) (C := 1) (by simp)
    exact ⟨h0.succ (fun i s x => s.partialDeriv_relax i x) fun i =>
        hc.one_mul (ih.1.mul_one ((hm ih.1).mul_one (h2 i))),
      h1.succ (fun i s x => s.partialDeriv_mul_relax i x) fun i =>
        hc.one_mul (ih.2.mul_one ((hm ih.1).mul_one (h2 i)))⟩

lemma slow_hessian (k : ℕ) (p q : Fin n × Fin 3) :
    Slow k (fun _ x => (softNorm x)⁻¹)
      fun (s : SoftSlope T) => hessian (s.weight : Config n → ℝ) p q := by
  obtain ⟨a1, a2⟩ := slow_softUnit (n := n) (P := SoftSlope T) k
  obtain ⟨r1, r2⟩ := slow_relax (n := n) (T := T) k
  have c1 : Slow k (fun _ _ => 1) fun (s : SoftSlope T) (_ : Config n) => s.τ :=
    Slow.const (C := T) fun s => by rw [abs_of_nonneg s.τ_nonneg]; exact s.τ_le
  have c2 : Slow k (fun _ _ => 1) fun (s : SoftSlope T) (_ : Config n) => s.γ :=
    Slow.const (C := 1) fun s => by rw [abs_of_nonneg s.γ_nonneg]; exact s.γ_le
  have c3 : Slow k (fun _ _ => 1) fun (_ : SoftSlope T) (_ : Config n) => (-2 : ℝ) :=
    Slow.const (c := fun _ => -2) (C := 2) (by simp)
  have h1 : Slow k (fun _ _ => 1) fun (s : SoftSlope T) (x : Config n) => s.slope x :=
    c1.add (c2.mul_one (r2.mul_one r2))
  have h2 := (h1.one_mul (a1.mul_one ((slow_softForm k q p).sub ((a2 p).mul_one (a2 q))))).add
    (((((c3.mul_one c2).mul_one (r2.mul_one r2)).one_mul r1).mul_one (a2 p)).mul_one (a2 q))
  have e : (fun (s : SoftSlope T) => hessian (s.weight : Config n → ℝ) p q) = fun s x =>
      s.slope x * ((softNorm x)⁻¹ * (softForm q p x - softUnit p x * softUnit q x)) +
        -2 * s.γ * (s.μ * s.relax x * (s.μ * s.relax x)) * s.relax x * softUnit p x *
          softUnit q x := by
    ext s x
    rw [s.hessian_weight, pow_two]
  rw [e]
  exact h2

/-- The bilaplacian of the weight is at most a constant times `1 / N`, for all parameters. -/
lemma exists_bilaplacian_le (n : ℕ) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (s : SoftSlope T) (x : Config n),
    |Δ (Δ s.weight) x| ≤ C * (softNorm x)⁻¹ := by
  have h1 : ∀ i j, Slow 0 (fun _ x => (softNorm x)⁻¹) fun (s : SoftSlope T) =>
      partialDeriv j (partialDeriv j (hessian (s.weight : Config n → ℝ) i i)) := fun i j =>
    ((slow_hessian 2 i i).2 j).2 j
  obtain ⟨C, hC⟩ := (Slow.sum (s := Finset.univ) fun i _ =>
    Slow.sum (s := Finset.univ) fun j _ => h1 i j).2
  refine ⟨|C|, abs_nonneg C, fun s x => ?_⟩
  have h2 : Δ s.weight = fun x : Config n => ∑ i, hessian s.weight i i x :=
    funext fun x => laplacian_eq_sum_partialDeriv s.contDiff_weight x
  have h3 : ∀ i j, ContDiff ℝ ∞ (hessian (s.weight : Config n → ℝ) i j) := fun i j =>
    contDiff_partialDeriv (contDiff_partialDeriv s.contDiff_weight j) i
  have h4 : ∀ j, partialDeriv j (Δ s.weight) =
      fun x : Config n => ∑ i, partialDeriv j (hessian s.weight i i) x := fun j => by
    ext x
    rw [h2]
    exact partialDeriv_sum (fun i _ => (h3 i i).differentiable (by simp) x) j
  have h5 : Δ (Δ s.weight) x =
      ∑ i, ∑ j, partialDeriv j (partialDeriv j (hessian s.weight i i)) x := by
    rw [laplacian_eq_sum_partialDeriv (contDiff_laplacian s.contDiff_weight), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h4]
    exact partialDeriv_sum (fun i _ =>
      (contDiff_partialDeriv (h3 i i) j).differentiable (by simp) x) j
  rw [h5]
  exact (hC s x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_pos.2 (softNorm_pos x)).le)

end SoftSlope

end MolecularGround
