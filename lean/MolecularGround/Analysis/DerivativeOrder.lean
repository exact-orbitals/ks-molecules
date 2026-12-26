module

public import MolecularGround.Analysis.SecondDerivative

/-!
# The order of a function and its derivatives

A smooth function `f` has the order `m` if `f` is at most a constant times `m`, and each of the
first four derivatives gains the factor `(1 + |x|²)^{-1/3}` (`HasDerivOrder`). Products have the
product of the orders, and powers of a positive function have the order of the power
(`HasDerivOrder.rpow`).
-/

open Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {f g m m' : EuclideanSpace ℝ ι → ℝ}

/-- The factor `(1 + |x|²)^{-1/3}` that every derivative gains. -/
def orderGain (x : EuclideanSpace ℝ ι) : ℝ := (1 + ‖x‖ ^ 2) ^ (-(1 / 3) : ℝ)

lemma orderGain_pos (x : EuclideanSpace ℝ ι) : 0 < orderGain x := by
  unfold orderGain
  positivity

/-- The function `f` has the order `m`, and each of the first four derivatives gains a factor. -/
structure HasDerivOrder (m f : EuclideanSpace ℝ ι → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ C * m x * orderGain x ^ k

namespace HasDerivOrder

lemma mono (h : HasDerivOrder m f) {c : ℝ} (hc : 0 ≤ c) (hm : ∀ x, m x ≤ c * m' x) :
    HasDerivOrder m' f := by
  obtain ⟨hs, C, hC, h1⟩ := h
  refine ⟨hs, C * c, by positivity, fun x k hk => (h1 x k hk).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (orderGain_pos x).le k)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm x) hC

lemma const (c : ℝ) (hm : ∀ x, |c| ≤ m x) :
    HasDerivOrder m (fun _ : EuclideanSpace ℝ ι => c) := by
  refine ⟨contDiff_const, 1, zero_le_one, fun x k _ => ?_⟩
  have h0 := (abs_nonneg c).trans (hm x)
  have h1 := orderGain_pos x
  rcases k with _ | k
  · simpa using hm x
  · rw [iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

lemma add (h : HasDerivOrder m f) (h' : HasDerivOrder m g) :
    HasDerivOrder m fun x => f x + g x := by
  obtain ⟨hs, C, hC, h1⟩ := h
  obtain ⟨hs', C', hC', h1'⟩ := h'
  refine ⟨hs.add hs', C + C', by positivity, fun x k hk => ?_⟩
  have h2 : iteratedFDeriv ℝ k (fun x => f x + g x) x =
      iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x :=
    iteratedFDeriv_add_apply (hs.contDiffAt.of_le (by simp)) (hs'.contDiffAt.of_le (by simp))
  rw [h2]
  refine (norm_add_le _ _).trans ((add_le_add (h1 x k hk) (h1' x k hk)).trans (le_of_eq ?_))
  ring

lemma mul (h : HasDerivOrder m f) (h' : HasDerivOrder m' g) :
    HasDerivOrder (fun x => m x * m' x) fun x => f x * g x := by
  obtain ⟨hs, C, hC, h1⟩ := h
  obtain ⟨hs', C', hC', h1'⟩ := h'
  refine ⟨hs.mul hs', 16 * (C * C'), by positivity, fun x k hk => ?_⟩
  have hg := (orderGain_pos x).le
  have hm : 0 ≤ C * m x := by simpa using (norm_nonneg _).trans (h1 x 0 (by norm_num))
  have hm' : 0 ≤ C' * m' x := by simpa using (norm_nonneg _).trans (h1' x 0 (by norm_num))
  refine (norm_iteratedFDeriv_mul_le hs hs' x (n := k) (by simp)).trans ?_
  have h2 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        k.choose i * (C * m x * (C' * m' x) * orderGain x ^ k) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul (h1 x i (hi'.trans hk)) (h1' x (k - i) ((Nat.sub_le _ _).trans hk))
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show orderGain x ^ k = orderGain x ^ i * orderGain x ^ (k - i) by
      rw [← pow_add, Nat.add_sub_cancel' hi']]
    ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  have h3 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) ≤ 16 := by
    have := Nat.sum_range_choose k
    rw [← Nat.cast_sum, this]
    have h4 : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast h4
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
  ring

lemma const_mul (h : HasDerivOrder m f) (c : ℝ) : HasDerivOrder m fun x => c * f x := by
  refine ((const (ι := ι) (m := fun _ => |c|) c fun _ => le_rfl).mul h).mono (abs_nonneg c)
    fun x => le_rfl

lemma sum {κ : Type*} (s : Finset κ) {f : κ → EuclideanSpace ℝ ι → ℝ} (hm : ∀ x, 0 ≤ m x)
    (h : ∀ i ∈ s, HasDerivOrder m (f i)) : HasDerivOrder m fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) (m := m) 0 (by simpa using hm)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Powers.** -/
lemma rpow (h : HasDerivOrder f f) (hf : ∀ x, 0 < f x) (p : ℝ) :
    HasDerivOrder (fun x => f x ^ p) fun x => f x ^ p := by
  obtain ⟨hs, C, hC, h1⟩ := h
  have hsp : ContDiff ℝ ∞ fun x => f x ^ p := hs.rpow_const_of_ne fun x => (hf x).ne'
  set P : ℝ := ∑ i ∈ Finset.range 5, ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t ^ p) (Ioi 0) 1‖
    with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨hsp, 24 * P * (C + 1) ^ 4, by positivity, fun x k hk => ?_⟩
  have ha := hf x
  have hg := orderGain_pos x
  have h2 : (fun y => f y ^ p) =
      fun y => f x ^ p • ((fun t : ℝ => t ^ p) ∘ fun y => (f x)⁻¹ * f y) y := by
    funext y
    simp only [Function.comp_apply, smul_eq_mul]
    rw [← Real.mul_rpow ha.le (mul_nonneg (inv_nonneg.2 ha.le) (hf y).le),
      mul_inv_cancel_left₀ ha.ne']
  have hs1 : ContDiff ℝ ∞ fun y => (f x)⁻¹ * f y := contDiff_const.mul hs
  have hpos : ∀ y, 0 < (f x)⁻¹ * f y := fun y => mul_pos (inv_pos.2 ha) (hf y)
  have hs2 : ContDiff ℝ ∞ ((fun t : ℝ => t ^ p) ∘ fun y => (f x)⁻¹ * f y) :=
    hs1.rpow_const_of_ne fun y => (hpos y).ne'
  have h3 : ‖iteratedFDeriv ℝ k ((fun t : ℝ => t ^ p) ∘ fun y => (f x)⁻¹ * f y) x‖ ≤
      k.factorial * P * ((C + 1) * orderGain x) ^ k := by
    refine norm_iteratedFDeriv_comp_le' (N := ∞) (t := Ioi 0) ?_ (uniqueDiffOn_Ioi 0)
      (contDiffOn_id.rpow_const_of_ne fun t ht => (ne_of_gt ht)) hs1 (by simp) x
      (fun i hi => ?_) fun i hi1 hi => ?_
    · rintro _ ⟨y, rfl⟩
      exact hpos y
    · rw [inv_mul_cancel₀ ha.ne']
      exact Finset.single_le_sum
        (f := fun i => ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t ^ p) (Ioi 0) 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    · have h4 : iteratedFDeriv ℝ i (fun y => (f x)⁻¹ * f y) x =
          (f x)⁻¹ • iteratedFDeriv ℝ i f x :=
        iteratedFDeriv_const_smul_apply (f := f) (a := (f x)⁻¹) (hs.contDiffAt.of_le (by simp))
      rw [h4, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), mul_pow]
      refine (mul_le_mul_of_nonneg_left (h1 x i (hi.trans hk)) (inv_nonneg.2 ha.le)).trans ?_
      rw [← mul_assoc, mul_comm C, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg.le i)
      calc C ≤ C + 1 := by linarith
        _ = (C + 1) ^ 1 := (pow_one _).symm
        _ ≤ (C + 1) ^ i := pow_le_pow_right₀ (by linarith) hi1
  have h5 : iteratedFDeriv ℝ k (fun y => f y ^ p) x = f x ^ p •
      iteratedFDeriv ℝ k ((fun t : ℝ => t ^ p) ∘ fun y => (f x)⁻¹ * f y) x := by
    conv_lhs => rw [h2]
    exact iteratedFDeriv_const_smul_apply
      (f := (fun t : ℝ => t ^ p) ∘ fun y => (f x)⁻¹ * f y) (a := f x ^ p)
      (hs2.contDiffAt.of_le (by simp))
  have hp := Real.rpow_nonneg ha.le p
  rw [h5, norm_smul, Real.norm_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left h3 hp).trans ?_
  have h6 : (k.factorial : ℝ) ≤ 24 := by exact_mod_cast Nat.factorial_le hk
  have h7 : (C + 1) ^ k ≤ (C + 1) ^ 4 := pow_le_pow_right₀ (by linarith) hk
  rw [mul_pow]
  calc f x ^ p * (k.factorial * P * ((C + 1) ^ k * orderGain x ^ k))
      ≤ f x ^ p * (24 * P * ((C + 1) ^ 4 * orderGain x ^ k)) := by gcongr
    _ = _ := by ring

/-- A coordinate. -/
lemma coordinate (p : ι) (h1 : ∀ x : EuclideanSpace ℝ ι, |x p| ≤ m x)
    (h2 : ∀ x, 1 ≤ m x * orderGain x) : HasDerivOrder m fun x : EuclideanSpace ℝ ι => x p := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj p
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x p
  have hd : fderiv ℝ (fun x : EuclideanSpace ℝ ι => x p) = fun _ => L :=
    funext fun x => L.hasFDerivAt.fderiv
  refine ⟨L.contDiff, 1, zero_le_one, fun x k _ => ?_⟩
  have h0 := (abs_nonneg _).trans (h1 x)
  have h3 := orderGain_pos x
  rcases k with _ | _ | k
  · simpa using h1 x
  · rw [← norm_iteratedFDeriv_fderiv, hd, norm_iteratedFDeriv_zero]
    simpa using hL.trans (h2 x)
  · rw [← norm_iteratedFDeriv_fderiv, hd, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- The sum of the squares of some coordinates. -/
lemma sum_sq {κ : Type*} (s : Finset κ) (e : κ → ι) (hm : ∀ x, 0 ≤ m x)
    (h1 : ∀ p ∈ s, ∀ x : EuclideanSpace ℝ ι, x (e p) ^ 2 ≤ m x)
    (h2 : ∀ x, 1 ≤ m x * orderGain x ^ 2) :
    HasDerivOrder m fun x : EuclideanSpace ℝ ι => ∑ p ∈ s, x (e p) ^ 2 := by
  refine sum s hm fun p hp => ?_
  have h3 : HasDerivOrder (fun x => √(m x)) fun x : EuclideanSpace ℝ ι => x (e p) :=
    coordinate (e p) (fun x => Real.abs_le_sqrt (h1 p hp x)) fun x => by
      rw [← Real.sqrt_sq (orderGain_pos x).le, ← Real.sqrt_mul (hm x)]
      exact Real.one_le_sqrt.2 (h2 x)
  have h4 := h3.mul h3
  simp only [← pow_two] at h4
  exact h4.mono zero_le_one fun x => by rw [Real.sq_sqrt (hm x), one_mul]

/-- The function `1 + |x|²`. -/
lemma one_add_sq : HasDerivOrder (fun x : EuclideanSpace ℝ ι => 1 + ‖x‖ ^ 2)
    fun x => 1 + ‖x‖ ^ 2 := by
  have h0 : ∀ x : EuclideanSpace ℝ ι, 1 ≤ 1 + ‖x‖ ^ 2 := fun x => by nlinarith [norm_nonneg x]
  have h1 : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 = ∑ p, x p ^ 2 := fun x => by
    simp [EuclideanSpace.norm_sq_eq]
  have h2 := sum_sq (m := fun x : EuclideanSpace ℝ ι => 1 + ‖x‖ ^ 2) Finset.univ id
    (fun x => zero_le_one.trans (h0 x)) (fun p _ x => ?_) fun x => ?_
  · simp only [id, ← h1] at h2
    exact (const 1 fun x => by simp).add h2
  · have := Finset.single_le_sum (f := fun p => x p ^ 2) (fun p _ => sq_nonneg _)
      (Finset.mem_univ p)
    simp only [id]
    linarith [h1 x]
  · have h3 := zero_lt_one.trans_le (h0 x)
    have h4 : orderGain x ^ 2 = (1 + ‖x‖ ^ 2) ^ (-(2 / 3) : ℝ) := by
      rw [orderGain, ← Real.rpow_mul_natCast h3.le]
      norm_num
    have h5 := Real.one_le_rpow (h0 x) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h6 := Real.rpow_add h3 1 (-(2 / 3) : ℝ)
    rw [Real.rpow_one] at h6
    rw [h4, ← h6]
    norm_num
    exact h5

end HasDerivOrder

end MolecularGround
