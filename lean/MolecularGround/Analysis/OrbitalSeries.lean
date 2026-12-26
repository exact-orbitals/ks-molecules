module

public import MolecularGround.Analysis.Factors

/-!
# Tails of orthogonal series

Let the vectors `v i` be orthonormal or zero. `tailMap v S` removes the components along `v i` for
`i ∈ S`. If the coordinates `⟪v i, Y x⟫` of a function `Y` in `L²` give its length at almost every
`x`, then the tails of `Y` tend to zero in `L²` (`tendsto_integral_tailMap`), and integrals of inner
products are sums over the coordinates (`hasSum_integral_inner`).

For the factor `U` of a density matrix with gradient `G`, the coordinates of `U` and of `G` are the
orbitals and their gradients. The length of `G` is the sum of these coordinates, because its
integral is at most the kinetic energy (`IsFactor.hasSum_gradient`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ℕ → H} {P : ℕ → Prop}
  [DecidablePred P]

/-- The part of a vector without its components along `v i` for `i ∈ S`. -/
def tailMap (v : ℕ → H) (S : Finset ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ∑ i ∈ S, (innerSL ℝ (v i)).smulRight (v i)

lemma tailMap_apply (S : Finset ℕ) (y : H) :
    tailMap v S y = y - ∑ i ∈ S, ⟪v i, y⟫_ℝ • v i := by
  simp [tailMap]

section Vectors

variable (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0)

include hv

lemma inner_tailMap (S : Finset ℕ) (y z : H) :
    ⟪tailMap v S y, tailMap v S z⟫_ℝ = ⟪y, z⟫_ℝ - ∑ i ∈ S, ⟪v i, y⟫_ℝ * ⟪v i, z⟫_ℝ := by
  have h0 : ∀ i, ¬P i → v i = 0 := fun i hi => by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hv, ite_eq_right fun h => hi h.2]
  have h1 : ∀ i ∈ S, ⟪v i, tailMap v S z⟫_ℝ = 0 := fun i hi => by
    rw [tailMap_apply, inner_sub_right, inner_sum,
      Finset.sum_eq_single i (fun j _ hj => by
        rw [real_inner_smul_right, hv, ite_eq_right fun h => hj h.1.symm, mul_zero])
        fun h => (h hi).elim, real_inner_smul_right, hv]
    by_cases hP : P i
    · simp [hP]
    · simp [h0 i hP]
  calc _ = ⟪y, tailMap v S z⟫_ℝ := by
        rw [tailMap_apply S y, inner_sub_left, sum_inner, Finset.sum_eq_zero fun i hi => by
          rw [real_inner_smul_left, h1 i hi, mul_zero], sub_zero]
    _ = _ := by
        rw [tailMap_apply, inner_sub_right, inner_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [real_inner_smul_right, real_inner_comm (v i) y, mul_comm]

lemma norm_sq_tailMap (S : Finset ℕ) (y : H) :
    ‖tailMap v S y‖ ^ 2 = ‖y‖ ^ 2 - ∑ i ∈ S, ⟪v i, y⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_tailMap hv, real_inner_self_eq_norm_sq]
  simp only [sq]

lemma sum_sq_le_norm_sq (S : Finset ℕ) (y : H) : ∑ i ∈ S, ⟪v i, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 := norm_sq_tailMap hv S y
  linarith [sq_nonneg ‖tailMap v S y‖]

lemma norm_tailMap_le (S : Finset ℕ) (y : H) : ‖tailMap v S y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [norm_sq_tailMap hv]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ S) => sq_nonneg ⟪v i, y⟫_ℝ]

end Vectors

section Functions

variable {α : Type*} [MeasureSpace α] {Y Z : α → H}

/-- The coordinates of `Y` give its length at almost every point. -/
def IsSeries (v : ℕ → H) (Y : α → H) : Prop :=
  ∀ᵐ x, HasSum (fun i => ⟪v i, Y x⟫_ℝ ^ 2) (‖Y x‖ ^ 2)

lemma IsSeries.smul (h : IsSeries v Y) (a : α → ℝ) : IsSeries v fun x => a x • Y x :=
  h.mono fun x hx => by
    simpa only [real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      hx.mul_left (a x ^ 2)

variable (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0)

include hv

/-- The tails tend to zero in `L²`. -/
lemma tendsto_integral_tailMap (hY : MemLp Y 2 volume) (h : IsSeries v Y) :
    Tendsto (fun S => ∫ x, ‖tailMap v S (Y x)‖ ^ 2) atTop (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Y x‖ ^ 2)
    (Eventually.of_forall fun S =>
      (((tailMap v S).continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable).norm.pow 2))
    (Eventually.of_forall fun S => ae_of_all _ fun x => ?_)
    (hY.integrable_norm_pow two_ne_zero) (h.mono fun x hx => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_tailMap_le hv S (Y x)
  · simp only [norm_sq_tailMap hv]
    have h1 := (tendsto_const_nhds (x := ‖Y x‖ ^ 2)).sub hx
    rwa [sub_self] at h1

/-- Integrals of inner products are sums over the coordinates. -/
lemma hasSum_integral_inner (hY : MemLp Y 2 volume) (hZ : MemLp Z 2 volume) (h : IsSeries v Y)
    (h' : IsSeries v Z) :
    HasSum (fun i => ∫ x, ⟪v i, Y x⟫_ℝ * ⟪v i, Z x⟫_ℝ) (∫ x, ⟪Y x, Z x⟫_ℝ) := by
  have hc : ∀ i, Integrable fun x => ⟪v i, Y x⟫_ℝ * ⟪v i, Z x⟫_ℝ := fun i =>
    (hY.const_inner (v i)).integrable_mul (hZ.const_inner (v i))
  have hL : ∀ (S : Finset ℕ) {Y : α → H}, MemLp Y 2 volume →
      MemLp (fun x => tailMap v S (Y x)) 2 volume := fun S _ hY => (tailMap v S).comp_memLp' hY
  have h1 : ∀ S : Finset ℕ, ∑ i ∈ S, ∫ x, ⟪v i, Y x⟫_ℝ * ⟪v i, Z x⟫_ℝ =
      (∫ x, ⟪Y x, Z x⟫_ℝ) - ∫ x, ⟪tailMap v S (Y x), tailMap v S (Z x)⟫_ℝ := fun S => by
    simp only [inner_tailMap hv]
    rw [integral_sub (integrable_inner_of_memLp hY hZ) (integrable_finsetSum _ fun i _ => hc i),
      integral_finsetSum _ fun i _ => hc i, sub_sub_cancel]
  have h2 : Tendsto (fun S => ∫ x, ⟪tailMap v S (Y x), tailMap v S (Z x)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun S => ?_) (by
      simpa using (tendsto_integral_tailMap hv hY h).add (tendsto_integral_tailMap hv hZ h'))
    have i1 := (hL S hY).integrable_norm_pow two_ne_zero
    have i2 := (hL S hZ).integrable_norm_pow two_ne_zero
    rw [← integral_add i1 i2]
    refine norm_integral_le_of_norm_le (i1.add i2) (ae_of_all _ fun x => ?_)
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    nlinarith [sq_nonneg (‖tailMap v S (Y x)‖ - ‖tailMap v S (Z x)‖),
      sq_nonneg ‖tailMap v S (Y x)‖, sq_nonneg ‖tailMap v S (Z x)‖]
  simp only [HasSum, SummationFilter.unconditional_filter, h1]
  simpa using tendsto_const_nhds.sub h2

omit hv in
/-- Almost everywhere the tails tend to zero. -/
lemma IsSeries.tendsto_tailMap (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0)
    (h : IsSeries v Y) : ∀ᵐ x, Tendsto (fun S => ‖tailMap v S (Y x)‖) atTop (𝓝 0) := by
  filter_upwards [h] with x hx
  have h1 : Tendsto (fun S => ‖tailMap v S (Y x)‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_sq_tailMap hv]
    rw [← sub_self (‖Y x‖ ^ 2)]
    exact tendsto_const_nhds.sub hx
  simpa using h1.sqrt

/-- Integrals of inner products with a series. -/
lemma hasSum_integral_mul_inner (h : IsSeries v Y) {k : α → ℝ}
    (hk : AEStronglyMeasurable k volume) (hY : AEStronglyMeasurable Y volume)
    (hZ : AEStronglyMeasurable Z volume) (hi : Integrable fun x => k x * (‖Z x‖ * ‖Y x‖)) :
    HasSum (fun i => ∫ x, k x * (⟪v i, Z x⟫_ℝ * ⟪v i, Y x⟫_ℝ)) (∫ x, k x * ⟪Z x, Y x⟫_ℝ) := by
  have hb : ∀ {f : α → ℝ}, AEStronglyMeasurable f volume → (∀ x, |f x| ≤ ‖Z x‖ * ‖Y x‖) →
      Integrable fun x => k x * f x := fun hf h1 => hi.mono (hk.mul hf) (ae_of_all _ fun x => by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z x‖ * ‖Y x‖)]
    exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _))
  have hvi : ∀ i, ‖v i‖ ≤ 1 := fun i => by
    have := hv i i
    rw [real_inner_self_eq_norm_sq] at this
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 (this.le.trans ?_)
    split_ifs <;> norm_num
  have hc : ∀ i, Integrable fun x => k x * (⟪v i, Z x⟫_ℝ * ⟪v i, Y x⟫_ℝ) := fun i =>
    hb ((aestronglyMeasurable_const.inner hZ).mul (aestronglyMeasurable_const.inner hY))
      fun x => by
        rw [abs_mul]
        have h1 : ∀ y, |⟪v i, y⟫_ℝ| ≤ ‖y‖ := fun y =>
          (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hvi i))
        exact mul_le_mul (h1 _) (h1 _) (abs_nonneg _) (norm_nonneg _)
  have hm : ∀ S : Finset ℕ, AEStronglyMeasurable
      (fun x => ⟪tailMap v S (Z x), tailMap v S (Y x)⟫_ℝ) volume := fun S =>
    ((tailMap v S).continuous.comp_aestronglyMeasurable hZ).inner
      ((tailMap v S).continuous.comp_aestronglyMeasurable hY)
  have ht : ∀ (S : Finset ℕ) y, ‖tailMap v S y‖ ≤ ‖y‖ := fun S y =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_tailMap_le hv S y)
  have h1 : ∀ S : Finset ℕ, ∑ i ∈ S, ∫ x, k x * (⟪v i, Z x⟫_ℝ * ⟪v i, Y x⟫_ℝ) =
      (∫ x, k x * ⟪Z x, Y x⟫_ℝ) - ∫ x, k x * ⟪tailMap v S (Z x), tailMap v S (Y x)⟫_ℝ := fun S => by
    rw [← integral_finsetSum _ fun i _ => hc i, eq_sub_iff_add_eq, ← integral_add
      (integrable_finsetSum _ fun i _ => hc i) (hb (hm S) fun x =>
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (ht S _) (ht S _) (norm_nonneg _)
          (norm_nonneg _)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_tailMap hv, ← Finset.mul_sum]
    ring
  have h2 : Tendsto (fun S => ∫ x, k x * ⟪tailMap v S (Z x), tailMap v S (Y x)⟫_ℝ) atTop
      (𝓝 0) := by
    have h3 := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (F := fun (S : Finset ℕ) x => k x * ⟪tailMap v S (Z x), tailMap v S (Y x)⟫_ℝ)
      (f := fun _ => (0 : ℝ)) (fun x => ‖k x * (‖Z x‖ * ‖Y x‖)‖)
      (Eventually.of_forall fun S => hk.mul (hm S)) (Eventually.of_forall fun S =>
        ae_of_all _ fun x => ?_) hi.norm ?_
    · simpa using h3
    · rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z x‖ * ‖Y x‖)]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (ht S _) (ht S _) (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
    · filter_upwards [h.tendsto_tailMap hv] with x hx
      have h4 := (hx.const_mul ‖Z x‖).const_mul ‖k x‖
      rw [mul_zero, mul_zero] at h4
      refine squeeze_zero_norm (fun S => ?_) h4
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ht S _) (norm_nonneg _))) (norm_nonneg _)
  simp only [HasSum, SummationFilter.unconditional_filter, h1]
  simpa using tendsto_const_nhds.sub h2

end Functions

section Gradient

variable (hv : ∀ i j, ⟪v i, v j⟫_ℝ = if i = j ∧ P i then 1 else 0)

include hv

/-- The coordinates of the gradient of a factor give its length, if the kinetic energy is the sum
over the coordinates. -/
lemma IsFactor.isSeries_gradient {U : R3 → H} {G : Fin 3 → R3 → H} {σ : R3 → ℝ} {T : ℝ}
    (h : IsFactor U G σ T)
    (hT : HasSum (fun i => 1 / 2 * ∫ x, ∑ a, ⟪v i, G a x⟫_ℝ ^ 2) T) (a : Fin 3) :
    IsSeries v (G a) := by
  have hG := h.gradient.memLp_gradient
  have hs : ∀ a x, Summable fun i => ⟪v i, G a x⟫_ℝ ^ 2 := fun a x =>
    summable_of_sum_le (fun i => sq_nonneg _) fun S => sum_sq_le_norm_sq hv S (G a x)
  have hle : ∀ a x, ∑' i, ⟪v i, G a x⟫_ℝ ^ 2 ≤ ‖G a x‖ ^ 2 := fun a x =>
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) fun S => sum_sq_le_norm_sq hv S (G a x)
  have i1 : ∀ i a, Integrable fun x => ⟪v i, G a x⟫_ℝ ^ 2 := fun i a =>
    ((hG a).const_inner (v i)).integrable_sq
  have i2 : ∀ a, Integrable fun x => ‖G a x‖ ^ 2 := fun a =>
    (hG a).integrable_norm_pow two_ne_zero
  have i3 : ∀ a, Integrable fun x => ∑' i, ⟪v i, G a x⟫_ℝ ^ 2 := fun a => by
    refine (i2 a).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k x => ∑ i ∈ Finset.range k, ⟪v i, G a x⟫_ℝ ^ 2)
      (fun k => (integrable_finsetSum _ fun i _ => i1 i a).aestronglyMeasurable)
      (ae_of_all _ fun x => (hs a x).hasSum.tendsto_sum_nat)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i => sq_nonneg _)]
    exact hle a x
  -- the integrals of the two sides are equal
  have h0 : ∀ i x, 0 ≤ ∑ a, ⟪v i, G a x⟫_ℝ ^ 2 := fun i x =>
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : HasSum (fun i => ∫ x, ∑ a, ⟪v i, G a x⟫_ℝ ^ 2)
      (∫ x, ∑' i, ∑ a, ⟪v i, G a x⟫_ℝ ^ 2) :=
    hasSum_integral_of_summable_integral_norm
      (fun i => integrable_finsetSum _ fun a _ => i1 i a) (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]
      simpa using hT.summable.mul_left 2)
  have h2 : ∀ x, ∑' i, ∑ a, ⟪v i, G a x⟫_ℝ ^ 2 = ∑ a, ∑' i, ⟪v i, G a x⟫_ℝ ^ 2 := fun x =>
    Summable.tsum_finsetSum fun a _ => hs a x
  have h3 : ∑ a, ∫ x, (‖G a x‖ ^ 2 - ∑' i, ⟪v i, G a x⟫_ℝ ^ 2) ≤ 0 := by
    simp only [h2] at h1
    rw [integral_finsetSum _ fun a _ => i3 a] at h1
    have h4 := (h1.mul_left (1 / 2)).unique hT
    simp only [integral_sub (i2 _) (i3 _), Finset.sum_sub_distrib]
    linarith [h.kinetic]
  have h5 : ∀ a, 0 ≤ ∫ x, (‖G a x‖ ^ 2 - ∑' i, ⟪v i, G a x⟫_ℝ ^ 2) := fun a =>
    integral_nonneg fun x => sub_nonneg.2 (hle a x)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h5 a).1
    (h3.antisymm (Finset.sum_nonneg fun a _ => h5 a)) a (Finset.mem_univ a)
  rw [integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.2 (hle a x)) ((i2 a).sub (i3 a))] at h6
  filter_upwards [h6] with x hx
  have h7 := (hs a x).hasSum
  rwa [← sub_eq_zero.1 hx] at h7

end Gradient

end MolecularGround
