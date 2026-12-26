module

public import MolecularGround.Analysis.PowerKernel
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# From a series at one level to a series at another level

A formal series `F = ∑ s^{k/2} (log s)ᵃ F_{k,a}` has the transforms `H(z, x)` of all orders `z`: the
rule `s^{-w} ↦ x^{w-1} / Γ(w)`, applied to `s^{-z} F`. A power `s^{n/2}` shifts `z` by `n/2`, and
`∂/∂s` becomes `z H(z+1) - x H(z)`. If `x` moves by `d`, then `H(z)` becomes `∑ₘ dᵐ/m! H(z-m)`. Here
`x` goes from `0` to `β` on a path with finitely many steps. At `x = β` the function `H` is
meromorphic in `z`, with poles at the numbers `n/2`.
-/

open Filter Topology Metric
open scoped Nat Real

@[expose] public noncomputable section

namespace MolecularGround

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- The operator `∂/∂s - β` on series `∑ s^{k/2} (log s)ᵃ F_{k,a}`. -/
def seriesDeriv {E : Type*} [AddCommGroup E] [Module ℂ E] (β : ℂ) (F : ℤ → ℕ → E) (k : ℤ)
    (a : ℕ) : E :=
  ((k : ℂ) / 2 + 1) • F (k + 2) a + ((a : ℂ) + 1) • F (k + 2) (a + 1) - β • F k a

/-- The operator `∂/∂s` on the transforms at the point `x`. -/
def orderDeriv (x : ℂ) (h : ℂ → E) (z : ℂ) : E := z • h (z + 1) - x • h z

/-! ### Growth -/

/-- `h (z - m)` is at most `C g(m)`, for `z ∈ S` in a ball. -/
def HasGrowth (S : Set ℂ) (g : ℕ → ℝ) (h : ℂ → E) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ z ∈ S, ‖z‖ ≤ R → ∀ m : ℕ, ‖h (z - m)‖ ≤ C * g m

namespace HasGrowth

variable {S : Set ℂ} {g : ℕ → ℝ} {h h' : ℂ → E}

theorem map (hh : HasGrowth S g h) (T : E →L[ℂ] E') : HasGrowth S g fun z => T (h z) := fun R => by
  obtain ⟨C, hC⟩ := hh R
  refine ⟨‖T‖ * C, fun z hz hR m => (T.le_opNorm _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z hz hR m) (norm_nonneg _)

omit [NormedSpace ℂ E] in
theorem add (hh : HasGrowth S g h) (hh' : HasGrowth S g h') : HasGrowth S g (h + h') := fun R => by
  obtain ⟨C, hC⟩ := hh R
  obtain ⟨C', hC'⟩ := hh' R
  exact ⟨C + C', fun z hz hR m => (norm_add_le _ _).trans
    (by linarith [hC z hz hR m, hC' z hz hR m])⟩

omit [NormedSpace ℂ E] in
theorem mono {S' : Set ℂ} (hh : HasGrowth S g h) (hS : S' ⊆ S) : HasGrowth S' g h := fun R => by
  obtain ⟨C, hC⟩ := hh R
  exact ⟨C, fun z hz => hC z (hS hz)⟩

omit [NormedSpace ℂ E] in
theorem shift (hh : HasGrowth S g h) (n : ℤ) :
    HasGrowth {z | z - n / 2 ∈ S} g fun z => h (z - n / 2) := fun R => by
  obtain ⟨C, hC⟩ := hh (R + ‖(n : ℂ) / 2‖)
  refine ⟨C, fun z hz hR m => ?_⟩
  beta_reduce
  rw [sub_right_comm]
  exact hC _ hz ((norm_sub_le _ _).trans (by linarith)) m

theorem deriv (hh : HasGrowth S g h) (hS : ∀ z ∈ S, z + 1 ∈ S) {D : ℝ} (hg : ∀ m, 0 ≤ g m)
    (hD : ∀ m : ℕ, (m + 1) * g m ≤ D * g (m + 1)) (x : ℂ) :
    HasGrowth S g (orderDeriv x h) := fun R => by
  obtain ⟨C, hC⟩ := hh (R + 1)
  refine ⟨(|R| + 1) * (1 + |D|) * |C| + ‖x‖ * |C|, fun z hz hR m => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hR
  have hC' : ∀ z ∈ S, ‖z‖ ≤ R + 1 → ∀ m : ℕ, ‖h (z - m)‖ ≤ |C| * g m := fun z hz hR m =>
    (hC z hz hR m).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hg m))
  have h1 : ‖(z - m) • h (z - m + 1)‖ ≤ (|R| + 1) * (1 + |D|) * |C| * g m := by
    rw [norm_smul, abs_of_nonneg hR0]
    rcases m with _ | m
    · have := hC' (z + 1) (hS z hz) ((norm_add_le _ _).trans (by simpa using hR)) 0
      simp only [Nat.cast_zero, sub_zero] at this ⊢
      calc ‖z‖ * ‖h (z + 1)‖ ≤ (R + 1) * (|C| * g 0) := by gcongr; linarith
        _ ≤ (R + 1) * (1 + |D|) * |C| * g 0 := by
          have : 0 ≤ (R + 1) * |D| * (|C| * g 0) := by have := hg 0; positivity
          linarith
    · have h2 := hC' z hz (by linarith) m
      rw [show z - ((m + 1 : ℕ) : ℂ) + 1 = z - m by push_cast; ring]
      have h3 : ‖z - ((m + 1 : ℕ) : ℂ)‖ ≤ (R + 1) * (m + 1) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        push_cast
        nlinarith [mul_nonneg hR0 (Nat.cast_nonneg (α := ℝ) m)]
      calc ‖z - ((m + 1 : ℕ) : ℂ)‖ * ‖h (z - m)‖
          ≤ ((R + 1) * (m + 1)) * (|C| * g m) := by gcongr
        _ = (R + 1) * |C| * ((m + 1) * g m) := by ring
        _ ≤ (R + 1) * |C| * ((1 + |D|) * g (m + 1)) := by
          refine mul_le_mul_of_nonneg_left ((hD m).trans
            (mul_le_mul_of_nonneg_right ?_ (hg _))) (by positivity)
          linarith [le_abs_self D]
        _ = _ := by ring
  have h2 : ‖x • h (z - m)‖ ≤ ‖x‖ * |C| * g m := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC' z hz (by linarith) m) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)

end HasGrowth

/-! ### The transform along a path -/

/-- A path from `0` to `β`: first `start`, then `length` steps, then `last`, which is as long as
`start`. The number `radius` belongs to the points between. -/
structure JumpPath where
  start : ℂ
  step : ℂ
  length : ℕ
  last : ℂ
  radius : ℝ
  norm_last : ‖last‖ = ‖start‖
  start_ne : start ≠ 0
  radius_pos : 0 < radius
  norm_step : 2 * ‖step‖ ≤ radius

namespace JumpPath

variable (p : JumpPath)

/-- The point after `i` steps. -/
def point (i : ℕ) : ℂ := p.start + i * p.step

/-- The end of the path. -/
def endpoint : ℂ := p.point p.length + p.last

/-- The bound for the growth at the points of the path. -/
def growth (m : ℕ) : ℝ := m ! / p.radius ^ m

/-- The bound for the growth at the last point before the end. -/
def lastGrowth (m : ℕ) : ℝ := m ! / (‖p.start‖ ^ m * (m + 1) ^ 2)

theorem point_succ (i : ℕ) : p.point (i + 1) = p.point i + p.step := by
  simp only [point]
  push_cast
  ring

theorem growth_nonneg (m : ℕ) : 0 ≤ p.growth m := by
  have := p.radius_pos
  unfold growth
  positivity

theorem lastGrowth_nonneg (m : ℕ) : 0 ≤ p.lastGrowth m := by
  unfold lastGrowth
  positivity

theorem mul_growth (m : ℕ) : (m + 1) * p.growth m ≤ p.radius * p.growth (m + 1) := by
  have := p.radius_pos
  unfold growth
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  apply le_of_eq
  field_simp

theorem mul_lastGrowth (m : ℕ) :
    (m + 1) * p.lastGrowth m ≤ 4 * ‖p.start‖ * p.lastGrowth (m + 1) := by
  have h0 : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
  unfold lastGrowth
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((m : ℝ) + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc (m + 1) * (m ! : ℝ) * (‖p.start‖ ^ m * ‖p.start‖ * (m + 1 + 1) ^ 2)
      = (m + 1) * m ! * (‖p.start‖ ^ m * ‖p.start‖) * (m + 1 + 1) ^ 2 := by ring
    _ ≤ (m + 1) * m ! * (‖p.start‖ ^ m * ‖p.start‖) * (4 * (m + 1) ^ 2) := by gcongr
    _ = _ := by ring

end JumpPath

/-- The transforms `h i` of the series `F` at the points of the path, and `H` at its end. The
logarithms in `F` have powers below `A`. At the end the series converges for `Re z > c`, and
`H = B / sin(2πz)ᴺ` for all other `z`. -/
structure IsTransform (p : JumpPath) (F : ℤ → ℕ → E) (h : ℕ → ℂ → E) (H B : ℂ → E) (A N : ℕ)
    (c : ℝ) : Prop where
  bddAbove : ∃ K : ℤ, ∀ k > K, ∀ a, F k a = 0
  eq_zero_of_le : ∀ k, ∀ a ≥ A, F k a = 0
  growth : ∀ k : ℤ, ∃ C : ℝ, ∀ (m : ℕ) (a : ℕ), ‖F (k - 2 * m) a‖ ≤ C * m ! / (4 * ‖p.start‖) ^ m
  start : ∀ z : ℂ, HasSum (fun k : ℤ => ∑ a ∈ Finset.range A,
    powerKernel p.start a (z - k / 2) • F k a) (h 0 z)
  differentiable : ∀ i ≤ p.length, Differentiable ℂ (h i)
  hasGrowth : ∀ i ≤ p.length, HasGrowth Set.univ p.growth (h i)
  step : ∀ i < p.length, ∀ z, HasSum (fun m : ℕ => (p.step ^ m / m !) • h i (z - m)) (h (i + 1) z)
  hasLastGrowth : HasGrowth {z | c < z.re} p.lastGrowth (h p.length)
  last : ∀ z : ℂ, c < z.re →
    HasSum (fun m : ℕ => (p.last ^ m / m !) • h p.length (z - m)) (H z)
  differentiable_num : Differentiable ℂ B
  eq_num : ∀ z : ℂ, c < z.re ∨ Complex.sin (2 * π * z) ≠ 0 →
    Complex.sin (2 * π * z) ^ N • H z = B z

theorem hasSum_orderDeriv {d x z : ℂ} {h h' : ℂ → E}
    (h₀ : HasSum (fun m : ℕ => (d ^ m / m !) • h (z - m)) (h' z))
    (h₁ : HasSum (fun m : ℕ => (d ^ m / m !) • h (z + 1 - m)) (h' (z + 1))) :
    HasSum (fun m : ℕ => (d ^ m / m !) • orderDeriv x h (z - m)) (orderDeriv (x + d) h' z) := by
  have h2 : HasSum (fun m : ℕ => ((m : ℂ) * (d ^ m / m !)) • h (z + 1 - m)) (d • h' z) := by
    have h3 := (hasSum_nat_add_iff (f := fun m : ℕ => ((m : ℂ) * (d ^ m / m !)) • h (z + 1 - m))
      (g := d • h' z) 1).1 ?_
    · simpa using h3
    refine (h₀.const_smul d).congr_fun fun m => ?_
    rw [smul_smul, show z + 1 - ((m + 1 : ℕ) : ℂ) = z - m by push_cast; ring]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    field_simp
  have h3 := ((h₁.const_smul z).sub (h₀.const_smul x)).sub h2
  have h4 : orderDeriv (x + d) h' z = z • h' (z + 1) - x • h' z - d • h' z := by
    rw [orderDeriv, add_smul, sub_sub]
  rw [h4]
  refine h3.congr_fun fun m => ?_
  rw [orderDeriv, show z - (m : ℂ) + 1 = z + 1 - m by ring]
  module

theorem hasSum_seriesDeriv {x z : ℂ} (hx : x ≠ 0) {A : ℕ} {F : ℤ → ℕ → E} {h : ℂ → E}
    (hF : ∀ k, ∀ a ≥ A, F k a = 0)
    (hh : ∀ z : ℂ, HasSum (fun k : ℤ => ∑ a ∈ Finset.range A,
      powerKernel x a (z - k / 2) • F k a) (h z)) :
    HasSum (fun k : ℤ => ∑ a ∈ Finset.range A,
      powerKernel x a (z - k / 2) • seriesDeriv 0 F k a) (orderDeriv x h z) := by
  have h1 := ((hh (z + 1)).const_smul z).sub ((hh z).const_smul x)
  rw [← (Equiv.addRight (2 : ℤ)).hasSum_iff] at h1
  refine h1.congr_fun fun k => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have h2 : ∑ a ∈ Finset.range A, (a : ℂ) • powerKernel x (a - 1) (z - k / 2) • F (k + 2) a =
      ∑ a ∈ Finset.range A, ((a : ℂ) + 1) • powerKernel x a (z - k / 2) • F (k + 2) (a + 1) := by
    have h3 := Finset.sum_range_succ (fun a : ℕ =>
      (a : ℂ) • powerKernel x (a - 1) (z - k / 2) • F (k + 2) a) A
    rw [Finset.sum_range_succ', hF _ A le_rfl] at h3
    simpa using h3.symm
  have h4 : ∀ a, z • powerKernel x a (z + 1 - ((k + 2 : ℤ) : ℂ) / 2) • F (k + 2) a -
      x • powerKernel x a (z - ((k + 2 : ℤ) : ℂ) / 2) • F (k + 2) a =
      ((k : ℂ) / 2 + 1) • powerKernel x a (z - k / 2) • F (k + 2) a +
        (a : ℂ) • powerKernel x (a - 1) (z - k / 2) • F (k + 2) a := fun a => by
    have h5 := mul_powerKernel hx a (z - ((k + 2 : ℤ) : ℂ) / 2)
    have h6 : z - ((k + 2 : ℤ) : ℂ) / 2 + 1 = z - k / 2 := by push_cast; ring
    have h7 : z + 1 - ((k + 2 : ℤ) : ℂ) / 2 = z - k / 2 := by push_cast; ring
    rw [h6] at h5
    rw [h7]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    rw [h5]
    congr 1
    push_cast
    ring
  simp only [h4, Finset.sum_add_distrib, h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [seriesDeriv, zero_smul, sub_zero]
  module

/-- Two entire functions that agree on a half-plane are equal. -/
theorem eq_of_eq_halfPlane [CompleteSpace E] {f g : ℂ → E} {c : ℝ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ z : ℂ, c < z.re → f z = g z) : f = g := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((c + 1 : ℝ) : ℂ))
    (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show c < ((c + 1 : ℝ) : ℂ).re by simp)] with z hz using h z hz

namespace IsTransform

variable {p : JumpPath} {F F' : ℤ → ℕ → E} {h h' : ℕ → ℂ → E} {H H' B B' : ℂ → E} {A N A' N' : ℕ}
  {c c' : ℝ}

theorem map (hF : IsTransform p F h H B A N c) (T : E →L[ℂ] E') :
    IsTransform p (fun k a => T (F k a)) (fun i z => T (h i z)) (fun z => T (H z))
      (fun z => T (B z)) A N c where
  bddAbove := hF.bddAbove.imp fun K hK k hk a => by rw [hK k hk, map_zero]
  eq_zero_of_le k a ha := by rw [hF.eq_zero_of_le k a ha, map_zero]
  growth k := by
    obtain ⟨C, hC⟩ := hF.growth k
    refine ⟨‖T‖ * C, fun m a => (T.le_opNorm _).trans ?_⟩
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC m a) (norm_nonneg _)
  start z := by simpa using (hF.start z).mapL T
  differentiable i hi := T.differentiable.comp (hF.differentiable i hi)
  hasGrowth i hi := (hF.hasGrowth i hi).map T
  step i hi z := by simpa using (hF.step i hi z).mapL T
  hasLastGrowth := hF.hasLastGrowth.map T
  last z hz := by simpa using (hF.last z hz).mapL T
  differentiable_num := T.differentiable.comp hF.differentiable_num
  eq_num z hz := by rw [← map_smul, hF.eq_num z hz]

theorem mono (hF : IsTransform p F h H B A N c) (hA : A ≤ A') (hN : N ≤ N') (hc : c ≤ c') :
    IsTransform p F h H (fun z => Complex.sin (2 * π * z) ^ (N' - N) • B z) A' N' c' where
  bddAbove := hF.bddAbove
  eq_zero_of_le k a ha := hF.eq_zero_of_le k a (hA.trans ha)
  growth := hF.growth
  start z := by
    refine (hF.start z).congr_fun fun k => ?_
    refine (Finset.sum_subset (Finset.range_mono hA) fun a _ ha => ?_).symm
    rw [hF.eq_zero_of_le k a (by simpa using ha), smul_zero]
  differentiable := hF.differentiable
  hasGrowth := hF.hasGrowth
  step := hF.step
  hasLastGrowth := hF.hasLastGrowth.mono fun z hz => hc.trans_lt hz
  last z hz := hF.last z (hc.trans_lt hz)
  differentiable_num := by
    have := hF.differentiable_num
    fun_prop
  eq_num z hz := by
    rw [← hF.eq_num z (hz.imp_left hc.trans_lt), smul_smul, ← pow_add, Nat.sub_add_cancel hN]

theorem add (hF : IsTransform p F h H B A N c) (hF' : IsTransform p F' h' H' B' A N c) :
    IsTransform p (F + F') (h + h') (H + H') (B + B') A N c where
  bddAbove := by
    obtain ⟨K, hK⟩ := hF.bddAbove
    obtain ⟨K', hK'⟩ := hF'.bddAbove
    refine ⟨max K K', fun k hk a => ?_⟩
    simp [hK k (lt_of_le_of_lt (le_max_left _ _) hk), hK' k (lt_of_le_of_lt (le_max_right _ _) hk)]
  eq_zero_of_le k a ha := by simp [hF.eq_zero_of_le k a ha, hF'.eq_zero_of_le k a ha]
  growth k := by
    obtain ⟨C, hC⟩ := hF.growth k
    obtain ⟨C', hC'⟩ := hF'.growth k
    refine ⟨C + C', fun m a => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_div]
    exact add_le_add (hC m a) (hC' m a)
  start z := by simpa [smul_add, Finset.sum_add_distrib] using (hF.start z).add (hF'.start z)
  differentiable i hi := (hF.differentiable i hi).add (hF'.differentiable i hi)
  hasGrowth i hi := (hF.hasGrowth i hi).add (hF'.hasGrowth i hi)
  step i hi z := by simpa [smul_add] using (hF.step i hi z).add (hF'.step i hi z)
  hasLastGrowth := hF.hasLastGrowth.add hF'.hasLastGrowth
  last z hz := by simpa [smul_add] using (hF.last z hz).add (hF'.last z hz)
  differentiable_num := hF.differentiable_num.add hF'.differentiable_num
  eq_num z hz := by simp [smul_add, hF.eq_num z hz, hF'.eq_num z hz]

theorem deriv (hF : IsTransform p F h H B A N c) :
    IsTransform p (seriesDeriv 0 F) (fun i => orderDeriv (p.point i) (h i))
      (orderDeriv p.endpoint H) (orderDeriv p.endpoint B) A N c where
  bddAbove := by
    obtain ⟨K, hK⟩ := hF.bddAbove
    exact ⟨K, fun k hk a => by
      simp [seriesDeriv, hK (k + 2) (by omega)]⟩
  eq_zero_of_le k a ha := by
    simp [seriesDeriv, hF.eq_zero_of_le _ a ha, hF.eq_zero_of_le _ (a + 1) (by omega)]
  growth k := by
    obtain ⟨C, hC⟩ := hF.growth k
    obtain ⟨C', hC'⟩ := hF.growth (k + 2)
    have h0 : 0 < ‖p.start‖ := norm_pos_iff.2 p.start_ne
    have key : ∀ (j : ℤ) (a : ℕ) (t : ℝ), 0 ≤ t → (∀ a, ‖F (j + 2) a‖ ≤ t) →
        ‖seriesDeriv 0 F j a‖ ≤ (|(j : ℝ)| + 1 + (A + 1)) * t := fun j a t ht hj => by
      have h1 : ‖((j : ℂ) / 2 + 1) • F (j + 2) a‖ ≤ (|(j : ℝ)| + 1) * t := by
        rw [norm_smul]
        refine mul_le_mul ((norm_add_le _ _).trans ?_) (hj a) (norm_nonneg _) (by positivity)
        rw [norm_div, Complex.norm_intCast, norm_one, Complex.norm_ofNat]
        linarith [abs_nonneg (j : ℝ)]
      have h2 : ‖((a : ℂ) + 1) • F (j + 2) (a + 1)‖ ≤ (A + 1) * t := by
        rcases le_or_gt A (a + 1) with ha | ha
        · rw [hF.eq_zero_of_le _ _ ha, smul_zero, norm_zero]
          positivity
        rw [norm_smul]
        refine mul_le_mul ?_ (hj _) (norm_nonneg _) (by positivity)
        have : ‖(a : ℂ) + 1‖ = a + 1 := by exact_mod_cast Complex.norm_natCast (a + 1)
        rw [this]
        exact_mod_cast (by omega : a + 1 ≤ A + 1)
      rw [seriesDeriv, zero_smul, sub_zero, add_mul _ ((A : ℝ) + 1)]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    refine ⟨(|(k : ℝ)| + 1 + (A + 1)) * |C'| +
      (|(k : ℝ)| + 2 + (A + 1)) * |C| * (4 * ‖p.start‖) * 2, fun m a => ?_⟩
    rcases m with _ | m
    · have h1 := key k a |C'| (abs_nonneg _) fun a => by
        have := hC' 0 a
        simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
          pow_zero, div_one] at this
        exact this.trans (le_abs_self _)
      simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        pow_zero, div_one]
      have : 0 ≤ (|(k : ℝ)| + 2 + (A + 1)) * |C| * (4 * ‖p.start‖) * 2 := by positivity
      linarith
    · have h1 := key (k - 2 * (m + 1 : ℕ)) a (|C| * m ! / (4 * ‖p.start‖) ^ m) (by positivity)
        fun a => by
          rw [show k - 2 * ((m + 1 : ℕ) : ℤ) + 2 = k - 2 * m by push_cast; ring]
          refine (hC m a).trans ?_
          gcongr
          exact le_abs_self C
      refine h1.trans ?_
      have h2 : |((k - 2 * ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| + 1 + (A + 1) ≤
          (|(k : ℝ)| + 2 + (A + 1)) * 2 * (m + 1) := by
        push_cast
        have h3 := abs_sub (k : ℝ) (2 * (m + 1))
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m + 1))] at h3
        nlinarith [mul_nonneg (abs_nonneg (k : ℝ)) (Nat.cast_nonneg (α := ℝ) m),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) m),
          Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) A, abs_nonneg (k : ℝ)]
      calc _ ≤ (|(k : ℝ)| + 2 + (A + 1)) * 2 * (m + 1) * (|C| * m ! / (4 * ‖p.start‖) ^ m) := by
            gcongr
        _ = (|(k : ℝ)| + 2 + (A + 1)) * |C| * (4 * ‖p.start‖) * 2 * (m + 1) ! /
            (4 * ‖p.start‖) ^ (m + 1) := by
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          field_simp
        _ ≤ _ := by
          gcongr
          have : 0 ≤ (|(k : ℝ)| + 1 + (A + 1)) * |C'| := by positivity
          linarith
  start z := by
    have := hasSum_seriesDeriv (z := z) p.start_ne hF.eq_zero_of_le hF.start
    simpa [JumpPath.point] using this
  differentiable i hi := by
    have := hF.differentiable i hi
    unfold orderDeriv
    fun_prop
  hasGrowth i hi := (hF.hasGrowth i hi).deriv (fun _ _ => trivial) p.growth_nonneg p.mul_growth _
  step i hi z := by
    rw [p.point_succ]
    exact hasSum_orderDeriv (hF.step i hi z) (hF.step i hi (z + 1))
  hasLastGrowth := hF.hasLastGrowth.deriv (fun z hz => by
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hz ⊢
    linarith) p.lastGrowth_nonneg p.mul_lastGrowth _
  last z hz := hasSum_orderDeriv (hF.last z hz) (hF.last (z + 1) (by
    simp only [Complex.add_re, Complex.one_re]
    linarith))
  differentiable_num := by
    have := hF.differentiable_num
    unfold orderDeriv
    fun_prop
  eq_num z hz := by
    have h1 : Complex.sin (2 * π * (z + 1)) = Complex.sin (2 * π * z) := by
      rw [mul_add, mul_one, Complex.sin_add_two_pi]
    have h2 := hF.eq_num z hz
    have h3 := hF.eq_num (z + 1) (by
      rw [h1]
      refine hz.imp_left fun h => ?_
      simp only [Complex.add_re, Complex.one_re]
      linarith)
    rw [h1] at h3
    rw [orderDeriv, orderDeriv, ← h2, ← h3]
    module

theorem shift (hF : IsTransform p F h H B A N c) (n : ℤ) :
    IsTransform p (fun k => F (k - n)) (fun i z => h i (z - n / 2)) (fun z => H (z - n / 2))
      (fun z => (Complex.cos (n * π)) ^ N • B (z - n / 2)) A N (c + n / 2) where
  bddAbove := by
    obtain ⟨K, hK⟩ := hF.bddAbove
    exact ⟨K + n, fun k hk a => hK _ (by omega) a⟩
  eq_zero_of_le k a ha := hF.eq_zero_of_le _ a ha
  growth k := by
    obtain ⟨C, hC⟩ := hF.growth (k - n)
    refine ⟨C, fun m a => ?_⟩
    rw [sub_right_comm]
    exact hC m a
  start z := by
    have h1 := hF.start (z - n / 2)
    rw [← (Equiv.subRight n).hasSum_iff] at h1
    refine h1.congr_fun fun k => Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.subRight_apply]
    congr 2
    push_cast
    ring
  differentiable i hi := by
    have := hF.differentiable i hi
    fun_prop
  hasGrowth i hi := (hF.hasGrowth i hi).shift n
  step i hi z := by
    refine (hF.step i hi (z - n / 2)).congr_fun fun m => ?_
    rw [sub_right_comm]
  hasLastGrowth := (hF.hasLastGrowth.shift n).mono fun z hz => by
    have h1 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by simp
    simp only [Set.mem_ofPred_eq, Complex.sub_re, h1] at hz ⊢
    linarith
  last z hz := by
    have h1 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by simp
    refine (hF.last (z - n / 2) ?_).congr_fun fun m => ?_
    · rw [Complex.sub_re, h1]
      linarith
    · rw [sub_right_comm]
  differentiable_num := by
    have := hF.differentiable_num
    fun_prop
  eq_num z hz := by
    have h1 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by simp
    have h2 : Complex.sin (2 * π * (z - n / 2)) =
        Complex.cos (n * π) * Complex.sin (2 * π * z) := by
      rw [show 2 * (π : ℂ) * (z - n / 2) = 2 * π * z - n * π by ring, Complex.sin_sub,
        Complex.sin_int_mul_pi]
      ring
    have h3 : Complex.cos (n * π) * Complex.cos (n * π) = 1 := by
      have := Complex.sin_sq_add_cos_sq (n * π)
      rw [Complex.sin_int_mul_pi] at this
      linear_combination this
    have h4 := hF.eq_num (z - n / 2) (by
      refine hz.imp (fun h => ?_) fun h => ?_
      · rw [Complex.sub_re, h1]
        linarith
      · rw [h2]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one h3) h)
    rw [← h4, h2, smul_smul, mul_pow, ← mul_assoc, ← mul_pow, h3, one_pow, one_mul]

theorem eq_zero [CompleteSpace E] (hF : IsTransform p (0 : ℤ → ℕ → E) h H B A N c) {z : ℂ}
    (hz : Complex.sin (2 * π * z) ≠ 0) : H z = 0 := by
  have h1 : ∀ i ≤ p.length, h i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => funext fun z => (hF.start z).unique (by simp)
    | succ i ih => exact fun hi => funext fun z => (hF.step i hi z).unique (by
        simp [ih (Nat.le_of_succ_le hi)])
  have h2 : ∀ z : ℂ, c < z.re → B z = 0 := fun z hz => by
    have h3 : HasSum (fun m : ℕ => (p.last ^ m / m !) • h p.length (z - m)) 0 := by
      simp [h1 _ le_rfl]
    rw [← hF.eq_num z (Or.inl hz), (hF.last z hz).unique h3, smul_zero]
  have h3 : B = 0 := eq_of_eq_halfPlane hF.differentiable_num (differentiable_const 0) h2
  have h6 := hF.eq_num z (Or.inr hz)
  rw [h3] at h6
  exact (smul_eq_zero.1 h6).resolve_left (pow_ne_zero _ hz)

end IsTransform

/-- `H` is the transform of the series `F` at the end of the path. -/
def HasTransform (p : JumpPath) (F : ℤ → ℕ → E) (H : ℂ → E) : Prop :=
  ∃ h B A N c, IsTransform p F h H B A N c

namespace HasTransform

variable {p : JumpPath} {F F' : ℤ → ℕ → E} {H H' : ℂ → E}

theorem map (hF : HasTransform p F H) (T : E →L[ℂ] E') :
    HasTransform p (fun k a => T (F k a)) fun z => T (H z) := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  exact ⟨_, _, _, _, _, hF.map T⟩

theorem add (hF : HasTransform p F H) (hF' : HasTransform p F' H') :
    HasTransform p (F + F') (H + H') := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  obtain ⟨h', B', A', N', c', hF'⟩ := hF'
  exact ⟨_, _, _, _, _, (hF.mono (le_max_left A A') (le_max_left N N') (le_max_left c c')).add
    (hF'.mono (le_max_right A A') (le_max_right N N') (le_max_right c c'))⟩

theorem shift (hF : HasTransform p F H) (n : ℤ) :
    HasTransform p (fun k => F (k - n)) fun z => H (z - n / 2) := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  exact ⟨_, _, _, _, _, hF.shift n⟩

theorem deriv (hF : HasTransform p F H) :
    HasTransform p (seriesDeriv 0 F) (orderDeriv p.endpoint H) := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  exact ⟨_, _, _, _, _, hF.deriv⟩

theorem const_smul (hF : HasTransform p F H) (s : ℂ) : HasTransform p (s • F) (s • H) :=
  hF.map (s • ContinuousLinearMap.id ℂ E)

theorem zero : HasTransform p (0 : ℤ → ℕ → E) 0 := by
  refine ⟨0, 0, 0, 0, 0, ⟨0, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun k => ⟨0, fun m a => by simp⟩,
    fun z => by simp, fun i _ => differentiable_const _,
    fun i _ R => ⟨0, fun z _ _ m => by simp⟩, fun i _ z => by simp,
    fun R => ⟨0, fun z _ _ m => by simp⟩, fun z _ => by simp,
    differentiable_const _, fun z _ => by simp⟩

/-- The transform is unique away from the numbers `n/2`. -/
theorem eq_zero [CompleteSpace E] (hF : HasTransform p (0 : ℤ → ℕ → E) H) {z : ℂ}
    (hz : Complex.sin (2 * π * z) ≠ 0) : H z = 0 := by
  obtain ⟨h, B, A, N, c, hF⟩ := hF
  exact hF.eq_zero hz

end HasTransform

end MolecularGround
