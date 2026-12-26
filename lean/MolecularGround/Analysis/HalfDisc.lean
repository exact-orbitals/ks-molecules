module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exponential decay on a half-disc

A holomorphic function on the right half-plane that decays exponentially in all directions is zero.
Here is the quantitative form for a half-disc of radius `L`: on the real axis the function is
smaller than its bound by a factor `e^{-N(x-1)}`, where `N` grows like `log L`
(`norm_le_of_halfDisc`). The same holds if the half-plane is replaced by the smaller region
`|κ|^b < Re κ` with `b < 1` (`exists_norm_le_of_curved`).
-/

open Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- The size of the comparison function `exp(Nz - a z log z)` on the half-plane. -/
lemma norm_exp_mul_log_le {a N : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (N * z - a * (z * Complex.log z))‖ ≤
      Real.exp (z.re * (N - a * Real.log ‖z‖) + a * (Real.pi / 2) * ‖z‖) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : z.im * z.arg ≤ Real.pi / 2 * ‖z‖ := by
    calc z.im * z.arg ≤ |z.im| * |z.arg| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ‖z‖ * (Real.pi / 2) := mul_le_mul (Complex.abs_im_le_norm z)
          (Complex.abs_arg_le_pi_div_two_iff.2 hz) (abs_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have h2 : (N * z - a * (z * Complex.log z) : ℂ).re =
      z.re * (N - a * Real.log ‖z‖) + a * (z.im * z.arg) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.log_re, Complex.log_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  rw [h2, mul_assoc a]
  gcongr

/-- **Comparison on a half-disc.** -/
theorem norm_le_of_halfDisc {f : ℂ → ℂ} {C c L N : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hNL : N ≤ 2 * c / Real.pi * Real.log L)
    (hf : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖z‖ ≤ L → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖z‖ ≤ L → ‖f z‖ ≤ C * Real.exp (-c * ‖z‖))
    {x : ℝ} (hx : 1 < x) (hxL : x < L) :
    ‖f x‖ ≤ C * Real.exp (-N * (x - 1) + 2 * c / Real.pi * (x * Real.log x)) := by
  have hπ := Real.pi_pos
  set a := 2 * c / Real.pi with ha
  have ha0 : 0 ≤ a := by positivity
  have haπ : a * (Real.pi / 2) = c := by rw [ha]; field_simp
  set U : Set ℂ := {z | 0 < z.re ∧ 1 < ‖z‖ ∧ ‖z‖ < L} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hUc : closure U ⊆ {z | 0 ≤ z.re ∧ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ L} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)))
  have hUb : Bornology.IsBounded U := (Metric.isBounded_ball (x := (0 : ℂ)) (r := L)).subset
    fun z hz => by simpa using hz.2.2
  set g : ℂ → ℂ := fun z => f z * Complex.exp (N * z - a * (z * Complex.log z)) with hg
  have hslit : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → z ∈ Complex.slitPlane := by
    intro z hz hz1
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    have h1 : z = 0 := Complex.ext (le_antisymm h.1 hz) h.2
    rw [h1, norm_zero] at hz1
    linarith
  have hgd : DiffContOnCl ℂ g U := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    obtain ⟨h1, h2, h3⟩ := hUc hz
    refine ((hf z h1 h2 h3).mul (DifferentiableAt.cexp ?_)).differentiableWithinAt
    exact (differentiableAt_id.const_mul _).sub
      ((differentiableAt_id.mul (Complex.differentiableAt_log (hslit z h1 h2))).const_mul _)
  have hgb : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖z‖ ≤ L →
      ‖g z‖ ≤ C * Real.exp (z.re * (N - a * Real.log ‖z‖)) := by
    intro z h1 h2 h3
    calc ‖g z‖ ≤ C * Real.exp (-c * ‖z‖) *
          Real.exp (z.re * (N - a * Real.log ‖z‖) + a * (Real.pi / 2) * ‖z‖) := by
          rw [hg]
          simp only [norm_mul]
          exact mul_le_mul (hb z h1 h2 h3) (norm_exp_mul_log_le ha0 h1) (norm_nonneg _)
            (by positivity)
      _ = _ := by
          rw [mul_assoc, ← Real.exp_add, haπ]
          congr 2
          ring
  have hfr : ∀ z ∈ frontier U, ‖g z‖ ≤ C * Real.exp N := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hUc hz.1
    refine (hgb z h1 h2 h3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    rcases h1.eq_or_lt with h4 | h4
    · rw [← h4, zero_mul]
      exact hN
    rcases h2.eq_or_lt with h5 | h5
    · rw [← h5, Real.log_one, mul_zero, sub_zero]
      have h6 := (Complex.abs_re_le_norm z).trans h5.symm.le
      rw [abs_of_nonneg h1] at h6
      nlinarith
    rcases h3.eq_or_lt with h6 | h6
    · rw [h6]
      nlinarith
    · exact absurd (show z ∈ interior U by rw [hUo.interior_eq]; exact ⟨h4, h5, h6⟩) hz.2
  have hxU : (x : ℂ) ∈ U := by
    refine ⟨by simp; linarith, ?_, ?_⟩ <;>
      rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h7 := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hgd hfr (subset_closure hxU)
  have h8 : ‖Complex.exp (N * x - a * (x * Complex.log x))‖ =
      Real.exp (N * x - a * (x * Real.log x)) := by
    rw [← Complex.ofReal_log (by linarith)]
    norm_cast
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  rw [hg] at h7
  simp only [norm_mul] at h7
  rw [h8] at h7
  calc ‖f x‖ = ‖f x‖ * Real.exp (N * x - a * (x * Real.log x)) *
        Real.exp (-(N * x - a * (x * Real.log x))) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ C * Real.exp N * Real.exp (-(N * x - a * (x * Real.log x))) := by gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ## The region `|κ|^b < Re κ` -/

/-- The real part of a power on the half-plane. -/
lemma cos_mul_rpow_le_re_cpow {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : 0 ≤ z.re)
    (hz0 : z ≠ 0) : Real.cos (a * (Real.pi / 2)) * ‖z‖ ^ a ≤ (z ^ (a : ℂ)).re := by
  have h1 : |z.arg * a| ≤ a * (Real.pi / 2) := by
    rw [abs_mul, abs_of_nonneg ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi_div_two_iff.2 hz) ha
  have h2 : a * (Real.pi / 2) ≤ Real.pi := by nlinarith [Real.pi_pos]
  have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h2 h1
  rw [Real.cos_abs] at h3
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.log_re, Complex.log_im, ← Real.rpow_def_of_pos (norm_pos_iff.2 hz0), mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (norm_nonneg _) _)

/-- The map `z ↦ z + z^a` takes the half-plane, outside a disc, into the region `|κ|^b < Re κ`. -/
lemma exists_add_cpow_mem {a b W : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha1 : a < 1) :
    ∃ S ≥ 1, ∀ z : ℂ, 0 ≤ z.re → S ≤ ‖z‖ →
      W < ‖z + z ^ (a : ℂ)‖ ∧ ‖z + z ^ (a : ℂ)‖ ^ b < (z + z ^ (a : ℂ)).re ∧
        ‖z‖ / 2 ≤ ‖z + z ^ (a : ℂ)‖ ∧ ‖z + z ^ (a : ℂ)‖ ≤ 2 * ‖z‖ := by
  have ha : 0 < a := hb.trans_lt hba
  have hπ := Real.pi_pos
  set c := Real.cos (a * (Real.pi / 2)) with hc
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  obtain ⟨S, hS⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (sub_pos.2 ha1)).eventually_ge_atTop
    2).and (((tendsto_rpow_atTop (sub_pos.2 hba)).eventually_gt_atTop (2 ^ b / c)).and
      ((eventually_gt_atTop (2 * W)).and (eventually_ge_atTop (1 : ℝ)))))
  refine ⟨max S 1, le_max_right _ _, fun z hz hzS => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hS ‖z‖ ((le_max_left _ _).trans hzS)
  have h0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 h0
  have hn : ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := Complex.norm_cpow_real _ _
  have h5 : ‖z‖ ^ a ≤ ‖z‖ / 2 := by
    rw [Real.rpow_sub h0, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos h0 a)] at h1
    linarith
  have h6 : ‖z‖ / 2 ≤ ‖z + z ^ (a : ℂ)‖ := by
    have h7 := norm_sub_norm_le z (-(z ^ (a : ℂ)))
    rw [norm_neg, sub_neg_eq_add, hn] at h7
    linarith
  have h7 : ‖z + z ^ (a : ℂ)‖ ≤ 2 * ‖z‖ := by
    have h8 := norm_add_le z (z ^ (a : ℂ))
    rw [hn] at h8
    linarith
  refine ⟨by linarith, ?_, h6, h7⟩
  have h8 : (2 * ‖z‖) ^ b < c * ‖z‖ ^ a := by
    rw [Real.mul_rpow two_pos.le h0.le]
    rw [Real.rpow_sub h0, lt_div_iff₀ (Real.rpow_pos_of_pos h0 b), div_mul_eq_mul_div,
      div_lt_iff₀ hc0] at h2
    linarith
  calc ‖z + z ^ (a : ℂ)‖ ^ b ≤ (2 * ‖z‖) ^ b := Real.rpow_le_rpow (norm_nonneg _) h7 hb
    _ < c * ‖z‖ ^ a := h8
    _ ≤ (z ^ (a : ℂ)).re := cos_mul_rpow_le_re_cpow ha.le ha1.le hz hz0
    _ ≤ (z + z ^ (a : ℂ)).re := by rw [Complex.add_re]; linarith

/-- **Decay on the real axis.** Let `f` be holomorphic for `W < |κ| < L` and `|κ|^b < Re κ`, with
the bound `C exp(-c|κ| + M Re κ)`. Then on the real axis the bound improves by a power of `L` whose
exponent is proportional to `x`. -/
theorem exists_norm_le_of_curved {b c W : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hc : 0 < c) :
    ∃ X ≥ 1, ∃ B : ℝ → ℝ, ∀ x ≥ X, ∀ L ≥ B x, ∀ C ≥ 0, ∀ M : ℝ, ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f {κ | W < ‖κ‖ ∧ ‖κ‖ < L ∧ ‖κ‖ ^ b < κ.re} →
      (∀ κ : ℂ, W < ‖κ‖ → ‖κ‖ < L → ‖κ‖ ^ b < κ.re →
        ‖f κ‖ ≤ C * Real.exp (-c * ‖κ‖ + M * κ.re)) →
      ‖f x‖ ≤ C * Real.exp (M * x - c / (4 * Real.pi) * x * Real.log L + B x) := by
  have hπ := Real.pi_pos
  set a := (1 + b) / 2 with ha
  have hba : b < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  have ha0 : 0 < a := hb.trans_lt hba
  obtain ⟨S, hS1, hS⟩ := exists_add_cpow_mem (W := W) hb hba ha1
  have hS0 : 0 < S := by linarith
  have h1 : ∀ x : ℝ, 1 ≤ x → 0 ≤ c * S / Real.pi * (x * Real.log x) := fun x hx =>
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (Real.log_nonneg hx))
  refine ⟨4 * S, by linarith, fun x => 4 * S * (x + 1) + c * S / Real.pi * (x * Real.log x) +
    c / (4 * Real.pi) * x * Real.log (4 * S), fun x hx L hL C hC M f hf hfb => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlogS : 0 ≤ Real.log (4 * S) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ c / (4 * Real.pi) * x * Real.log (4 * S) := by positivity
  have hLx : 4 * S * (x + 1) ≤ L := by linarith [h1 x (by linarith)]
  have hL0 : 0 < L := by nlinarith
  -- The point `v` with `v + v^a = x`.
  obtain ⟨v, hv, hvx⟩ : ∃ v ∈ Set.Icc (x / 2) x, v + v ^ a = x := by
    have h3 : ContinuousOn (fun v : ℝ => v + v ^ a) (Set.Icc (x / 2) x) :=
      continuousOn_id.add (continuousOn_id.rpow_const fun _ _ => .inr ha0.le)
    refine intermediate_value_Icc (by linarith) h3 ⟨?_, ?_⟩
    · have h4 := (hS ((x / 2 : ℝ) : ℂ) (by simp; linarith)
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)).2.2.2
      rw [← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_add, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ x / 2)] at h4
      exact (le_abs_self _).trans (h4.trans (by linarith))
    · linarith [Real.rpow_nonneg hx0.le a]
  set m : ℂ → ℂ := fun z => (S : ℂ) * z + ((S : ℂ) * z) ^ (a : ℂ) with hm
  have hSz : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → 0 ≤ ((S : ℂ) * z).re ∧ ‖(S : ℂ) * z‖ = S * ‖z‖ ∧
      S ≤ ‖(S : ℂ) * z‖ := by
    intro z hz hz1
    have h3 : ‖(S : ℂ) * z‖ = S * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS0.le]
    exact ⟨by rw [Complex.re_ofReal_mul]; positivity, h3, by rw [h3]; nlinarith⟩
  have hmem : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖z‖ ≤ L / (4 * S) →
      W < ‖m z‖ ∧ ‖m z‖ < L ∧ ‖m z‖ ^ b < (m z).re ∧ S / 2 * ‖z‖ ≤ ‖m z‖ := by
    intro z hz hz1 hz2
    obtain ⟨h3, h4, h5⟩ := hSz z hz hz1
    obtain ⟨h6, h7, h8, h9⟩ := hS _ h3 h5
    rw [h4] at h8 h9
    rw [le_div_iff₀ (by positivity)] at hz2
    exact ⟨h6, by nlinarith, h7, by linarith⟩
  have hopen : IsOpen {κ : ℂ | W < ‖κ‖ ∧ ‖κ‖ < L ∧ ‖κ‖ ^ b < κ.re} :=
    (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm
      continuous_const).inter (isOpen_lt (continuous_norm.rpow_const fun _ => .inr hb)
        Complex.continuous_re))
  have hlogL : Real.log (L / (4 * S)) = Real.log L - Real.log (4 * S) :=
    Real.log_div hL0.ne' (by positivity)
  have hvS : 2 ≤ v / S := by rw [le_div_iff₀ hS0]; linarith [hv.1]
  have hvL : v / S < L / (4 * S) := by
    rw [div_lt_div_iff₀ hS0 (by positivity)]
    nlinarith [hv.2]
  have hL1 : 0 ≤ Real.log (L / (4 * S)) := Real.log_nonneg (by linarith)
  have key := norm_le_of_halfDisc (f := fun z => f (m z) * Complex.exp (-(M * m z)))
    (C := C) (c := c * S / 2) (L := L / (4 * S))
    (N := 2 * (c * S / 2) / Real.pi * Real.log (L / (4 * S))) hC (by positivity) (by positivity)
    le_rfl ?_ ?_ (x := v / S) (by linarith) hvL
  · have h3 : m ((v / S : ℝ) : ℂ) = x := by
      rw [hm]
      simp only
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hS0.ne', ← Complex.ofReal_cpow
        (by linarith [hv.1]), ← Complex.ofReal_add, hvx]
    simp only [h3, norm_mul] at key
    have h4 : ‖Complex.exp (-(M * x))‖ = Real.exp (-(M * x)) := by
      norm_cast
      exact Real.norm_of_nonneg (Real.exp_pos _).le
    rw [h4] at key
    have h5 : v / S * Real.log (v / S) ≤ x * Real.log x := by
      have h6 : v / S ≤ x := (div_le_self (by linarith [hv.1]) hS1).trans hv.2
      exact mul_le_mul h6 (Real.log_le_log (by linarith) h6) (Real.log_nonneg (by linarith))
        hx0.le
    have h6 : x / (4 * S) ≤ v / S - 1 := by
      have h7 : x / (4 * S) = x / 2 / S / 2 := by field_simp; norm_num
      have h8 : x / 2 / S ≤ v / S := div_le_div_of_nonneg_right hv.1 hS0.le
      linarith
    calc ‖f x‖ = ‖f x‖ * Real.exp (-(M * x)) * Real.exp (M * x) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-(2 * (c * S / 2) / Real.pi * Real.log (L / (4 * S))) * (v / S - 1) +
          2 * (c * S / 2) / Real.pi * (v / S * Real.log (v / S))) * Real.exp (M * x) := by gcongr
      _ = C * Real.exp (-(c * S / Real.pi * Real.log (L / (4 * S)) * (v / S - 1)) +
          c * S / Real.pi * (v / S * Real.log (v / S)) + M * x) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
          have h7 : c * S / Real.pi * Real.log (L / (4 * S)) * (x / (4 * S)) ≤
              c * S / Real.pi * Real.log (L / (4 * S)) * (v / S - 1) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
          have h8 : c * S / Real.pi * Real.log (L / (4 * S)) * (x / (4 * S)) =
              c / (4 * Real.pi) * x * Real.log L - c / (4 * Real.pi) * x * Real.log (4 * S) := by
            rw [hlogL]
            field_simp
          have h9 : c * S / Real.pi * (v / S * Real.log (v / S)) ≤
              c * S / Real.pi * (x * Real.log x) := mul_le_mul_of_nonneg_left h5 (by positivity)
          have h10 : 0 ≤ 4 * S * (x + 1) := by positivity
          linarith
  · intro z hz hz1 hz2
    obtain ⟨h3, h4, h5, h6⟩ := hmem z hz hz1 hz2
    have h7 : (S : ℂ) * z ∈ Complex.slitPlane := by
      obtain ⟨h8, -, h9⟩ := hSz z hz hz1
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      have h10 : (S : ℂ) * z = 0 := Complex.ext (le_antisymm h.1 h8) h.2
      rw [h10, norm_zero] at h9
      linarith
    have h8 : DifferentiableAt ℂ (fun z : ℂ => (S : ℂ) * z) z := differentiableAt_id.const_mul _
    have h9 : DifferentiableAt ℂ m z := h8.add (h8.cpow_const h7)
    exact ((hf.differentiableAt (hopen.mem_nhds ⟨h3, h4, h5⟩)).comp z h9).mul
      ((h9.const_mul _).neg.cexp)
  · intro z hz hz1 hz2
    obtain ⟨h3, h4, h5, h6⟩ := hmem z hz hz1 hz2
    have h7 : ‖Complex.exp (-(M * m z))‖ = Real.exp (-(M * (m z).re)) := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
    rw [norm_mul, h7]
    calc ‖f (m z)‖ * Real.exp (-(M * (m z).re)) ≤
        C * Real.exp (-c * ‖m z‖ + M * (m z).re) * Real.exp (-(M * (m z).re)) := by
          gcongr
          exact hfb _ h3 h4 h5
      _ = C * Real.exp (-c * ‖m z‖) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
          nlinarith

end MolecularGround
