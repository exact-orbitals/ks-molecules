module

public import MolecularGround.Fractional.TrimerPairCells

/-! Every fixed point in midpoint coordinates eventually belongs to its
physical pair cell, with the remaining site separated by order D. -/

open MeasureTheory Filter Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

variable {D : ℝ} (g : EquilateralTrimer D)

def pairMid := (1/2:ℝ) • (g.position 1 + g.position 2)

lemma pairMid_zero :
    dist (g.position 0) (pairMid g) ^ 2 = 3/4 * D^2 := by
  have h := parallelogram_law_with_norm ℝ (g.position 0 - g.position 1)
    (g.position 0 - g.position 2)
  rw [show g.position 0 - g.position 1 + (g.position 0 - g.position 2) =
      (2:ℝ) • (g.position 0 - pairMid g) by unfold pairMid;module,
    show g.position 0 - g.position 1 - (g.position 0 - g.position 2) =
      g.position 2 - g.position 1 by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    ← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    g.equilateral 2 1 (by decide),g.equilateral 0 1 (by decide),g.equilateral 0 2 (by decide)] at h
  linarith

lemma pairMid_one (_hD : 0 ≤ D) :
    dist (pairMid g) (g.position 1) = D/2 := by
  rw [dist_eq_norm,show pairMid g - g.position 1 =
    (1/2:ℝ) • (g.position 2-g.position 1) by unfold pairMid;module,
    norm_smul,← dist_eq_norm,g.equilateral 2 1 (by decide)]
  norm_num;ring

lemma pairMid_two (_hD : 0 ≤ D) :
    dist (pairMid g) (g.position 2) = D/2 := by
  rw [dist_eq_norm,show pairMid g - g.position 2 =
    (1/2:ℝ) • (g.position 1-g.position 2) by unfold pairMid;module,
    norm_smul,← dist_eq_norm,g.equilateral 1 2 (by decide)]
  norm_num;ring

lemma pair_dist_mid (hD : 0 ≤ D) (z : BridgePlane) :
    dist (pairChart g z) (pairMid g) ^ 2 = z.2^2 + D*‖z.1‖^2 := by
  rw [dist_eq_norm,pairChart,g.normalChart_apply,pairMid,add_sub_cancel_right]
  exact pair_norm g hD z z.2

lemma eventually_pair_window (z : BridgePlane) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      7*D/10 ≤ dist (pairChart g z) (g.position 0) ∧
      (4*D/10 ≤ dist (pairChart g z) (g.position 1) ∧
        dist (pairChart g z) (g.position 1) ≤ 6*D/10) ∧
      (4*D/10 ≤ dist (pairChart g z) (g.position 2) ∧
        dist (pairChart g z) (g.position 2) ≤ 6*D/10) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (100*(z.2^2 + ‖z.1‖^2))]
    with D hD h g
  have hd : 0 ≤ D := by linarith
  let x := pairChart g z
  let m := pairMid g
  have h₀ : dist x m ≤ D/10 := by
    have he : dist x m ^ 2 = _ := pair_dist_mid g hd z
    nlinarith [mul_le_mul_of_nonneg_right h hd,mul_le_mul_of_nonneg_right hD (sq_nonneg z.2),
      dist_nonneg (x := x) (y := m)]
  have h1 : 8*D/10 ≤ dist (g.position 0) m := by
    have he : dist (g.position 0) m ^ 2 = _ := pairMid_zero g
    nlinarith [dist_nonneg (x := g.position 0) (y := m)]
  have h2 (i : Fin 3) (hi : dist m (g.position i) = D/2) :
      4*D/10 ≤ dist x (g.position i) ∧ dist x (g.position i) ≤ 6*D/10 := by
    constructor <;> linarith [dist_triangle x m (g.position i),
      dist_triangle m x (g.position i),dist_comm m x]
  refine ⟨?_,h2 1 (pairMid_one g hd),h2 2 (pairMid_two g hd)⟩
  change _ ≤ dist x _
  linarith [dist_triangle (g.position 0) x m,dist_comm x (g.position 0)]

lemma threshold_ge (j : Fin 3) :
    ‖g.position j‖ ≤ |ionThresholdRadius g.molecule (1/16)| := by
  apply le_trans _ (le_abs_self _)
  unfold ionThresholdRadius
  change _ ≤ ∑ a : Fin 3, (‖g.position a‖ + (1:ℝ) / (1/16 / (3+1)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j))
  exact le_add_of_nonneg_right (by positivity)

lemma eventually_activeCell (i : Fin 3) (z : BridgePlane) :
    ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D, chartAt g i z ∈ activeCell g i := by
  filter_upwards [eventually_pair_window z,eventually_gt_atTop (0:ℝ)] with D h hd g
  obtain ⟨h₀,h₁,h₂⟩ := h (pairLabels g i)
  let p := Equiv.swap (0 : Fin 3) i
  let x := chartAt g i z
  let d (j : Fin 3) := dist x (g.position (p j))
  change 7*D/10 ≤ d 0 at h₀
  change 4*D/10 ≤ d 1 ∧ d 1 ≤ 6*D/10 at h₁
  change 4*D/10 ≤ d 2 ∧ d 2 ≤ 6*D/10 at h₂
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k,rfl⟩ := p.surjective j
    have hh : d k ≤ D/4 := Metric.mem_closedBall.mp hj
    fin_cases k <;> norm_num at hh <;> linarith
  · intro hx
    change 1 + |ionThresholdRadius g.molecule (1/16)| + 8*D ≤ ‖x‖ at hx
    have ht : ‖x‖ ≤ d 1 + ‖g.position (p 1)‖ := by
      unfold d
      rw [dist_eq_norm]
      simpa using norm_add_le (x-g.position (p 1)) (g.position (p 1))
    linarith [threshold_ge g (p 1)]
  intro j
  obtain ⟨k,rfl⟩ := p.surjective j
  change d k ≤ dist x (g.position i)
  conv_rhs => rw [← show p 0 = i by simp [p]]
  change d k ≤ d 0
  fin_cases k <;> norm_num <;> linarith


namespace Midpoint

private theorem shift_limit {D r : ℕ → ℝ} {a b : ℝ} (hD : Tendsto D atTop atTop)
    (hr : ∀ n, 0 ≤ r n)
    (he : ∀ᶠ n in atTop, r n ^ 2 = (D n/2 + a)^2 + D n * b) :
    Tendsto (fun n => r n - D n/2) atTop (𝓝 (a+b)) := by
  have hq : Tendsto (fun n => r n + (D n/2+(a+b))) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (hr n))
      (tendsto_atTop_add_const_right _ _ (hD.atTop_div_const (by norm_num : (0:ℝ)<2)))
  have ht := (tendsto_const_nhds (x := a^2-(a+b)^2)).mul (tendsto_inv_atTop_zero.comp hq)
  rw [mul_zero] at ht
  have ht₂ := ht.add_const (a+b)
  rw [zero_add] at ht₂
  refine ht₂.congr' ?_
  filter_upwards [he,hq.eventually (eventually_gt_atTop 0)] with n hn hp
  dsimp only [Function.comp_apply] at hp ⊢
  rw [← eq_sub_iff_add_eq,← div_eq_mul_inv,div_eq_iff (ne_of_gt hp)]
  linarith

variable {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n)) (z : BridgePlane)
  (hD : Tendsto D atTop atTop)

include hD in
theorem one_shift :
    Tendsto (fun n => dist (pairChart (g n) z) ((g n).position 1) - D n/2)
      atTop (𝓝 (z.2 + ‖z.1‖^2)) := by
  refine shift_limit hD (fun _ => dist_nonneg) ?_
  filter_upwards [hD.eventually (eventually_ge_atTop 0)] with n hn
  exact pair_dist_one _ hn z

include hD in
theorem two_shift :
    Tendsto (fun n => dist (pairChart (g n) z) ((g n).position 2) - D n/2)
      atTop (𝓝 (-z.2 + ‖z.1‖^2)) := by
  refine shift_limit hD (fun _ => dist_nonneg) ?_
  filter_upwards [hD.eventually (eventually_ge_atTop 0)] with n hn
  rw [← sub_eq_add_neg]
  exact pair_dist_two _ hn z

include hD in
theorem zero_shift :
    Tendsto (fun n => dist (pairChart (g n) z) ((g n).position 0) - D n/2)
      atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (hD.atTop_div_const (by norm_num : (0:ℝ)<5))
  filter_upwards [hD.eventually (eventually_pair_window z)] with n hn
  linarith [(hn (g n)).1]

end Midpoint

end MolecularGround.Fractional.Trimer
