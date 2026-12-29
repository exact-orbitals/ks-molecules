module

public import MolecularGround.Fractional.TrimerTrialContraction
public import MolecularGround.Fractional.TrimerPairWindow

/-! Full pointwise gradient limit in the physical pair charts. -/

open MeasureTheory Filter Topology Real
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Trial

private lemma vanishing {u v : ℕ → R3} {a b : ℕ → B} {y : B}
    (hu : ∀ᶠ n in atTop, ‖u n‖ = 1) (hv : ∀ᶠ n in atTop, ‖v n‖ = 1)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => ⟪u n,v n⟫_ℝ * ⟪a n,b n⟫_ℝ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := (ha.inner (𝕜 := ℝ) hb).norm
  simp only [inner_zero_left,norm_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hu,hv] with n h₁ h₂
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by rw [h₁,h₂,one_mul])

private lemma speed_limit_aux {u : ℕ → Fin 3 → R3} {v : ℕ → Fin 3 → B}
    {a b : B} (hu : ∀ᶠ n in atTop, ∀ i, ‖u n i‖ = 1)
    (h : Tendsto (fun n => ⟪u n 1,u n 2⟫_ℝ) atTop (𝓝 (-1)))
    (h₀ : Tendsto (fun n => v n 0) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => v n 1) atTop (𝓝 a))
    (h₂ : Tendsto (fun n => v n 2) atTop (𝓝 b)) :
    Tendsto (fun n => ∑ i, ∑ j, ⟪u n i,u n j⟫_ℝ * ⟪v n i,v n j⟫_ℝ)
      atTop (𝓝 (‖a-b‖^2)) := by
  have h01 := vanishing (u := fun n => u n 0) (v := fun n => u n 1)
    (hu.mono fun _ h => h 0) (hu.mono fun _ h => h 1) h₀ h₁
  have h02 := vanishing (u := fun n => u n 0) (v := fun n => u n 2)
    (hu.mono fun _ h => h 0) (hu.mono fun _ h => h 2) h₀ h₂
  have hc := h.mul (h₁.inner (𝕜 := ℝ) h₂)
  have ht := ((((h₀.norm.pow 2).add (h₁.norm.pow 2)).add (h₂.norm.pow 2)).add
    (((h01.add h02).add hc).const_mul 2))
  norm_num only [norm_zero,zero_add,show (0:ℝ)^2 = 0 by norm_num] at ht
  rw [show ‖a-b‖^2 = ‖a‖^2 + ‖b‖^2 + 2*(-1*⟪a,b⟫_ℝ) by rw [norm_sub_sq_real];ring]
  refine ht.congr' ?_
  filter_upwards [hu] with n hn
  simp only [Fin.sum_univ_three,real_inner_self_eq_norm_sq,hn]
  rw [real_inner_comm (u n 0) (u n 1),real_inner_comm (u n 0) (u n 2),
    real_inner_comm (u n 1) (u n 2),real_inner_comm (v n 0) (v n 1),
    real_inner_comm (v n 0) (v n 2),real_inner_comm (v n 1) (v n 2)]
  ring

private lemma angle_eq {D : ℝ} (g : EquilateralTrimer D) (x : R3) (i j : Fin 3) (hij : i ≠ j)
    (hD : 0 < D) (hi : x ≠ g.position i) (hj : x ≠ g.position j) :
    let a := dist x (g.position i)/D
    let b := dist x (g.position j)/D
    ⟪dir g x i,dir g x j⟫_ℝ = (a^2 + b^2 - 1)/(2*a*b) := by
  dsimp only
  have h := norm_sub_sq_real (g.position i - x) (g.position j - x)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,g.equilateral _ _ hij,
    norm_sub_rev (g.position i),norm_sub_rev (g.position j)] at h
  have h₁ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi)
  have h₂ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj)
  rw [dir,dir,real_inner_smul_left,real_inner_smul_right,dist_eq_norm,dist_eq_norm]
  field_simp
  linarith

private lemma ratio_limit {D r : ℕ → ℝ} {a : ℝ} (hD : Tendsto D atTop atTop)
    (h : Tendsto (fun n => r n - D n/2) atTop (𝓝 a)) :
    Tendsto (fun n => r n/D n) atTop (𝓝 (1/2)) := by
  have ht := (h.mul (tendsto_inv_atTop_zero.comp hD)).add_const (1/2)
  rw [mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with n hn
  dsimp;field_simp;ring

private lemma sum_perm (p : Equiv.Perm (Fin 3)) (F : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, F (p i) (p j) = ∑ i, ∑ j, F i j := by
  simp_rw [Equiv.sum_comp p]
  exact Equiv.sum_comp p (fun i => ∑ j, F i j)

private lemma deriv_tendsto {u v : ℕ → B} {x y : B} (hx : x ≠ 0)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => fderiv ℝ normalize (u n) (v n)) atTop
      (𝓝 (fderiv ℝ normalize x y)) := by
  have hd := (smooth hx).continuousAt_fderiv (by simp)
  have hc : Continuous (fun p : (B →L[ℝ] B) × B => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp ((hd.tendsto.comp hu).prodMk_nhds hv)

set_option maxHeartbeats 1200000 in
theorem chart_limit {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n)) (i : Fin 3)
    (z : BridgePlane) (hD : Tendsto D atTop atTop) :
    Tendsto (fun n => trialSpeed (g n) (chartAt (g n) i z)) atTop
      (𝓝 ((1-(49/100:ℝ)^2)/(cosh (2*z.2)+49/100)^2)) := by
  let p := Equiv.swap (0:Fin 3) i
  let x (n) := chartAt (g n) i z
  let s (n) := D n/2 + ‖z.1‖^2
  let r (n) (j) := dist (x n) ((g n).position (p j))
  let u (n) (j) := dir (g n) (x n) (p j)
  let v (n) (j) := coeff (g n) (s n) (x n) (p j)
  let a (n) (j) := wt (g n) (s n) (x n) (p j) • b (p j)
  let m (n) := num (g n) (s n) (x n)
  have h₀ : Tendsto (fun n => r n 0 - D n/2) atTop atTop :=
    Midpoint.zero_shift (fun n => pairLabels (g n) i) z hD
  have h₁ : Tendsto (fun n => r n 1 - D n/2) atTop (𝓝 (z.2 + ‖z.1‖^2)) :=
    Midpoint.one_shift (fun n => pairLabels (g n) i) z hD
  have h₂ : Tendsto (fun n => r n 2 - D n/2) atTop (𝓝 (-z.2 + ‖z.1‖^2)) :=
    Midpoint.two_shift (fun n => pairLabels (g n) i) z hD
  have hn : ∀ᶠ n in atTop, ∀ j, x n ≠ (g n).position j := by
    filter_upwards [hD.eventually (eventually_pair_window z),
      hD.eventually (eventually_gt_atTop 0)] with n h hd j
    obtain ⟨k,rfl⟩ := p.surjective j
    have hh : 7*D n/10 ≤ r n 0 ∧ (4*D n/10 ≤ r n 1 ∧ r n 1 ≤ 6*D n/10) ∧
        (4*D n/10 ≤ r n 2 ∧ r n 2 ≤ 6*D n/10) := h (pairLabels (g n) i)
    apply dist_pos.mp
    change 0 < r n k
    fin_cases k <;> norm_num <;> linarith
  have ha₀ : Tendsto (fun n => a n 0) atTop (𝓝 0) := by
    have ht := tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (‖z.1‖^2)
      (tendsto_neg_atTop_atBot.comp h₀))
    have hw : Tendsto (fun n => wt (g n) (s n) (x n) (p 0)) atTop (𝓝 0) := by
      refine ht.congr' (Eventually.of_forall fun n => ?_)
      change exp (‖z.1‖^2 + -(r n 0 - D n/2)) = exp (D n/2+‖z.1‖^2-r n 0)
      congr 1;ring
    have hwt := hw.smul_const (b (p 0))
    rw [zero_smul] at hwt
    exact hwt
  have ha₁ : Tendsto (fun n => a n 1) atTop (𝓝 (first p z.2)) := by
    have ht := (h₁.const_sub (‖z.1‖^2)).rexp
    rw [show ‖z.1‖^2 - (z.2+‖z.1‖^2) = -z.2 by ring] at ht
    refine (ht.smul_const (b (p 1))).congr' (Eventually.of_forall fun n => ?_)
    change exp (‖z.1‖^2 - (r n 1 - D n/2)) • b (p 1) = exp (D n/2+‖z.1‖^2-r n 1) • b (p 1)
    congr 2;ring
  have ha₂ : Tendsto (fun n => a n 2) atTop (𝓝 (second p z.2)) := by
    have ht := (h₂.const_sub (‖z.1‖^2)).rexp
    rw [show ‖z.1‖^2 - (-z.2+‖z.1‖^2) = z.2 by ring] at ht
    refine (ht.smul_const (b (p 2))).congr' (Eventually.of_forall fun n => ?_)
    change exp (‖z.1‖^2 - (r n 2 - D n/2)) • b (p 2) = exp (D n/2+‖z.1‖^2-r n 2) • b (p 2)
    congr 2;ring
  have hm : Tendsto m atTop (𝓝 (peak p z.2)) := by
    have ht := (ha₀.add ha₁).add ha₂
    rw [zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have he : ∑ j, a n j = m n := Equiv.sum_comp p
      (fun j => wt (g n) (s n) (x n) j • b j)
    rwa [Fin.sum_univ_three] at he
  have hv₀ : Tendsto (fun n => v n 0) atTop (𝓝 0) := by
    have hh := deriv_tendsto (peak_ne p z.2) hm ha₀
    rw [map_zero] at hh
    exact hh
  have hu : ∀ᶠ n in atTop, ∀ j, ‖u n j‖ = 1 :=
    hn.mono fun n h j => norm_dir _ _ _ (h (p j))
  have hdot : Tendsto (fun n => ⟪u n 1,u n 2⟫_ℝ) atTop (𝓝 (-1)) := by
    have hl := ratio_limit (r := fun n => r n 1) hD h₁
    have hr := ratio_limit (r := fun n => r n 2) hD h₂
    have ht := (((hl.pow 2).add (hr.pow 2)).sub_const 1).div
      ((hl.const_mul 2).mul hr) (by norm_num)
    rw [show ((1/2:ℝ)^2+(1/2)^2-1)/(2*(1/2)*(1/2)) = -1 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [hn,hD.eventually (eventually_gt_atTop 0)] with n h hd
    exact (angle_eq _ _ _ _ (p.injective.ne (by decide : (1:Fin 3) ≠ 2)) hd (h _) (h _)).symm
  rw [← peak_speed p z.2]
  refine (speed_limit_aux hu hdot hv₀ (deriv_tendsto (peak_ne p z.2) hm ha₁)
    (deriv_tendsto (peak_ne p z.2) hm ha₂)).congr' ?_
  filter_upwards [hn] with n h
  rw [speed (g n) (s n) h]
  exact sum_perm p (fun j k => ⟪dir (g n) (x n) j,dir (g n) (x n) k⟫_ℝ *
    ⟪coeff (g n) (s n) (x n) j,coeff (g n) (s n) (x n) k⟫_ℝ)

end MolecularGround.Fractional.Trimer.Trial

namespace MolecularGround.Fractional.Trimer

/-- Only scalar density estimates remain for the upper comparison. -/
theorem charts_of_density {D : ℕ → ℝ} (g : ∀ n, EquilateralTrimer (D n))
    (ρ : ℕ → R3 → ℝ) (hD : Tendsto D atTop atTop) (hi : ∀ n, Integrable (ρ n))
    (hp : ∀ n x, 0 ≤ ρ n x)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, BridgeDensityBound (g n) (ρ n) C)
    (hl : ∀ i, ∀ᵐ z : BridgePlane,
      Tendsto (fun n => exp (D n) * ρ n (chartAt (g n) i z)) atTop
        (𝓝 (π⁻¹ * exp (-2*‖z.1‖^2) * (2*cosh (2*z.2))))) :
    HasBridgeCharts g ρ := by
  obtain ⟨C,hc,hb⟩ := hb
  have hd := hD.eventually (eventually_gt_atTop 0)
  refine ⟨C,fun i n => chartCost (g n) (ρ n) i,fun i n => chartAt (g n) i,hc,
    hd.mono fun n hn => bridge_chart_cover _ hn (hi n) (hp n),fun i => ⟨?_,?_⟩⟩
  · filter_upwards [hd,hb] with n hn hρ
    exact ⟨chartCost_measurable _ hn (hi n) i,chartCost_bound _ hn hρ i⟩
  filter_upwards [hl i] with z hz
  refine ⟨?_,hz,Trial.chart_limit g i z hD⟩
  filter_upwards [hD.eventually (eventually_activeCell i z)] with n hn
  rw [chartCost,Set.indicator_of_mem (hn (g n))]

end MolecularGround.Fractional.Trimer
